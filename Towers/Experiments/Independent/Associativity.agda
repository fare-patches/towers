{-
  We regroup three implementation layers from (U V) L to U (V L)
  by moving the parentheses around the same three witnesses and
  the same two slack transitions. This preserves the possible trips. Whether
  both groupings choose the same trip also depends on how each
  layer chooses a return.

  Interrupt a computation halfway through a store. To report what
  happened at source level, a debugger consults an emulator, an
  interpreter and a compiler. Whether we package the interpreter
  with the emulator or with the compiler, the emulator still decides
  first how much machine work to finish before reporting back.

  restrictedCommaAssoc needs only the three spans and the two
  slack tests. It gives an isomorphism between the composite spans.

  Given each layer's rule for which transitions correspond,
  answerAssoc pairs up the possible answers to a given request
  from a given departure. Neither grouping need have an answer.

  shortTripAssoc requires two further hypotheses. Each layer must
  supply a procedure that chooses a return within budget for every
  admitted request. At each interface the receiving layer must
  accept the departure slack followed by the incoming translation.
  Then composing the same three procedures either way gives the
  same answer, including all intermediate work. After regrouping
  the witnesses, Agda proves this by reflexivity.
-}
module Towers.Experiments.Independent.Associativity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (SpanIso; spanIso)
open import Towers.Journey
open import Towers.Test
open import Towers.Comma using (restrictedCommaCompose)
open import Towers.Experiments.Independent.Pair
open import Towers.Experiments.Independent.Trips
open import Towers.Experiments.Independent.BoundedTrips

open Functor

module _ {ℓ} {A M N C : Computation {ℓ}}
         (U : Journey A M) (V : Journey M N)
         (L : Journey N C) (P : Test M) (Q : Test N) where
  private
    left = restrictedCommaCompose (restrictedCommaCompose U V P) L Q
    right = restrictedCommaCompose U (restrictedCommaCompose V L Q) P

    -- x, y, z witness crossings of U, V, L. The slack transitions d in M and
    -- e in N travel with proofs p and q that they fit their budgets.
    -- When the crossings advance by f, g, h, the commuting squares
    -- s and t say the two layers at each interface agree on the
    -- transition there, including the slack.
    reassociate : Functor (Journey.B left) (Journey.B right)
    reassociate .F-ob ((((((x , y) , d) , p) , z) , e) , q) =
      (((x , (((y , z) , e) , q)) , d) , p)
    reassociate .F-hom ((((f , g) , s) , h) , t) = ((f , ((g , h) , t)) , s)
    reassociate .F-id = ΣPathP
      (ΣPathP (refl , ΣPathP (refl , Category.isSetHom N _ _ _ _)) ,
       isProp→PathP (λ _ → Category.isSetHom M _ _) _ _)
    reassociate .F-seq _ _ = ΣPathP
      (ΣPathP (refl , ΣPathP (refl , Category.isSetHom N _ _ _ _)) ,
       isProp→PathP (λ _ → Category.isSetHom M _ _) _ _)

    undo : Functor (Journey.B right) (Journey.B left)
    undo .F-ob (((x , (((y , z) , e) , q)) , d) , p) =
      ((((((x , y) , d) , p) , z) , e) , q)
    undo .F-hom ((f , ((g , h) , t)) , s) = ((((f , g) , s) , h) , t)
    undo .F-id = ΣPathP
      (ΣPathP (ΣPathP (refl , Category.isSetHom M _ _ _ _) , refl) ,
       isProp→PathP (λ _ → Category.isSetHom N _ _) _ _)
    undo .F-seq _ _ = ΣPathP
      (ΣPathP (ΣPathP (refl , Category.isSetHom M _ _ _ _) , refl) ,
       isProp→PathP (λ _ → Category.isSetHom N _ _) _ _)

  restrictedCommaAssoc : SpanIso left right
  restrictedCommaAssoc = spanIso reassociate undo
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))

-- The two spans associate in opposite orders. Each correspondence witness
-- retains both intermediate transitions and all three layer proofs.
open JourneyPair
open SpanIso using (forward; backward)

module ShortTripAssociativity {ℓ} {A M N C : Computation {ℓ}}
    (U : JourneyPair A M) (V : JourneyPair M N)
    (L : JourneyPair N C) (upM downM : Test M) (upN downN : Test N)
    (u : TransitionCorrespondence U)
    (v : TransitionCorrespondence V)
    (l : TransitionCorrespondence L)
    where
  private
    module UV = BudgetedPair U V upM downM
    module VL = BudgetedPair V L upN downN
    module X = BudgetedPair UV.composite L upN downN
    module Y = BudgetedPair U VL.composite upM downM
    uv = compositeCorrespondence U V upM downM u v
    vl = compositeCorrespondence V L upN downN v l
    x = compositeCorrespondence UV.composite L upN downN uv l
    y = compositeCorrespondence U VL.composite upM downM u vl
    open SkewView X.composite using (Going)

  -- X groups U with V first, Y groups V with L first. On the way
  -- up we encounter L first, so observationAssoc goes from Y to X.
  realizationAssoc : SpanIso (realize X.composite) (realize Y.composite)
  realizationAssoc =
    restrictedCommaAssoc (realize U) (realize V) (realize L) downM downN

  observationAssoc : SpanIso (observe Y.composite) (observe X.composite)
  observationAssoc =
    restrictedCommaAssoc (observe L) (observe V) (observe U) upN upM

  -- Fix how we left (r) and what we did away (f). Repackage the
  -- return o, keeping recovery k and translation h with their
  -- budget proofs sk and sh. L, V, U translate in turn to n, m, h.
  -- Their proofs t, s, p move with the transitions they explain.
  answerAssoc : (output : Test A) (recovery : Test C) →
    (r : Going.ob) {z : Category.ob C} (f : C [ Going.awayState r , z ]) →
    Iso (ShortTrip X.composite x output recovery r f)
        (ShortTrip Y.composite y output recovery
          (realizationAssoc .forward ⟅ r ⟆) f)
  answerAssoc _ _ _ _ .Iso.fun (o , k , sk , h , sh , n , t , m , s , p) =
    (observationAssoc .backward ⟅ o ⟆) , k , sk , h , sh , m , (n , t , s) , p
  answerAssoc _ _ _ _ .Iso.inv (o , k , sk , h , sh , m , (n , t , s) , p) =
    (observationAssoc .forward ⟅ o ⟆) , k , sk , h , sh , n , t , m , s , p
  answerAssoc _ _ _ _ .Iso.sec _ = refl
  answerAssoc _ _ _ _ .Iso.ret _ = refl

  -- below, center and upper choose returns for L, V and U.
  -- At N, addN shows that the stored slack (downN) followed by
  -- the translation from L (workN) fits what V accepts (middleN).
  -- At M, addM does the same for V and U.
  module _ {input recovery : Test C} {workN middleN : Test N}
           {workM middleM : Test M} {output : Test A}
           (addM : ComposableTests {C = M} downM workM middleM)
           (addN : ComposableTests {C = N} downN workN middleN)
           (upper : BoundedReturnability U u middleM output upM)
           (center : BoundedReturnability V v middleN workM upN)
           (below : BoundedReturnability L l input workN recovery) where
    private
      top = boundedReturnabilityCompose U V upM downM u v
        {middleN} {upN} {workM} {middleM} {output} addM upper center
      bottom = boundedReturnabilityCompose V L upN downN v l
        {input} {recovery} {workN} {middleN} {workM} addN center below
      first = boundedReturnabilityCompose UV.composite L upN downN uv l
        {input} {recovery} {workN} {middleN} {output} addN top below
      second = boundedReturnabilityCompose U VL.composite upM downM u vl
        {input} {recovery} {workM} {middleM} {output} addM upper bottom

    -- first and second use the very same three switching procedures.
    -- After repacking the answer they compute identically, hence refl.
    shortTripAssoc : (r : Going.ob) {z : Category.ob C}
      (f : C [ Going.awayState r , z ]) (sf : input f) →
      Iso.fun (answerAssoc output recovery r f) (first r f sf) ≡
      second (realizationAssoc .forward ⟅ r ⟆) f sf
    shortTripAssoc r f sf = refl
