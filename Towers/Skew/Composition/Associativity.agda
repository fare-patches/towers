{-
  Does it matter which two layers we compose first? For three layers
  that meet the trip budgets at both interfaces, either grouping
  gives the same answer to a trip request. Only the packaging of
  the intermediate transitions and their lags changes.

  Group a compiler with a bytecode interpreter first, or group the
  interpreter with a machine emulator first. The debugger reports
  the same source transition and needs the same machine work to
  reach a safe point.

  Reassociation is an isomorphism of spans. It acts in opposite
  directions on observations and realizations because we compose
  the layers in opposite orders. After regrouping the witnesses
  and answers, shortTripAssoc proves agreement by reflexivity.
-}
module Towers.Skew.Composition.Associativity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (SpanIso; spanIso)
open import Towers.Implementation
open import Towers.Test
open import Towers.Comma using (restrictedCommaCompose)
open import Towers.Skew.Budget
open import Towers.Skew.Base
open import Towers.Skew.Trips
open import Towers.Skew.BoundedTrips

open Functor

module _ {ℓ} {A M N C : Computation {ℓ}}
         (U : Implementation A M) (V : Implementation M N)
         (L : Implementation N C) (P : Test M) (Q : Test N) where
  private
    left = restrictedCommaCompose (restrictedCommaCompose U V P) L Q
    right = restrictedCommaCompose U (restrictedCommaCompose V L Q) P

    -- x, y, z are the three layer witnesses. Keep d in M with its
    -- evidence p and e in N with q. Move the two agreements s and t
    -- with their respective interfaces when regrouping f, g and h.
    reassociate : Functor (View.W left) (View.W right)
    reassociate .F-ob ((((((x , y) , d) , p) , z) , e) , q) =
      (((x , (((y , z) , e) , q)) , d) , p)
    reassociate .F-hom ((((f , g) , s) , h) , t) = ((f , ((g , h) , t)) , s)
    reassociate .F-id = ΣPathP
      (ΣPathP (refl , ΣPathP (refl , Category.isSetHom N _ _ _ _)) ,
       isProp→PathP (λ _ → Category.isSetHom M _ _) _ _)
    reassociate .F-seq _ _ = ΣPathP
      (ΣPathP (refl , ΣPathP (refl , Category.isSetHom N _ _ _ _)) ,
       isProp→PathP (λ _ → Category.isSetHom M _ _) _ _)

    undo : Functor (View.W right) (View.W left)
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
open SkewImplementation
open SpanIso using (forward; backward)

module ShortTripAssociativity {ℓ} {A M N C : Computation {ℓ}}
    (U : SkewImplementation A M) (V : SkewImplementation M N)
    (L : SkewImplementation N C) (upM downM : Test M) (upN downN : Test N)
    (u : TransitionCorrespondence U)
    (v : TransitionCorrespondence V)
    (l : TransitionCorrespondence L)
    where
  private
    module UV = Budgeted U V upM downM
    module VL = Budgeted V L upN downN
    module X = Budgeted UV.composite L upN downN
    module Y = Budgeted U VL.composite upM downM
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

  -- Repackage an answer without choosing new work. Keep the recovery
  -- k, the report h, the intermediate transitions n and m, and the
  -- three explanations t, s and p.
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
