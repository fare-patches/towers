{-
  Regrouping three layers preserves the answer to a trip request,
  including the work at both interfaces. Removing an identity layer
  can lose information. We show exactly which state can change and
  how the stored lag connects the two states.

  Group a compiler with a bytecode interpreter first, or group the
  interpreter with a machine emulator first. The debugger still
  accounts for the same bytecode and machine transitions. But suppose
  an identity layer records where the machine stopped and how to
  reach a safe point. Keeping only the safe point loses the location
  of the interruption.

  Reassociation is an isomorphism of spans. For identity layers the
  comparisons (unitors) are more subtle. We can insert an identity
  layer when its budget admits doing nothing. To remove one we must
  account for its lag. See Counterexamples.IdentityLayer.
-}
module Towers.Skew.Composition.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (SpanIso; spanIso)
open import Cubical.Categories.Span.Map using (SpanMap)
open import Cubical.Categories.Adjoint using (module NaturalBijection)
open import Cubical.Categories.NaturalTransformation.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Comma using (restrictedCommaCompose)
open import Towers.Skew.Lagging.Span using (withLag; alreadySafe)
open import Towers.Skew.Budget
open import Towers.Skew.Base
open import Towers.Skew.Trip
open import Towers.Skew.BoundedTrips

-- Regrouping three layers (associativity)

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
    reassociate : Functor (View.O left) (View.O right)
    reassociate .F-ob ((((((x , y) , d) , p) , z) , e) , q) =
      (((x , (((y , z) , e) , q)) , d) , p)
    reassociate .F-hom ((((f , g) , s) , h) , t) = ((f , ((g , h) , t)) , s)
    reassociate .F-id = ΣPathP
      (ΣPathP (refl , ΣPathP (refl , Category.isSetHom N _ _ _ _)) ,
       isProp→PathP (λ _ → Category.isSetHom M _ _) _ _)
    reassociate .F-seq _ _ = ΣPathP
      (ΣPathP (refl , ΣPathP (refl , Category.isSetHom N _ _ _ _)) ,
       isProp→PathP (λ _ → Category.isSetHom M _ _) _ _)

    undo : Functor (View.O right) (View.O left)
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

-- The two spans associate in opposite orders. Each effect witness
-- retains both intermediate transitions and all three layer proofs.
open SkewImplementation
open SpanIso using (forward; backward)

module BoundedTripAssociativity {ℓ} {A M N C : Computation {ℓ}}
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
    uv = compositeEffects U V upM downM u v
    vl = compositeEffects V L upN downN v l
    x = compositeEffects UV.composite L upN downN uv l
    y = compositeEffects U VL.composite upM downM u vl
    open SkewView X.composite using (R)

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
    (r : R.ob) {z : Category.ob C} (f : C [ R.concreteState r , z ]) →
    Iso (BoundedTripAnswer X.composite x output recovery r f)
        (BoundedTripAnswer Y.composite y output recovery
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
           (upper : BoundedTrip U u middleM output upM)
           (center : BoundedTrip V v middleN workM upN)
           (below : BoundedTrip L l input workN recovery) where
    private
      top = boundedTripCompose U V upM downM u v
        {middleN} {upN} {workM} {middleM} {output} addM upper center
      bottom = boundedTripCompose V L upN downN v l
        {input} {recovery} {workN} {middleN} {workM} addN center below
      first = boundedTripCompose UV.composite L upN downN uv l
        {input} {recovery} {workN} {middleN} {output} addN top below
      second = boundedTripCompose U VL.composite upM downM u vl
        {input} {recovery} {workM} {middleM} {output} addM upper bottom

    -- first and second use the very same three switching procedures.
    -- After repacking the answer they compute identically, hence refl.
    boundedTripAssoc : (r : R.ob) {z : Category.ob C}
      (f : C [ R.concreteState r , z ]) (sf : input f) →
      Iso.fun (answerAssoc output recovery r f) (first r f sf) ≡
      second (realizationAssoc .forward ⟅ r ⟆) f sf
    boundedTripAssoc r f sf = refl

-- Composing with the identity layer
--
-- On witnesses, removal is left adjoint to insertion when the identity
-- layer comes first and right adjoint when it comes last. Each witness
-- carries a lag comparing the displaced states. The commuting squares
-- make these comparisons natural transformations.
--
-- Both maps of spans here insert a layer. In Szlachanyi2012,
-- Definition 2.1, one inserts and one removes. Baumann2025, §2.5,
-- allows a lag on removal via lax maps of spans. Here the lag must
-- also pass a test.

open NatTrans
open SpanMap
open NaturalBijection
open _⊣_
open Iso

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  private
    open View I
    module A = Category A
    module C = Category C

  -- Pair x with its abstract state and an empty abstract prefix.
  insertLeft : (P : Test A) → (∀ {x} → P (A.id {x})) →
    SpanMap I (withLag I P)
  insertLeft P ids .map .F-ob = alreadySafe I P ids
  insertLeft P ids .map .F-hom f =
    (φ .F-hom f , f) , A.⋆IdL _ ∙ sym (A.⋆IdR _)
  insertLeft P ids .map .F-id = ΣPathP
    (ΣPathP (φ .F-id , refl) , isProp→PathP (λ _ → A.isSetHom _ _) _ _)
  insertLeft P ids .map .F-seq f g = ΣPathP
    (ΣPathP (φ .F-seq f g , refl) , isProp→PathP (λ _ → A.isSetHom _ _) _ _)
  insertLeft P ids .leg₁ = Functor≡ (λ _ → refl) (λ _ → refl)
  insertLeft P ids .leg₂ = Functor≡ (λ _ → refl) (λ _ → refl)

  module _ (P : Test A) where
    private module L = View (withLag I P)

    -- z packages ((a , x) , d) with evidence that P allows d.
    -- Keep x. The abstract endpoint moves from a to φ x along d.
    removeLeft : Functor L.O O
    removeLeft .F-ob z = z .fst .fst .snd
    removeLeft .F-hom f = f .fst .snd
    removeLeft .F-id = refl
    removeLeft .F-seq _ _ = refl

    -- The lag is already in z. The commuting square already in f
    -- gives naturality, with the equality read in reverse.
    leftLag : NatTrans L.φ (φ ∘F removeLeft)
    leftLag .N-ob z = z .fst .snd
    leftLag .N-hom f = sym (f .snd)

    leftLagSimple : ∀ z → P (leftLag ⟦ z ⟧)
    leftLagSimple z = z .snd

    -- A morphism into an inserted identity is determined by its
    -- second component. The square forces the first component.
    leftAdjunction : (ids : ∀ {x} → P (A.id {x})) →
      removeLeft ⊣ (insertLeft P ids .map)
    leftAdjunction _ .adjIso {c = z} .fun g =
      ((leftLag ⟦ z ⟧ A.⋆ F-hom φ g) , g) , sym (A.⋆IdR _)
    leftAdjunction _ .adjIso .inv f = f .fst .snd
    leftAdjunction _ .adjIso .sec ((u , g) , p) =
      ΣPathP (ΣPathP (p ∙ A.⋆IdR u , refl) ,
        isProp→PathP (λ _ → A.isSetHom _ _) _ _)
    leftAdjunction _ .adjIso .ret _ = refl
    leftAdjunction _ .adjNatInD {c = z} f k =
      ΣPathP (ΣPathP (cong (A._⋆_ (leftLag ⟦ z ⟧)) (F-seq φ f k) ∙
        sym (A.⋆Assoc _ _ _) , refl) ,
        isProp→PathP (λ _ → A.isSetHom _ _) _ _)
    leftAdjunction _ .adjNatInC _ _ = refl

  -- Pair x with its concrete state and an empty concrete lag.
  insertRight : (S : Test C) → (∀ {x} → S (C.id {x})) →
    SpanMap I (restrictedCommaCompose I (idImpl C) S)
  insertRight S ids .map .F-ob x = (((x , concrete x) , C.id) , ids)
  insertRight S ids .map .F-hom f =
    (f , effect f) , C.⋆IdL _ ∙ sym (C.⋆IdR _)
  insertRight S ids .map .F-id = ΣPathP
    (ΣPathP (refl , j .F-id) , isProp→PathP (λ _ → C.isSetHom _ _) _ _)
  insertRight S ids .map .F-seq f g = ΣPathP
    (ΣPathP (refl , j .F-seq f g) , isProp→PathP (λ _ → C.isSetHom _ _) _ _)
  insertRight S ids .leg₁ = Functor≡ (λ _ → refl) (λ _ → refl)
  insertRight S ids .leg₂ = Functor≡ (λ _ → refl) (λ _ → refl)

  module _ (S : Test C) where
    private module R = View (restrictedCommaCompose I (idImpl C) S)

    -- Here z packages ((x , c) , d) with evidence that S allows d.
    -- Keep x. Now d goes from the retained state j x to c.
    removeRight : Functor R.O O
    removeRight .F-ob z = z .fst .fst .fst
    removeRight .F-hom f = f .fst .fst
    removeRight .F-id = refl
    removeRight .F-seq _ _ = refl

    rightLag : NatTrans (j ∘F removeRight) R.j
    rightLag .N-ob z = z .fst .snd
    rightLag .N-hom f = sym (f .snd)

    rightLagSimple : ∀ z → S (rightLag ⟦ z ⟧)
    rightLagSimple z = z .snd

    -- For a transition from an inserted identity to z, the first
    -- component g determines the second. Follow the concrete effect
    -- of g by the stored lag of z. This reverses the adjunction above.
    rightAdjunction : (ids : ∀ {x} → S (C.id {x})) →
      (insertRight S ids .map) ⊣ removeRight
    rightAdjunction _ .adjIso .fun f = f .fst .fst
    rightAdjunction _ .adjIso {d = z} .inv g =
      (g , (effect g C.⋆ rightLag ⟦ z ⟧)) , C.⋆IdL _
    rightAdjunction _ .adjIso .sec _ = refl
    rightAdjunction _ .adjIso .ret ((g , v) , p) =
      ΣPathP (ΣPathP (refl , sym p ∙ C.⋆IdL v) ,
        isProp→PathP (λ _ → C.isSetHom _ _) _ _)
    rightAdjunction _ .adjNatInD _ _ = refl
    rightAdjunction _ .adjNatInC {d = z} g h =
      ΣPathP (ΣPathP (refl ,
        cong (λ f → f C.⋆ rightLag ⟦ z ⟧) (F-seq j h g) ∙
        C.⋆Assoc _ _ _) , isProp→PathP (λ _ → C.isSetHom _ _) _ _)
