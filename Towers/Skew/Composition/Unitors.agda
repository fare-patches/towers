{-
  Can we insert or remove a layer that implements a computation
  with itself? We can insert it whenever its budget allows doing
  nothing. Removing it can lose the state where we stopped.
  The stored lag tells us how that state and the one we keep
  are connected.

  A debugger records where we interrupted an assignment and how
  to finish the store to reach a safe point. If we keep only the
  safe point, we can no longer tell where the interruption occurred.

  Unit comparisons (unitors) relate an implementation to its
  composition with an identity layer on either side. On witnesses,
  removal is left adjoint to insertion when the identity comes
  first and right adjoint when it comes last. The lags supply
  the components of natural transformations.

  Both maps of spans here insert a layer. In Szlachanyi2012,
  Definition 2.1, one inserts and one removes. Baumann2025, §2.5,
  allows a lag on removal via lax maps of spans. Here the lag must
  also pass a test. See Counterexamples.IdentityLayer for a case
  where strict removal fails.
-}
module Towers.Skew.Composition.Unitors where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Adjoint using (module NaturalBijection)
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Span.Map using (SpanMap)
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Lagging.Span using (withLag; withOutputLag; alreadySafe)

open Functor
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
    (homeTransition f , f) , A.⋆IdL _ ∙ sym (A.⋆IdR _)
  insertLeft P ids .map .F-id = ΣPathP
    (ΣPathP (homeLeg .F-id , refl) , isProp→PathP (λ _ → A.isSetHom _ _) _ _)
  insertLeft P ids .map .F-seq f g = ΣPathP
    (ΣPathP (homeLeg .F-seq f g , refl) , isProp→PathP (λ _ → A.isSetHom _ _) _ _)
  insertLeft P ids .leg₁ = Functor≡ (λ _ → refl) (λ _ → refl)
  insertLeft P ids .leg₂ = Functor≡ (λ _ → refl) (λ _ → refl)

  module _ (P : Test A) where
    private module L = View (withLag I P)

    -- z packages ((a , x) , d) with evidence that P allows d.
    -- Keep x. The home state moves from a to homeState x along d.
    removeLeft : Functor L.W W
    removeLeft .F-ob z = z .fst .fst .snd
    removeLeft .F-hom f = f .fst .snd
    removeLeft .F-id = refl
    removeLeft .F-seq _ _ = refl

    -- The lag is already in z. The commuting square already in f
    -- gives naturality, with the equality read in reverse.
    leftLag : NatTrans L.homeLeg (homeLeg ∘F removeLeft)
    leftLag .N-ob z = z .fst .snd
    leftLag .N-hom f = sym (f .snd)

    leftLagSimple : ∀ z → P (leftLag ⟦ z ⟧)
    leftLagSimple z = z .snd

    -- A morphism into an inserted identity is determined by its
    -- second component. The square forces the first component.
    leftAdjunction : (ids : ∀ {x} → P (A.id {x})) →
      removeLeft ⊣ (insertLeft P ids .map)
    leftAdjunction _ .adjIso {c = z} .fun g =
      ((leftLag ⟦ z ⟧ A.⋆ homeTransition g) , g) , sym (A.⋆IdR _)
    leftAdjunction _ .adjIso .inv f = f .fst .snd
    leftAdjunction _ .adjIso .sec ((u , g) , p) =
      ΣPathP (ΣPathP (p ∙ A.⋆IdR u , refl) ,
        isProp→PathP (λ _ → A.isSetHom _ _) _ _)
    leftAdjunction _ .adjIso .ret _ = refl
    leftAdjunction _ .adjNatInD {c = z} f k =
      ΣPathP (ΣPathP (cong (A._⋆_ (leftLag ⟦ z ⟧)) (F-seq homeLeg f k) ∙
        sym (A.⋆Assoc _ _ _) , refl) ,
        isProp→PathP (λ _ → A.isSetHom _ _) _ _)
    leftAdjunction _ .adjNatInC _ _ = refl

  -- Pair x with its concrete state and an empty concrete lag.
  insertRight : (S : Test C) → (∀ {x} → S (C.id {x})) →
    SpanMap I (withOutputLag I S)
  insertRight S ids .map .F-ob x = (((x , awayState x) , C.id) , ids)
  insertRight S ids .map .F-hom f =
    (f , awayTransition f) , C.⋆IdL _ ∙ sym (C.⋆IdR _)
  insertRight S ids .map .F-id = ΣPathP
    (ΣPathP (refl , awayLeg .F-id) , isProp→PathP (λ _ → C.isSetHom _ _) _ _)
  insertRight S ids .map .F-seq f g = ΣPathP
    (ΣPathP (refl , awayLeg .F-seq f g) , isProp→PathP (λ _ → C.isSetHom _ _) _ _)
  insertRight S ids .leg₁ = Functor≡ (λ _ → refl) (λ _ → refl)
  insertRight S ids .leg₂ = Functor≡ (λ _ → refl) (λ _ → refl)

  module _ (S : Test C) where
    private module R = View (withOutputLag I S)

    -- Here z packages ((x , c) , d) with evidence that S allows d.
    -- Keep x. Now d goes from awayState x to c.
    removeRight : Functor R.W W
    removeRight .F-ob z = z .fst .fst .fst
    removeRight .F-hom f = f .fst .fst
    removeRight .F-id = refl
    removeRight .F-seq _ _ = refl

    rightLag : NatTrans (awayLeg ∘F removeRight) R.awayLeg
    rightLag .N-ob z = z .fst .snd
    rightLag .N-hom f = sym (f .snd)

    rightLagSimple : ∀ z → S (rightLag ⟦ z ⟧)
    rightLagSimple z = z .snd

    -- For a transition from an inserted identity to z, the first
    -- component g determines the second. Follow the concrete transition
    -- of g by the stored lag of z. This reverses the adjunction above.
    rightAdjunction : (ids : ∀ {x} → S (C.id {x})) →
      (insertRight S ids .map) ⊣ removeRight
    rightAdjunction _ .adjIso .fun f = f .fst .fst
    rightAdjunction _ .adjIso {d = z} .inv g =
      (g , (awayTransition g C.⋆ rightLag ⟦ z ⟧)) , C.⋆IdL _
    rightAdjunction _ .adjIso .sec _ = refl
    rightAdjunction _ .adjIso .ret ((g , v) , p) =
      ΣPathP (ΣPathP (refl , sym p ∙ C.⋆IdL v) ,
        isProp→PathP (λ _ → C.isSetHom _ _) _ _)
    rightAdjunction _ .adjNatInD _ _ = refl
    rightAdjunction _ .adjNatInC {d = z} g h =
      ΣPathP (ΣPathP (refl ,
        cong (λ f → f C.⋆ rightLag ⟦ z ⟧) (F-seq awayLeg h g) ∙
        C.⋆Assoc _ _ _) , isProp→PathP (λ _ → C.isSetHom _ _) _ _)
