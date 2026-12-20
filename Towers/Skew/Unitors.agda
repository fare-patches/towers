{-
  Baumann2025, §2.5, restricted to admissible lags. On the apexes,
  forgetting an extra identity layer is adjoint to inserting it.
  The displaced endpoint is compared by the lag itself, so forgetting
  is generally only a lax map of spans (Counterexamples.SkewUnit).
  The test may carry data. Only insertion needs evidence, for identities.
-}
module Towers.Skew.Unitors where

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
open import Towers.Comma
open import Towers.Skew.Laws using (insertLeft; insertRight)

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

  module _ (P : Test A) where
    private module L = View (restrictedCommaCompose (idImpl A) I P)

    removeLeft : Functor L.O O
    removeLeft .F-ob z = z .fst .fst .snd
    removeLeft .F-hom f = f .fst .snd
    removeLeft .F-id = refl
    removeLeft .F-seq _ _ = refl

    leftLag : NatTrans L.φ (φ ∘F removeLeft)
    leftLag .N-ob z = z .fst .snd
    leftLag .N-hom f = sym (f .snd)

    leftLagSimple : ∀ z → P (leftLag ⟦ z ⟧)
    leftLagSimple z = z .snd

    -- A morphism into an inserted identity is determined by its
    -- second component. The square forces the first component.
    leftAdjunction : (ids : ∀ {x} → P (A.id {x})) →
      removeLeft ⊣ (insertLeft I P ids .map)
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

  module _ (S : Test C) where
    private module R = View (restrictedCommaCompose I (idImpl C) S)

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

    rightAdjunction : (ids : ∀ {x} → S (C.id {x})) →
      (insertRight I S ids .map) ⊣ removeRight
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
