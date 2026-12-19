{-
  Completeness lifts a requested abstract transition from a specified
  representative. Each layer chooses its own tests for simplicity.
-}
module Towers.Completeness.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (Unit*)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Modalities.Family
  using (ModalFamily; identityFamily; propTruncFamily)
open import Cubical.Modalities.Modality using (Modality)
open import Towers.Implementation
open import Towers.Test

module _ {ℓ} {A C : System {ℓ}} (I : Implementation A C) where
  open View I

  Realization : Test C → (x : O.ob) → {z : Category.ob A} →
    A [ φ ⟅ x ⟆ , z ] → Type ℓ
  Realization isSimpleC x {z} h =
    Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ x , y ] ] isSimpleC (effect g) ×
      (Σ[ p ∈ φ ⟅ y ⟆ ≡ z ] PathP (λ i → A [ φ ⟅ x ⟆ , p i ])
        (Functor.F-hom φ g) h)

  -- Fix the final representative and lift a concrete transition
  -- ending there. Its source must also admit a representative.
  BackwardLifting : Test A → Test C → Type ℓ
  BackwardLifting P Q = (z : O.ob) {x : Category.ob C}
    (f : C [ x , concrete z ]) → Q f →
    Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ y , z ] ] P (Functor.F-hom φ g) ×
      (Σ[ p ∈ concrete y ≡ x ]
        PathP (λ i → C [ p i , concrete z ]) (effect g) f)

  -- The caller chooses the prefix. The implementation chooses the
  -- continuation, with no simplicity requirement on either part.
  PrefixCompleteness : Type ℓ
  PrefixCompleteness = (x : O.ob) {z : Category.ob A}
    (h : A [ φ ⟅ x ⟆ , z ]) →
    Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ] Σ[ k ∈ A [ z , φ ⟅ y ⟆ ] ]
      Functor.F-hom φ f ≡ (h ⋆⟨ A ⟩ k)

-- Apply the modality to each answer, so a mere lift of every request
-- does not require choosing a single function that supplies all lifts.
module ModalCompleteness (D : ModalFamily) {ℓ} {A C : System {ℓ}}
                    (I : Implementation A C) where
  open View I
  open Modality (ModalFamily.modalityAt D {ℓ}) using (◯)

  Completeness : Test A → Test C → Type ℓ
  Completeness isSimpleA isSimpleC = (x : O.ob) {z : Category.ob A}
    (h : A [ φ ⟅ x ⟆ , z ]) → isSimpleA h → ◯ (Realization I isSimpleC x h)

  -- The test designates abstract steps. Their concrete realizations
  -- may be arbitrary transitions.
  StepCompleteness : Test A → Type ℓ
  StepCompleteness atomic = Completeness atomic (λ _ → Unit* {ℓ})

  CompletenessForAllTransitions : Type ℓ
  CompletenessForAllTransitions =
    Completeness (λ _ → Unit* {ℓ}) (λ _ → Unit* {ℓ})

  -- Conversion lifts the abstract identity along a path of meanings.
  Convertibility : Type ℓ
  Convertibility = (x y : O.ob) (p : φ ⟅ x ⟆ ≡ φ ⟅ y ⟆) →
    ◯ (Σ[ f ∈ O.Hom[ x , y ] ] Functor.F-hom φ {x} {y} f ≡
      subst (λ a → A [ φ ⟅ x ⟆ , a ]) p (Category.id A))

open ModalCompleteness identityFamily public
  using (Completeness; StepCompleteness; CompletenessForAllTransitions
        ; Convertibility)
open ModalCompleteness propTruncFamily public using () renaming
  ( Completeness to isComplete
  ; StepCompleteness to isStepComplete
  ; CompletenessForAllTransitions to isCompleteForAllTransitions
  ; Convertibility to isConvertible
  )
