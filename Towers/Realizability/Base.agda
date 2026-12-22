{-
  Given a concrete representative, how closely can we follow a
  requested abstract transition? StrongRealizability matches the
  transition exactly. WeakRealizability allows any continuation.
  Realizability (in Towers.Observation.Base) tests that continuation.

  A debugger might have to stop just after a requested assignment,
  be allowed to continue to any later safe point, or have permission
  to continue only while no further output is produced.

  For strong realizability the abstract test selects the requests
  and the concrete test constrains their lifts. Neither test permits
  changing the requested abstract transition.
-}
module Towers.Realizability.Base where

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

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open Implementation I

  Realization : Test C → (x : B.ob) → {z : Category.ob A} →
    A [ abstractState x , z ] → Type ℓ
  Realization isSimpleC x {z} h =
    Σ[ y ∈ B.ob ] Σ[ g ∈ B.Hom[ x , y ] ] isSimpleC (concreteTransition g) ×
      (Σ[ p ∈ abstractState y ≡ z ] PathP (λ i → A [ abstractState x , p i ])
        (abstractTransition g) h)

  -- The caller chooses the prefix. The implementation chooses the
  -- continuation, with no simplicity requirement on either part.
  WeakRealizability : Type ℓ
  WeakRealizability = (x : B.ob) {z : Category.ob A}
    (h : A [ abstractState x , z ]) →
    Σ[ y ∈ B.ob ] Σ[ f ∈ B.Hom[ x , y ] ] Σ[ k ∈ A [ z , abstractState y ] ]
      abstractTransition f ≡ (h ⋆⟨ A ⟩ k)

-- Apply the modality to each answer, so a mere lift of each transition
-- does not require choosing a single function that supplies all lifts.
module ModalStrongRealizability (D : ModalFamily) {ℓ} {A C : Computation {ℓ}}
                    (I : Implementation A C) where
  open Implementation I
  open Modality (ModalFamily.modalityAt D {ℓ}) using (◯)

  -- The abstract test selects requests. The concrete test constrains
  -- the transition that answers each request. The caller supplies the starting
  -- representative x and the implementation chooses the destination.
  StrongRealizability : Test A → Test C → Type ℓ
  StrongRealizability isSimpleA isSimpleC = (x : B.ob) {z : Category.ob A}
    (h : A [ abstractState x , z ]) → isSimpleA h → ◯ (Realization I isSimpleC x h)

  -- The test designates abstract steps. Their concrete realizations
  -- may be arbitrary transitions.
  StrongStepRealizability : Test A → Type ℓ
  StrongStepRealizability atomic = StrongRealizability atomic (λ _ → Unit* {ℓ})

  StrongRealizabilityForAllTransitions : Type ℓ
  StrongRealizabilityForAllTransitions =
    StrongRealizability (λ _ → Unit* {ℓ}) (λ _ → Unit* {ℓ})

  -- Conversion lifts the abstract identity along a path of meanings.
  Convertibility : Type ℓ
  Convertibility = (x y : B.ob) (p : abstractState x ≡ abstractState y) →
    ◯ (Σ[ f ∈ B.Hom[ x , y ] ] abstractTransition {x} {y} f ≡
      subst (λ a → A [ abstractState x , a ]) p (Category.id A))

-- StrongRealizability and Convertibility supply witnesses. Their is-prefixed
-- variants assert existence separately for each request.
open ModalStrongRealizability identityFamily public
  using (StrongRealizability; StrongStepRealizability; StrongRealizabilityForAllTransitions
        ; Convertibility)
open ModalStrongRealizability propTruncFamily public using () renaming
  ( StrongRealizability to isStronglyRealizable
  ; StrongStepRealizability to isStrongStepRealizable
  ; StrongRealizabilityForAllTransitions to isStronglyRealizableForAllTransitions
  ; Convertibility to isConvertible
  )
