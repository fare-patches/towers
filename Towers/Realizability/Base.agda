{-
  Ask a debugger to execute a statement that writes a line of output.
  May it execute the next statement too?

  WeakRealizability allows it, even if that prints another line.
  Realizability can forbid further output while allowing bookkeeping.
  Both test the continuation after the request (see Towers.Return).

  StrongRealizability requires exactly the requested abstract effect.
  Its two tests serve different purposes. The abstract test selects
  which requests we promise to handle. The concrete test limits the
  work we may do to carry out each such request.
-}
module Towers.Realizability.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Modalities.Family
  using (ModalFamily; identityFamily; propTruncFamily)
open import Cubical.Modalities.Modality using (Modality)
open import Towers.Implementation
open import Towers.Test

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open Implementation I

  -- We choose the final bridge state y. Its abstract state must be
  -- the requested destination z, and the bridge transition must
  -- project to h itself, even if other transitions also end at z.
  Realization : Test C → (x : B.ob) → {z : Category.ob A} →
    A [ abstractState x , z ] → Type ℓ
  Realization isSimpleC x {z} h =
    Σ[ y ∈ B.ob ] Σ[ g ∈ B.Hom[ x , y ] ] isSimpleC (concreteTransition g) ×
      (Σ[ p ∈ abstractState y ≡ z ] PathP (λ i → A [ abstractState x , p i ])
        (abstractTransition g) h)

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
  StrongStepRealizability atomic = StrongRealizability atomic (anyTransition C)

  StrongRealizabilityForAllTransitions : Type ℓ
  StrongRealizabilityForAllTransitions =
    StrongStepRealizability (anyTransition A)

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
