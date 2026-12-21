{-
  When realization and observation share a span, interpreting a
  concrete transition amounts to lifting it between the two given
  witnesses and reading the abstract transition off that lift.

  For example, the log bit in Counterexamples.Confusion gives two
  lifts but one abstract answer. The three equivalences below
  separate existence, agreement on the answer, and uniqueness of
  the lift. None requires unique witnesses for states.
-}
module Towers.Skew.Interpretability.Aligned where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.Trips
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; isPropIsEquiv; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels
  using (isContrRetract; isPropΠ2; isPropΠ3; isPropΠ5; isPropImplicitΠ2)
import Towers.Interpretability as Implementation
open import Towers.Skew.Interpretability.Base

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open DirectionalView I
  private
    shared = aligned I
    rel = alignedCorrespondence I

  alignedWeakInterpretability :
    Implementation.WeakInterpretability I ≃ WeakInterpretability shared rel
  alignedWeakInterpretability = propBiimpl→Equiv
    (isPropΠ3 λ _ _ _ → PT.squash₁)
    (isPropΠ3 λ _ _ _ → PT.squash₁)
    (λ lift x y f → PT.map (λ (g , p) → abstractTransition g , g , p , refl) (lift x y f))
    (λ answer x y f → PT.map (λ (_ , g , p , _) → g , p) (answer x y f))

  -- Two answers over f give lifts with the same concrete projection.
  -- Conversely test agreement using each lift's own abstract projection.
  alignedInterpretability :
    Implementation.Interpretability I ≃ Interpretability shared rel
  alignedInterpretability = ≃-× alignedWeakInterpretability
    (propBiimpl→Equiv
      (isPropImplicitΠ2 λ _ _ → isPropΠ3 λ _ _ _ → Category.isSetHom A _ _)
      (isPropΠ5 λ _ _ _ _ _ → Category.isSetHom A _ _)
      (λ agree x y f (_ , g , p , a) (_ , k , q , b) →
        sym a ∙ agree g k (p ∙ sym q) ∙ b)
      (λ agree {x} {y} g k p → agree x y (concreteTransition k)
        (abstractTransition g , g , p , refl) (abstractTransition k , k , refl , refl)))

  -- Full faithfulness of concreteLeg gives a unique witness transition g over f.
  -- Projecting g through abstractLeg then determines h. No embedding of states
  -- is needed here because x and y are already fixed.
  fullyFaithful→unique : Implementation.isFullyFaithful I →
    UniqueWitnessedInterpretation (aligned I) (alignedCorrespondence I)
  fullyFaithful→unique ff x y f =
    uniqueInStages {Q = λ g h → abstractTransition g ≡ h}
      (ff x y .isEquiv.equiv-proof f)
      (λ w → isContrSingl (abstractTransition (w .fst)))

  -- Conversely, forget the abstract answer h. We can reconstruct
  -- it from the lift g, so the lift itself is unique.
  unique→fullyFaithful : UniqueWitnessedInterpretation (aligned I) (alignedCorrespondence I) →
    Implementation.isFullyFaithful I
  unique→fullyFaithful unique x y .isEquiv.equiv-proof f =
    isContrRetract (λ { (g , p) → abstractTransition g , g , p , refl })
      (λ { (_ , g , p , _) → g , p }) (λ _ → refl) (unique x y f)

  -- In the aligned case the evidence contains the lift itself.
  -- Even two lifts with the same abstract transition would violate uniqueness.
  alignedUniqueWitness : Implementation.isFullyFaithful I ≃
    UniqueWitnessedInterpretation shared rel
  alignedUniqueWitness = propBiimpl→Equiv
    (isPropΠ2 λ _ _ → isPropIsEquiv _)
    (isPropΠ3 λ _ _ _ → isPropIsContr)
    fullyFaithful→unique unique→fullyFaithful

uniqueWitnessId : ∀ {ℓ} (C : Computation {ℓ}) →
  UniqueWitnessedInterpretation (aligned (idImpl C)) (alignedCorrespondence (idImpl C))
uniqueWitnessId C = fullyFaithful→unique (idImpl C) (Implementation.fullyFaithfulId {A = C})

interpretabilityId : ∀ {ℓ} (C : Computation {ℓ}) →
  Interpretability (aligned (idImpl C)) (alignedCorrespondence (idImpl C))
interpretabilityId C = unique→interpretable (aligned (idImpl C))
  (alignedCorrespondence (idImpl C)) (uniqueWitnessId C)

weakInterpretabilityId : ∀ {ℓ} (C : Computation {ℓ}) →
  WeakInterpretability (aligned (idImpl C)) (alignedCorrespondence (idImpl C))
weakInterpretabilityId C = interpretabilityId C .fst
