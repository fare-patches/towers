{-
  In an aligned implementation, realization and observation use
  the same span in opposite directions. Use that span to decide
  which answers are correct. Weak, ordinary and faithful interpretability
  then agree with their aligned definitions. Interpretability.Strong
  proves the same for strong interpretability with identity slack.

  Suppose two explanations of a write agree on every byte the user
  received but differ by an unused bit. If they give the same abstract
  transition, that bit is harmless for ordinary interpretability.
  It defeats faithful interpretability. See Counterexamples.Confusion.

  A lift is a transition between the two given witnesses that projects
  to the given concrete transition. Weak interpretability requires a
  lift to exist. Ordinary interpretability also requires all lifts to
  agree on the abstract transition. Faithful interpretability makes
  the lift unique.
-}
module Towers.Skew.Interpretability.Aligned where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Skew.Pair
open import Towers.Skew.Trips
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; isPropIsEquiv; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels
  using (∃!-compose; isContrRetract; isPropΠ2; isPropΠ3; isPropΠ5; isPropImplicitΠ2)
import Towers.Interpretability as Implementation
open import Towers.Skew.Interpretability.ForPair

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
  alignedFaithful : Implementation.FaithfulInterpretability I →
    FaithfulInterpretability (aligned I) (alignedCorrespondence I)
  alignedFaithful ff x y f =
    ∃!-compose {Q = λ g h → abstractTransition g ≡ h}
      (ff x y .isEquiv.equiv-proof f)
      (λ w → isContrSingl (abstractTransition (w .fst)))

  -- Conversely, forget the abstract answer h. We can reconstruct
  -- it from the lift g, so the lift itself is unique.
  faithfulAligned : FaithfulInterpretability (aligned I) (alignedCorrespondence I) →
    Implementation.FaithfulInterpretability I
  faithfulAligned unique x y .isEquiv.equiv-proof f =
    isContrRetract (λ { (g , p) → abstractTransition g , g , p , refl })
      (λ { (_ , g , p , _) → g , p }) (λ _ → refl) (unique x y f)

  -- In the aligned case the evidence contains the lift itself.
  -- Even two lifts with the same abstract transition would violate uniqueness.
  alignedFaithfulInterpretability : Implementation.FaithfulInterpretability I ≃
    FaithfulInterpretability shared rel
  alignedFaithfulInterpretability = propBiimpl→Equiv
    (isPropΠ2 λ _ _ → isPropIsEquiv _)
    (isPropΠ3 λ _ _ _ → isPropIsContr)
    alignedFaithful faithfulAligned

faithfulInterpretabilityId : ∀ {ℓ} (C : Computation {ℓ}) →
  FaithfulInterpretability (aligned (idImpl C)) (alignedCorrespondence (idImpl C))
faithfulInterpretabilityId C = alignedFaithful (idImpl C) (Implementation.faithfulInterpretabilityId {A = C})

interpretabilityId : ∀ {ℓ} (C : Computation {ℓ}) →
  Interpretability (aligned (idImpl C)) (alignedCorrespondence (idImpl C))
interpretabilityId C = faithful→ordinary (aligned (idImpl C))
  (alignedCorrespondence (idImpl C)) (faithfulInterpretabilityId C)

weakInterpretabilityId : ∀ {ℓ} (C : Computation {ℓ}) →
  WeakInterpretability (aligned (idImpl C)) (alignedCorrespondence (idImpl C))
weakInterpretabilityId C = interpretabilityId C .fst
