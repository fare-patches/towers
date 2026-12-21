{-
  Fix how we realized the input and observed the result. Can we
  interpret everything the concrete computation did in between?
  The abstract transition should account for visible side effects,
  even when those effects leave no trace in the final state.

  A service returns to idle after sending a receipt. Sending it twice
  also leaves the service idle. The recipient can tell the difference.
  To express that distinction, the abstract computation must distinguish
  the two transitions and the correspondence rel must account for sends.

  WeakInterpretability requires at least one answer accepted by rel.
  Interpretability requires all answers to agree on the abstract
  transition. FaithfulInterpretability also determines the evidence.
  For reflection, that evidence can itself be useful data. Suppose
  it relates each abstract send to the concrete writes that carried
  it. A metaprogram changing the service at runtime could inspect
  that grouping. FaithfulInterpretability lets us reconstruct it from
  the concrete transition, the realization and the observation.
  We still need those inputs, including any slack they record.
-}
module Towers.Skew.Interpretability.ForPair where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Skew.Pair
open import Towers.Skew.Trips

module _ {ℓ} {A C : Computation {ℓ}} (I : CrossingPair A C)
         (rel : TransitionCorrespondence I) where
  open DirectionalSkewView I

  WeakInterpretability : Type ℓ
  WeakInterpretability = ∀ r o f → PT.∥ Answer I rel r o f ∥₁

  Agreement : Type ℓ
  Agreement = ∀ r o f (p q : Answer I rel r o f) → p .fst ≡ q .fst

  Interpretability : Type ℓ
  Interpretability = WeakInterpretability × Agreement

  interpret : Interpretability → ∀ r o
    (f : C [ R.concreteState r , O.concreteState o ]) →
    A [ R.abstractState r , O.abstractState o ]
  interpret (exists , agree) r o f =
    PT.rec→Set (Category.isSetHom A) fst (agree r o f) (exists r o f)

  -- Every witnessed answer agrees with the transition we computed.
  interpretAgrees : (ok : Interpretability) → ∀ r o f (w : Answer I rel r o f) →
    interpret ok r o f ≡ w .fst
  interpretAgrees (exists , agree) r o f w = cong
    (PT.rec→Set (Category.isSetHom A) fst (agree r o f))
    (PT.squash₁ (exists r o f) PT.∣ w ∣₁)

  -- Now the evidence itself is determined. We still supply r and o.
  -- A concrete state alone need not tell us which witness to use.
  FaithfulInterpretability : Type ℓ
  FaithfulInterpretability = ∀ r o f → isContr (Answer I rel r o f)

  faithful→ordinary : FaithfulInterpretability → Interpretability
  faithful→ordinary unique =
    (λ r o f → PT.∣ unique r o f .fst ∣₁) ,
    (λ r o f p q → cong fst (isContr→isProp (unique r o f) p q))
