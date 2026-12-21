{-
  Fix two safe point witnesses. Can we tell what a concrete transition
  between them did in the abstract computation? Users can observe
  side effects even when the computation returns to its starting state.

  A print service can return to idle after printing one copy or two.
  If the abstract transitions record the copies printed, interpreting
  the concrete transition tells us which happened.

  WeakInterpretability requires a lift to exist. Interpretability also
  requires all lifts to agree on the abstract transition.
  StrongInterpretability makes the lift itself unique. This is full
  faithfulness of the concrete leg j. All three fix the endpoint
  witnesses in advance.

  A full embedding also determines each witness from its concrete
  state. Then we can read the span directly as a partial functor.
-}
module Towers.Interpretability.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Categories.Functor.Base using (Functor)
open import Towers.Implementation
open import Towers.Structural using (isFull; isLocallyInjective)
open import Towers.Structural public using (isFullyFaithful)

module _ {ℓ} where
  private variable
    A C : Computation {ℓ}

  WeakInterpretability : Implementation A C → Type ℓ
  WeakInterpretability = isFull

  Interpretability : Implementation A C → Type ℓ
  Interpretability I = WeakInterpretability I × isLocallyInjective I

  StrongInterpretability : Implementation A C → Type ℓ
  StrongInterpretability = isFullyFaithful

  FullEmbedding : Functor A C → Type ℓ
  FullEmbedding F = isEmbedding (Functor.F-ob F) × Functor.isFullyFaithful F

  isFullEmbedding : Implementation A C → Type ℓ
  isFullEmbedding I = FullEmbedding (DirectionalView.concreteLeg I)
