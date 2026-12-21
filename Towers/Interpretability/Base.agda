{-
  Fix two safe point witnesses. Can we tell what a concrete transition
  between them did in the abstract computation? Users can observe
  side effects even when the computation returns to its starting state.

  A print service can return to idle after printing one copy or two.
  If the abstract transitions record the copies printed, interpreting
  the concrete transition tells us which happened.

  WeakInterpretability requires a lift to exist. Interpretability also
  requires all lifts to agree on the abstract transition.
  FaithfulInterpretability makes the lift itself unique. This is full
  faithfulness of the concrete leg j. All three fix the endpoint
  witnesses in advance.

  Ordinary Interpretability suffices to count copies. A reflective
  computation replacing the print service at runtime might also use
  the lift to see which print jobs correspond to which device commands.
  FaithfulInterpretability lets it reconstruct that lift from the
  concrete transition and the two safe point witnesses.

  StrongInterpretability also makes the witness at each concrete
  safe point unique. This is a full embedding of the concrete leg.
  It does not tell us whether a given state is a safe point. We
  can read the span directly as a partial functor.

  Saving fewer witnesses may cost us more work maintaining the
  representation during execution and reconstructing witnesses
  when we reflect.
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

  FaithfulInterpretability : Implementation A C → Type ℓ
  FaithfulInterpretability = isFullyFaithful

  FullEmbedding : Functor A C → Type ℓ
  FullEmbedding F = isEmbedding (Functor.F-ob F) × Functor.isFullyFaithful F

  isFullEmbedding : Implementation A C → Type ℓ
  isFullEmbedding I = FullEmbedding (DirectionalView.concreteLeg I)

  -- Aligned composition matches safe points directly. For this
  -- same span, the skew definition with its induced correspondence
  -- and identity slack in both directions is equivalent to this one
  -- (Skew.Interpretability.Strong.alignedStrongInterpretability).
  -- Other slack tests add a requirement. Even the identity span
  -- can fail it if we may read now or after finishing a store.
  StrongInterpretability : Implementation A C → Type ℓ
  StrongInterpretability = isFullEmbedding
