{-
  Fix two safe point witnesses. Can we tell what a concrete
  transition between them did in the abstract computation?
  This is the part of implementation soundness we study here.

  A debugger might record an extra bit on every transition. If both
  values give the same abstract transition, we can interpret the
  computation without reconstructing the bit. See Counterexamples.Confusion.

  WeakInterpretability requires a lift to exist. Interpretability also
  requires all lifts to agree on the abstract transition. Full faithfulness
  of the concrete leg j makes even the lift unique. StrongInterpretability
  further requires each concrete state to have at most one witness.
  Then we can read the span directly as a partial functor.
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

  FullEmbedding : Functor A C → Type ℓ
  FullEmbedding F = isEmbedding (Functor.F-ob F) × Functor.isFullyFaithful F

  isFullEmbedding : Implementation A C → Type ℓ
  isFullEmbedding I = FullEmbedding (DirectionalView.concreteLeg I)

  StrongInterpretability : Implementation A C → Type ℓ
  StrongInterpretability = isFullEmbedding
