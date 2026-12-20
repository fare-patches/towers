{-
  Fix witnesses for two concrete safe points. Every concrete transition
  between them must lift to exactly one transition between the witnesses.
  Applying φ to that lift tells us what happened in the abstract.

  A debugger can attach an unused bit to each witness. Either value
  works at either end of a transition. See Examples.ObservationWitnesses.

  Soundness asks that j be fully faithful. To read the span directly
  as a partial functor from concrete to abstract, we also need the
  concrete state to determine its witness. Full faithfulness only
  gives a unique isomorphism over the identity between two witnesses
  of the same state. They need not be equal in our categories.
-}
module Towers.Soundness.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Categories.Functor.Base using (Functor)
open import Towers.Implementation
open import Towers.Structural using (isFullyFaithful)

module _ {ℓ} where
  private variable
    A C : Computation {ℓ}

  isSound : Implementation A C → Type ℓ
  isSound I = isFullyFaithful I

  FullEmbedding : Functor A C → Type ℓ
  FullEmbedding F = isEmbedding (Functor.F-ob F) × Functor.isFullyFaithful F

  isFullEmbedding : Implementation A C → Type ℓ
  isFullEmbedding I = FullEmbedding (DirectionalView.concreteLeg I)
