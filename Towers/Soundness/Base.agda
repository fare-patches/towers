{-
  A sound implementation presents its observable states as a full
  subcategory of the concrete computation. Between fixed endpoints
  each concrete transition has a unique lift. Each concrete state
  has at most one observation witness.
-}
module Towers.Soundness.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding using (isEmbedding)
open import Towers.Implementation
open import Towers.Structural using (isFullyFaithful)

module _ {ℓ} where
  private variable
    A C : Computation {ℓ}

  isSound : Implementation A C → Type ℓ
  isSound I = isEmbedding (View.concrete I) × isFullyFaithful I
