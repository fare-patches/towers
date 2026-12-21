{-
  Can we read a concrete safe point unambiguously? We ask this
  separately for observation and realization. On either side, a
  concrete state has at most one witness, and a concrete transition
  between witnessed states has exactly one corresponding transition
  between those witnesses.

  For example, a debugger and a loader may each assign a unique
  source location to a machine address. These requirements alone
  do not make them agree with each other at that address.

  Testing both concrete legs separately misses the transition from
  a realization to an observation. Examples.DisjointSafePoints has
  both embeddings but no sound interpretation. Conversely,
  Counterexamples.SkewInterpretability shows that neither is necessary.
-}
module Towers.Counterexamples.FullEmbeddings where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
import Towers.Interpretability as Implementation
open import Towers.Skew.Base

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} where
  -- Implementation.isFullEmbedding tests the right leg. Put C on the right
  -- for both tests.
  hasFullEmbeddings : SkewImplementation A C → Type ℓ
  hasFullEmbeddings I =
    Implementation.isFullEmbedding (realize I) ×
    Implementation.isFullEmbedding (converseSpan (observe I))

  alignedEmbeddings : (I : Implementation A C) → Implementation.isFullEmbedding I →
    hasFullEmbeddings (aligned I)
  alignedEmbeddings I emb = emb , emb

embeddingsId : ∀ {ℓ} (C : Computation {ℓ}) → hasFullEmbeddings (aligned (idImpl C))
embeddingsId C = alignedEmbeddings (idImpl C) (Implementation.fullEmbeddingId {A = C})
