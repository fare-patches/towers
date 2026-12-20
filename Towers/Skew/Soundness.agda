{-
  Can we read a concrete safe point unambiguously? We ask this
  separately for observation and realization. On either side, a
  concrete state has at most one witness, and a concrete transition
  between witnessed states has exactly one corresponding transition
  between those witnesses.

  For example, a debugger and a loader may each assign a unique
  source location to a machine address. These requirements alone
  do not make them agree with each other at that address.

  Each leg into the concrete computation must be a full embedding.
  Observation puts that leg on the left, so we exchange the legs
  before applying Implementation.isFullEmbedding. The skew test still
  requires unique witnesses, so aligned soundness alone does not
  suffice here. Under comma composition even the choice of lag
  can change the meaning. See Skew.Soundness.Composition
  for the exact condition and Counterexamples.SkewSoundness for
  failures on both states and transitions.
-}
module Towers.Skew.Soundness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
import Towers.Soundness as Implementation
open import Towers.Skew.Base

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} where
  -- Implementation.isFullEmbedding tests the right leg. Put C on the right
  -- for both tests.
  isSound : SkewImplementation A C → Type ℓ
  isSound I =
    Implementation.isFullEmbedding (realize I) ×
    Implementation.isFullEmbedding (converseSpan (observe I))

  alignedSound : (I : Implementation A C) → Implementation.isFullEmbedding I →
    isSound (aligned I)
  alignedSound I sound = sound , sound

soundId : ∀ {ℓ} (C : Computation {ℓ}) → isSound (aligned (idImpl C))
soundId C = alignedSound (idImpl C) (Implementation.fullEmbeddingId {A = C})
