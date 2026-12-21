{-
  We test canonical interpretability separately for the realization
  span and the reversed observation span. In each case a
  concrete state has at most one witness, and a concrete transition
  between witnessed states has exactly one corresponding transition
  between those witnesses.

  For example, a debugger and a loader may each assign a unique
  source location to a machine address. These requirements alone
  do not make them agree with each other at that address.

  Testing both concrete legs separately misses the transition from
  a realization to an observation. Examples.DisjointSafePoints has
  both embeddings but no interpretation. Conversely,
  Counterexamples.SkewInterpretability shows that neither is necessary.
-}
module Towers.Skew.CanonicalCrossings where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
import Towers.Interpretability as Implementation
open import Towers.Skew.Base

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} where
  -- Put the concrete computation C on the right for both tests.
  CanonicalCrossings : SkewImplementation A C → Type ℓ
  CanonicalCrossings I =
    Implementation.CanonicalInterpretability (realize I) ×
    Implementation.CanonicalInterpretability (converseSpan (observe I))

  alignedCanonicalCrossings : (I : Implementation A C) →
    Implementation.CanonicalInterpretability I →
    CanonicalCrossings (aligned I)
  alignedCanonicalCrossings I emb = emb , emb

canonicalCrossingsId : ∀ {ℓ} (C : Computation {ℓ}) → CanonicalCrossings (aligned (idImpl C))
canonicalCrossingsId C = alignedCanonicalCrossings (idImpl C) (Implementation.canonicalInterpretabilityId {A = C})
