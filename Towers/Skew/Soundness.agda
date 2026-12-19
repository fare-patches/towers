{-
  A concrete checkpoint has at most one witness on each side.
  Between two checkpoints on the same side every concrete effect
  has a unique lift. The two sides may still disagree at a state
  where both are defined.

  Exact composition preserves both full embeddings. A comma witness
  also records a middle lag. Different lags may lead to different
  meanings of the same concrete state (Counterexamples.SkewUnit).
-}
module Towers.Skew.Soundness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding using (isEmbedding-∘)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.PathPullback
  using (module PathPullback)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.Categories.Span.Relation using (fullyFaithfulLeftCompose)
open import Towers.Implementation
open import Towers.Soundness
open import Towers.Skew.Base

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} where
  isSkewSound : SkewImplementation A C → Type ℓ
  isSkewSound I = isSound (realize I) × isSound (converseSpan (observe I))

  alignedSound : (I : Implementation A C) → isSound I →
    isSkewSound (aligned I)
  alignedSound I sound = sound , sound

skewSoundId : ∀ {ℓ} (C : Computation {ℓ}) → isSkewSound (aligned (idImpl C))
skewSoundId C = alignedSound (idImpl C) (soundId {A = C})

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  skewSoundExact : isSkewSound U → isSkewSound L →
    isSkewSound (composeExact U L)
  skewSoundExact (ur , uo) (lr , lo) =
    soundCompose (realize U) (realize L) ur lr ,
    isEmbedding-∘ (lo .fst) (P.embedding₁ (uo .fst)) ,
    fullyFaithfulLeftCompose (observe L) (observe U) (lo .snd) (uo .snd)
    where module P = PathPullback (View.j (observe L)) (View.φ (observe U))
