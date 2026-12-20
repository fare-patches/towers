{-
  A concrete checkpoint has at most one witness on each side.
  Between two checkpoints on the same side every concrete effect
  has a unique lift. The two sides may still disagree at a state
  where both are defined.

  A comma witness also records a middle lag. Different lags may
  lead to different meanings of the same concrete state, as shown
  in Counterexamples.SkewUnit.
-}
module Towers.Skew.Soundness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Span.Base using (converseSpan)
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
