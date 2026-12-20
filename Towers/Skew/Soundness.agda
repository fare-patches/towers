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
  before applying isSound. For aligned implementations the same
  proof works twice. Under comma composition even the choice of lag
  can change the meaning (Towers.Counterexamples.IdentityLayer).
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
  -- isSound tests the right leg. Both tests below must concern C.
  isSkewSound : SkewImplementation A C → Type ℓ
  isSkewSound I = isSound (realize I) × isSound (converseSpan (observe I))

  alignedSound : (I : Implementation A C) → isSound I →
    isSkewSound (aligned I)
  alignedSound I sound = sound , sound

skewSoundId : ∀ {ℓ} (C : Computation {ℓ}) → isSkewSound (aligned (idImpl C))
skewSoundId C = alignedSound (idImpl C) (soundId {A = C})
