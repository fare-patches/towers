{-
  Equip each system with a test for simple transitions. The same test
  on the middle system governs both upper recovery and lower lifting.
-}
module Towers.Suffix.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Towers.Implementation
open import Towers.Test
open import Towers.Completeness.Base
open import Towers.Observation.Base

module _ {ℓ} where

  open SimpleSystem

  ObservabilityAndCompleteness : (A C : SimpleSystem {ℓ}) →
    Implementation (base A) (base C) → Type ℓ
  ObservabilityAndCompleteness A C I =
    Observability I (simple C) × Completeness I (simple A) (simple C)
