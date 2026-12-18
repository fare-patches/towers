{-
  Natural-number thresholds for bounded liveness. With the same measure
  on both sides, the identity implementation can reuse each threshold.
-}
module Towers.Examples.Bounds where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test
open import Towers.Bounds using (module Bounds; uniformLiveId)

module _ {ℓ} {C : System {ℓ}} (len : ∀ {x y} → C [ x , y ] → ℕ) where
  atLeast : ℕ → Test C
  atLeast n f = Lift _ (n ≤ len f)

  sameThreshold : Bounds.UniformLiveness (idImpl C) atLeast atLeast
  sameThreshold = uniformLiveId C atLeast
