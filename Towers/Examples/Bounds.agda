{-
  The identity implementation meets every length threshold with
  the same threshold on the concrete side.
-}
module Towers.Examples.Bounds where

open import Towers.Implementation
open import Towers.Progress.Measure
open import Towers.Liveness.Bounds using (UniformLiveness; uniformLiveId)

module _ {ℓ} {C : System {ℓ}} (μ : ProgressMeasure C) where
  open ProgressMeasure μ

  sameThreshold : UniformLiveness (idImpl C) atLeast atLeast
  sameThreshold = uniformLiveId C atLeast
