{-
  Can the concrete computation still do the work that remains?
  In Parity each layer preserves the ability to run. Whether
  the stack does too depends on how we compose the layers.
-}
module Towers.Examples.Progress where

-- Both layers let a running computation resume after any prefix.
-- Straight composition loses this guarantee as soon as the clocks
-- need to advance. The skew stack can round up to an even tick.
module Parity where
  open import Cubical.Foundations.Prelude hiding (lower)
  open import Cubical.Data.Sigma
  open import Cubical.Data.Unit using (tt; tt*)
  open import Cubical.Data.Empty using (⊥)
  open import Cubical.Data.Nat using (suc)
  open import Cubical.Data.Nat.Order
  open import Cubical.Categories.Category
  open import Towers.Straight.Base
  open import Towers.Examples.Fixtures.Parity
  open import Towers.Liveness.Progress using (module JourneyProgress)
  open import Towers.Test using (Test; anyTransition)
  open import Towers.Straight.AsSkew using (fromStraight)
  open import Towers.Skew.Composition using (module Stack)
  import Towers.Skew.Progress as SP
  import Towers.Skew.Base as SB

  -- The upper layer preserves the ability to make abstract progress
  -- however far the intermediate computation has advanced.
  upperPreservesRunning : JourneyProgress.RunningPreservation upper P
  -- Choose an even tick at or beyond n and take its successor.
  upperPreservesRunning x _ {n} f with evenAtLeast n
  ... | k , e , p =
    ((suc k , e) , ≤-suc (≤-trans f p) , ≤-suc p , tt* , isProp≤ _ _) ,
    suc-≤-suc (≤-trans f p)

  -- The lower layer can still accomplish intermediate progress after any concrete prefix.
  lowerPreservesRunning : JourneyProgress.RunningPreservation lower Q
  -- Advance two more ticks from the end of the prefix.
  lowerPreservesRunning x _ {n , e} f =
    ((suc (suc n) , e) , ≤-suc (≤-suc f) , ≤-suc ≤-sucℕ , tt* , isProp≤ _ _) ,
    suc-≤-suc (suc-≤-suc f)

  -- Both layers preserve Running, yet their straight composite fails to do so.
  runningPreservationFails : JourneyProgress.RunningPreservation (upper I⋆ lower) P → ⊥
  -- Ask at zero, before any concrete step. Returning at zero makes
  -- no progress, and a later return would require an odd tick to be even.
  runningPreservationFails keep with keep start
    ((1 , tt) , zero-≤ , ≤-refl) (Category.id C)
  ... | (y , _) , p = onlyZero y p

  -- Allow the lower layer to round an intermediate request up to an
  -- even tick. The two layers then need never synchronize again.
  module _ (up : Test M) where
    private
      module K = Stack (fromStraight upper) (fromStraight lower) up (anyTransition M)

      -- Every concrete run ends at an even tick and can be observed immediately.
      observeEven : SB.Observability (fromStraight lower) (λ {x} {y} → anyTransition C {x} {y})
      -- The endpoint already carries evidence of evenness.
      observeEven x {z} f = z , f , ≤-refl , tt* , isProp≤ _ _

      -- Every intermediate request can be realized with unrestricted slack.
      roundUp : SB.Realizability (fromStraight lower) (anyTransition M)
      -- Continue from the requested tick to an even tick.
      roundUp x {n} f with evenAtLeast n
      ... | k , e , p = (k , e) , ≤-trans f p , p , tt* , isProp≤ _ _

    -- After any concrete prefix from a realization point, the stack
    -- can still account for abstract progress and support resumption.
    skewPreservesRunning : SP.RunningPreservation K.stack P
    -- The upper layer returns to a realization point. The lower layer
    -- observes its current tick and realizes the requested continuation.
    skewPreservesRunning = SP.runningPreservationCompose (fromStraight upper)
      (fromStraight lower) up (anyTransition M) P
      (SP.returnToRealization (fromStraight upper) P upperPreservesRunning)
      observeEven roundUp
