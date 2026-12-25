{-
  Observing a straight composite costs at most the sum of two
  concrete costs. First reach a point where we can read the
  intermediate state. Then execute whatever additional intermediate
  work the upper layer needs to reach an abstract safe point.

  The second run must finish where requested. An overshoot could
  take us past the very point we wanted to observe.
-}
module Towers.Appendix.BoundedObservability where

open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Categories.Category
open import Towers.Straight.Base
open import Towers.Test using (Test; within; withinCompose)
open import Towers.Straight.Observability using (Observability)
open import Towers.Straight.Realizability using (StrongRealizability)
open import Towers.Straight.Composition using (observabilityCompose)

module _ {ℓ} {A M C : Computation {ℓ}} (U : StraightImplementation A M)
  (L : StraightImplementation M C) (cost : ∀ {x y} → C [ x , y ] → ℕ) where
  private
    budget = within {C = C} cost

  -- The lower layer spends at most r reaching its own safe point and
  -- at most l carrying out the upper layer's remaining request exactly.
  boundedObservableCompose :
    (subadditive : ∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
      cost (s ⋆⟨ C ⟩ t) ≤ cost s + cost t) →
    (isSimpleM : Test M) (r l : ℕ) →
    Observability U isSimpleM →
    Observability L (budget r) →
    StrongRealizability L isSimpleM (budget l) →
    Observability (U I⋆ L) (budget (r + l))
  -- Use the same intermediate test for both layers. Subadditivity
  -- bounds the cost of the two consecutive concrete runs.
  boundedObservableCompose subadditive isSimpleM r l =
    observabilityCompose U L {isSimpleM} {isSimpleM}
      {budget r} {budget l} {budget (r + l)} (λ _ p → p)
      (withinCompose {C = C} cost subadditive r l)
