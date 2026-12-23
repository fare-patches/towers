{-
  How much more machine work can it take to observe a program
  implemented through an intermediate language M?

  Suppose the machine needs at most r instructions to reach a point
  where we can read the state of M. The upper layer may ask for a
  few more steps in M to reach a program observation point. If the
  machine can execute exactly those steps in at most l instructions,
  the whole observation costs at most r + l instructions.

  The same argument works for any subadditive cost on machine runs.
-}
module Towers.Appendix.BoundedObservability where

open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Categories.Category
open import Towers.Straight.Base
open import Towers.Test using (Test; within; withinCompose)
open import Towers.Straight.Observability using (Observability)
open import Towers.Straight.Realizability using (StrongRealizability)
open import Towers.Straight.Composition using (observableCompose)

module _ {ℓ} {A M C : Computation {ℓ}} (U : StraightImplementation A M)
  (L : StraightImplementation M C) (cost : ∀ {x y} → C [ x , y ] → ℕ) where
  private
    budget = within {C = C} cost

  boundedObservableCompose :
    (subadditive : ∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
      cost (s ⋆⟨ C ⟩ t) ≤ cost s + cost t) →
    (isSimpleM : Test M) (r l : ℕ) →
    Observability U isSimpleM →
    Observability L (budget r) →
    StrongRealizability L isSimpleM (budget l) →
    Observability (U I⋆ L) (budget (r + l))
  boundedObservableCompose subadditive isSimpleM r l =
    observableCompose U L {isSimpleM} {isSimpleM}
      {budget r} {budget l} {budget (r + l)} (λ _ p → p)
      (withinCompose {C = C} cost subadditive r l)
