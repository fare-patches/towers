{-
  Measure the effect of a transition. Extending it on either side
  cannot decrease its value. Additivity is unnecessary.
-}
module Towers.Progress.Measure where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ¬-<-zero)
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Progress.Base using (Progress)

record ProgressMeasure {ℓ} (C : Computation {ℓ}) : Type ℓ where
  no-eta-equality
  field
    measure : ∀ {x y} → C [ x , y ] → ℕ
    measureId : ∀ {x} → measure (Category.id C {x}) ≡ 0
    prepend : ∀ {a b c} (d : C [ a , b ]) (f : C [ b , c ]) →
      measure f ≤ measure (d ⋆⟨ C ⟩ f)
    append : ∀ {a b c} (d : C [ a , b ]) (f : C [ b , c ]) →
      measure d ≤ measure (d ⋆⟨ C ⟩ f)

  -- Index zero asks for at least one unit, as in atomicProgress.
  atLeast : ℕ → Progress C ℓ
  atLeast n .Progress.isProgress f = Lift ℓ (suc n ≤ measure f)
  atLeast n .Progress.idIsNotProgress {x} p =
    ¬-<-zero (subst (suc n ≤_) (measureId {x}) (lower p))
  atLeast n .Progress.transˡ d f p =
    lift (≤-trans (lower p) (prepend d f))
  atLeast n .Progress.transʳ d f p =
    lift (≤-trans (lower p) (append d f))
