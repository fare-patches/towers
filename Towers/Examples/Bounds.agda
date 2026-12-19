{-
  Natural-number thresholds for bounded liveness. The identity can reuse
  each threshold when prepending work never decreases the measure.
-}
module Towers.Examples.Bounds where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test
open import Towers.Liveness.Bounds using (UniformLiveness; uniformLiveId)

module _ {ℓ} {C : System {ℓ}} (len : ∀ {x y} → C [ x , y ] → ℕ) where
  atLeast : ℕ → Test C
  atLeast n f = Lift _ (n ≤ len f)

  sameThreshold :
    (∀ {a b c} (d : C [ a , b ]) (f : C [ b , c ]) →
      len f ≤ len (d ⋆⟨ C ⟩ f)) →
    UniformLiveness (idImpl C) atLeast atLeast
  sameThreshold mono = uniformLiveId C atLeast
    (λ n d f p → lift (≤-trans (lower p) (mono d f)))
