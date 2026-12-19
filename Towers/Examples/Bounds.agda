{-
  A positive length threshold gives a progress criterion when identities
  have length zero and composition never shortens either factor.
-}
module Towers.Examples.Bounds where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ¬-<-zero)
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Progress.Base using (Progress)
open import Towers.Liveness.Bounds using (UniformLiveness; uniformLiveId)

module _ {ℓ} {C : System {ℓ}} (len : ∀ {x y} → C [ x , y ] → ℕ)
         (empty : ∀ {x} → len (Category.id C {x}) ≡ 0)
         (prepend : ∀ {a b c} (d : C [ a , b ]) (f : C [ b , c ]) →
           len f ≤ len (d ⋆⟨ C ⟩ f))
         (append : ∀ {a b c} (d : C [ a , b ]) (f : C [ b , c ]) →
           len d ≤ len (d ⋆⟨ C ⟩ f)) where

  atLeast : ℕ → Progress C ℓ
  atLeast n .Progress.isProgress f = Lift _ (suc n ≤ len f)
  atLeast n .Progress.idIsNotProgress {x} p =
    ¬-<-zero (subst (suc n ≤_) (empty {x}) (lower p))
  atLeast n .Progress.transˡ d f p = lift (≤-trans (lower p) (prepend d f))
  atLeast n .Progress.transʳ d f p = lift (≤-trans (lower p) (append d f))

  sameThreshold : UniformLiveness (idImpl C) atLeast atLeast
  sameThreshold = uniformLiveId C atLeast
