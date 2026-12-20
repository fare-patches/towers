{-
  A trace retains every individual transition. Two different prefixes
  can compose to the same transition in C. The index still tells us
  where each prefix ends.
-}
module Towers.Trace where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Categories.Category
open import Towers.Implementation using (Computation)
open import Towers.Progress.Base using (Progress)

open Progress using (isProgress)

record Trace {ℓ} (C : Computation {ℓ}) (x : Category.ob C)
             (progress : Progress C ℓ)
             : Type ℓ where
  no-eta-equality
  field
    state : ℕ → Category.ob C
    initial : x ≡ state zero
    step : (n : ℕ) → C [ state n , state (suc n) ]
    advances : (n : ℕ) → isProgress progress (step n)

  prefix : (n : ℕ) → C [ x , state n ]
  prefix zero = subst (λ y → C [ x , y ]) initial (Category.id C)
  prefix (suc n) = prefix n ⋆⟨ C ⟩ step n
