{-
  Tests classify transitions and may carry evidence. SimpleComputation
  equips a computation with a test closed under identities and composition.
-}
module Towers.Test where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-+-≤)
open import Cubical.Categories.Category
open import Towers.Implementation using (Computation)

module _ {ℓ} where
  -- A test can designate atomic steps. A transition may have several
  -- factorizations into steps or none. Each property chooses its tests.
  Test : Computation {ℓ} → Type (ℓ-suc ℓ)
  Test C = ∀ {x y} → C [ x , y ] → Type ℓ

  within : {C : Computation {ℓ}} → (∀ {x y} → C [ x , y ] → ℕ) → ℕ → Test C
  within cost n f = Lift ℓ (cost f ≤ n)

module _ {ℓ} {M : Computation {ℓ}} where
  -- MU and ML are the simplicity tests on M chosen by U and L.
  MiddleCompatible : Test M → Test M → Type ℓ
  MiddleCompatible isSimpleMU isSimpleML =
    ∀ {x y} (u : M [ x , y ]) → isSimpleMU u → isSimpleML u

module _ {ℓ} {C : Computation {ℓ}} where
  ComposableTests : Test C → Test C → Test C → Type ℓ
  ComposableTests P Q R = ∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
    P s → Q t → R (s ⋆⟨ C ⟩ t)

  withinCompose : (cost : ∀ {x y} → C [ x , y ] → ℕ) →
    (∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
      cost (s ⋆⟨ C ⟩ t) ≤ cost s + cost t) →
    (m n : ℕ) → ComposableTests (within {C = C} cost m)
      (within {C = C} cost n) (within {C = C} cost (m + n))
  withinCompose cost subadditive m n s t p q =
    lift (≤-trans (subadditive s t) (≤-+-≤ (lower p) (lower q)))

  ClosureUnderComposition : Test C → Type ℓ
  ClosureUnderComposition S = ComposableTests S S S

module _ {ℓ} where

  -- Simplicity witnesses need not be unique. For proposition-valued tests
  -- these are precisely the closure laws of a wide subcategory.
  record SimpleComputation : Type (ℓ-suc ℓ) where
    no-eta-equality
    field
      base : Computation {ℓ}
      simple : Test base
      idSimple : ∀ {x} → simple (Category.id base {x})
      composeSimple : ClosureUnderComposition {C = base} simple
