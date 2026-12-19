{-
  Tests classify transitions and may carry evidence. SimpleComputation
  equips a computation with a test closed under identities and composition.
-}
module Towers.Test where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Categories.Category
open import Towers.Implementation using (Computation)

module _ {ℓ} where
  -- Each property supplies its own tests on transitions.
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
