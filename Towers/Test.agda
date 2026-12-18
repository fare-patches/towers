{-
  Tests classify transitions and may carry evidence. A simple system
  equips one system with a test closed under identities and composition.
-}
module Towers.Test where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Categories.Category
open import Towers.Implementation using (System)

module _ {ℓ} where
  -- Each property supplies its own tests on transitions.
  Test : System {ℓ} → Type (ℓ-suc ℓ)
  Test C = ∀ {x y} → C [ x , y ] → Type ℓ

  within : {C : System {ℓ}} → (∀ {x y} → C [ x , y ] → ℕ) → ℕ → Test C
  within cost n f = Lift ℓ (cost f ≤ n)

module _ {ℓ} {M : System {ℓ}} where
  -- MU and ML are the simplicity tests on M chosen by U and L.
  MiddleCompatible : Test M → Test M → Type ℓ
  MiddleCompatible isSimpleMU isSimpleML =
    ∀ {x y} (u : M [ x , y ]) → isSimpleMU u → isSimpleML u

module _ {ℓ} {C : System {ℓ}} where
  ComposableTests : Test C → Test C → Test C → Type ℓ
  ComposableTests P Q R = ∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
    P s → Q t → R (s ⋆⟨ C ⟩ t)

  ClosureUnderComposition : Test C → Type ℓ
  ClosureUnderComposition S = ComposableTests S S S

module _ {ℓ} where

  -- Simplicity witnesses need not be unique. For proposition-valued tests
  -- these are precisely the closure laws of a wide subcategory.
  record SimpleSystem : Type (ℓ-suc ℓ) where
    no-eta-equality
    field
      base : System {ℓ}
      simple : Test base
      idSimple : ∀ {x} → simple (Category.id base {x})
      composeSimple : ClosureUnderComposition {C = base} simple
