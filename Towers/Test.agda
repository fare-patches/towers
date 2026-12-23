{-
  How simple is a simple transition?

  Depending on the application, we might consider a transition
  simple if it performs no I/O, allocates no memory, modifies
  no persistent state, or takes less than a tenth of a millisecond.
  Often we will want several such conditions to hold simultaneously.

  Some notions of simplicity are closed under composition.
  Two transitions that perform no I/O together perform no I/O.
  But two transitions that each take less than a tenth of a
  millisecond may together take nearly twice as long.

  We use tests to specify such notions of simplicity, notably
  to constrain how much extra computation an implementation
  may perform before it can satisfy a request.

  A test need neither be decidable nor have unique witnesses.
-}
module Towers.Test where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Unit using (Unit*)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-+-≤)
open import Cubical.Categories.Category
open import Towers.Journey using (Computation)

module _ {ℓ} where
  -- A test P assigns to each transition f a type P f
  -- whose inhabitants are evidence that f passes the test.
  Test : Computation {ℓ} → Type (ℓ-suc ℓ)
  Test C = ∀ {x y} → C [ x , y ] → Type ℓ

  -- Use this when we impose no restriction on the transition.
  anyTransition : (C : Computation {ℓ}) → Test C
  anyTransition _ _ = Unit* {ℓ}

  -- No advance. Even when the two states agree, a transition
  -- between them might still emit an event. Require the identity.
  -- The endpoint path is part of the witness. When objects do not form
  -- a set, distinct paths can identify f with the identity, so this test
  -- need not be a proposition.
  identitySlack : (C : Computation {ℓ}) → Test C
  identitySlack C {x} {y} f =
    Σ[ p ∈ y ≡ x ] PathP (λ i → C [ x , p i ]) f (Category.id C)

  -- A transition passes within cost n if its cost is at most n.
  within : {C : Computation {ℓ}} → (∀ {x y} → C [ x , y ] → ℕ) → ℕ → Test C
  within cost n f = Lift ℓ (cost f ≤ n)

module _ {ℓ} {M : Computation {ℓ}} where
  -- The upper layer may ask the lower layer to implement a simple
  -- transition of their shared computation M. Every transition the
  -- upper layer calls simple must pass the lower layer's test.
  -- The lower layer may accept more.
  MiddleCompatible : Test M → Test M → Type ℓ
  MiddleCompatible isSimpleMU isSimpleML =
    ∀ {x y} (u : M [ x , y ]) → isSimpleMU u → isSimpleML u

module _ {ℓ} {C : Computation {ℓ}} where
  -- If the first transition passes P and the second passes Q,
  -- what can we guarantee about their composite? The third test R
  -- lets us specify a different budget for the two taken together.
  ComposableTests : Test C → Test C → Test C → Type ℓ
  ComposableTests P Q R = ∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
    P s → Q t → R (s ⋆⟨ C ⟩ t)

  -- We can add the two budgets provided the cost of the composite
  -- is at most the sum of the individual costs.
  withinCompose : (cost : ∀ {x y} → C [ x , y ] → ℕ) →
    (∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
      cost (s ⋆⟨ C ⟩ t) ≤ cost s + cost t) →
    (m n : ℕ) → ComposableTests (within {C = C} cost m)
      (within {C = C} cost n) (within {C = C} cost (m + n))
  withinCompose cost subadditive m n s t p q =
    lift (≤-trans (subadditive s t) (≤-+-≤ (lower p) (lower q)))

  -- The same test applies to both parts and to the whole, as with no I/O.
  ClosureUnderComposition : Test C → Type ℓ
  ClosureUnderComposition S = ComposableTests S S S

module _ {ℓ} where

  -- Bundle a computation with a notion of simplicity for which doing
  -- nothing is simple and sequencing simple transitions stays simple.
  -- For proposition-valued tests these are the closure laws of a wide
  -- subcategory.
  record SimpleComputation : Type (ℓ-suc ℓ) where
    no-eta-equality
    field
      base : Computation {ℓ}
      simple : Test base
      idSimple : ∀ {x} → simple (Category.id base {x})
      composeSimple : ClosureUnderComposition {C = base} simple
