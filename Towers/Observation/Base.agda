{-
  Observability extends any concrete prefix from an observable state
  by a simple suffix. For composition the lower layer needs strong
  realizability to match the upper layer's recovery suffix exactly.
-}
module Towers.Observation.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
open import Towers.Test

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open View I

  -- Only the recovery suffix k must pass the test. The transition g
  -- must account for the entire transition, including the original prefix f.
  ObservabilityFrom : Test C → O.ob → Type ℓ
  ObservabilityFrom isSimple x =
    {z : Category.ob C} (f : C [ concrete x , z ]) →
    Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ x , y ] ] Σ[ k ∈ C [ z , concrete y ] ]
      isSimple k × (effect g ≡ (f ⋆⟨ C ⟩ k))

  Observability : Test C → Type ℓ
  Observability isSimple = (x : O.ob) → ObservabilityFrom isSimple x

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  -- The abstract request may be followed by a suffix that passes the test.
  Realizability : Test A → Type ℓ
  Realizability = Observability (converseSpan I)

  ObservabilityAndRealizability : Test A → Test C → Type ℓ
  ObservabilityAndRealizability P S = Observability I S × Realizability P

module _ {ℓ} where

  module RecoveryConditions {A C : Computation {ℓ}}
                            (I : Implementation A C) where
    open View I
    -- A reachable state need not be observable. Recoveries keep the
    -- transition, so multiple effects with the same target are allowed.
    Recovery : Test C → Category.ob C → Type ℓ
    Recovery isSimple z = Σ[ y ∈ O.ob ] Σ[ g ∈ C [ z , concrete y ] ] isSimple g

    Reachable : Type ℓ
    Reachable = Σ[ z ∈ Category.ob C ] Σ[ x ∈ O.ob ] C [ concrete x , z ]

    module AtTest (isSimple : Test C) where
      EndpointRecovery : Type ℓ
      EndpointRecovery = (x : O.ob) {z : Category.ob C} →
        C [ concrete x , z ] → Recovery isSimple z

      RestrictedObservability : (valid : Category.ob A → Type ℓ) → Type ℓ
      RestrictedObservability valid =
        (x : O.ob) → valid (φ ⟅ x ⟆) → ObservabilityFrom I isSimple x

      BudgetedObservability : Test C → Type ℓ
      BudgetedObservability budget =
        Observability I (λ f → isSimple f × budget f)

      -- One bound must cover the recovery cost for every prefix.
      BoundedObservability : (∀ {x y} → C [ x , y ] → ℕ) → Type ℓ
      BoundedObservability cost = Σ[ n ∈ ℕ ]
        BudgetedObservability (within {C = C} cost n)

      meaning : ∀ {z} → Recovery isSimple z → Category.ob A
      meaning r = φ ⟅ r .fst ⟆

      -- E can be equality or equivalence modulo simple reductions.
      UniqueUpTo : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
      UniqueUpTo E = (x : O.ob) {z : Category.ob C} → C [ concrete x , z ] →
        (r s : Recovery isSimple z) → E (meaning r) (meaning s)

      -- Recovery may take different paths. From the same reachable
      -- machine state, all simple recoveries must report the same
      -- abstract meaning up to E. The result is deterministic up to E.
      -- Called “Strong Observability” in Rideau2018Thesis, §3.2.5, pp. 64–65.
      DeterministicObservability : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
      DeterministicObservability E = Observability I isSimple × UniqueUpTo E

    open AtTest public
