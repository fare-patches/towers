{-
  Observability extends any concrete prefix from an observable state
  by a simple suffix. Composition uses completeness of the lower layer
  to realize the suffix requested by the upper layer.
-}
module Towers.Observation.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Implementation

module _ {ℓ} {A C : System {ℓ}} (I : Implementation A C) where
  open View I

  ObservabilityFrom : Test C → O.ob → Type ℓ
  ObservabilityFrom isSimple x =
    {z : Category.ob C} (f : C [ concrete x , z ]) →
    Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ x , y ] ] Σ[ k ∈ C [ z , concrete y ] ]
      isSimple k × (effect g ≡ (f ⋆⟨ C ⟩ k))

  Observability : Test C → Type ℓ
  Observability isSimple = (x : O.ob) → ObservabilityFrom isSimple x

module _ {ℓ} {C : System {ℓ}} where
  ComposableTests : Test C → Test C → Test C → Type ℓ
  ComposableTests P Q R = ∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
    P s → Q t → R (s ⋆⟨ C ⟩ t)

  ClosureUnderComposition : Test C → Type ℓ
  ClosureUnderComposition S = ComposableTests S S S
