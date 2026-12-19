{-
  Bounded liveness finds an observable prefix of a given concrete
  transition. A uniform family of bounds can use any threshold tests.
  Counting chosen steps supplies one such family of tests.
-}
module Towers.Bounds.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Runs.Base

module _ {ℓ} where

  module Count (C : System {ℓ}) (step : Test C) (x : Category.ob C) where
    -- A chosen factorization, never a canonical history of a transition.
    data Segment : ℕ → {y : Category.ob C} → C [ x , y ] → Type ℓ where
      start : Segment zero (Category.id C)
      next : ∀ {n y z} {f : C [ x , y ]} (s : Segment n f)
        (g : C [ y , z ]) → step g → Segment (suc n) (f ⋆⟨ C ⟩ g)

    private Arr = Σ[ y ∈ Category.ob C ] C [ x , y ]
    At : ∀ {n y} {f : C [ x , y ]} → Segment n f → Tree.Nodes C x
    At start {z} u = Path Arr (x , Category.id C) (z , u)
    At (next {f = f} s g _) {z} u = Path Arr (_ , f ⋆⟨ C ⟩ g) (z , u) ⊎ At s u

  module Bounds {A C : System {ℓ}} (I : Implementation A C) where
    open View I
    open Runs I

    BoundedLiveness : Test A → Test C → Type ℓ
    BoundedLiveness P Q = ∀ (x : O.ob) {z} (f : C [ concrete x , z ]) → Q f →
      Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ x , y ] ] Σ[ r ∈ C [ concrete y , z ] ]
        ((effect g ⋆⟨ C ⟩ r) ≡ f) × P (Functor.F-hom φ {x} {y} g)
    -- A bound for each demanded abstract threshold. Threshold tests can
    -- come from lengths or from factorization counts.
    UniformLiveness : (ℕ → Test A) → (ℕ → Test C) → Type ℓ
    UniformLiveness P Q = (n : ℕ) → Σ[ m ∈ ℕ ] BoundedLiveness (P n) (Q m)

    LongEnough : Test C → Test C → Type (ℓ-suc ℓ)
    LongEnough S Q = (x : O.ob) (T : Tree.Nodes C (concrete x)) →
      T (Category.id C) → Tree.Productive C _ S T →
      Σ[ z ∈ Category.ob C ] Σ[ f ∈ C [ concrete x , z ] ] T f × Q f

    counted : (S : Test C) (n : ℕ) → Test C
    counted S n {x} f = Count.Segment C S x n f

    -- The chosen observable prefix must occur at an actual segment boundary.
    -- With P = atomic abstract step this is bounded strong step preservation.
    BoundedStrongLiveness : Test A → Test C → ℕ → Type ℓ
    BoundedStrongLiveness P S n = (x : O.ob) {y : Category.ob C}
      {f : C [ concrete x , y ]}
      (s : Count.Segment C S (concrete x) n f) →
      Hit P x (Count.At C S (concrete x) s)
