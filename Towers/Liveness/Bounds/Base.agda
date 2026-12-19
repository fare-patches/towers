{-
  Bounded liveness tests fresh work and carries the lag forward.
  A uniform family of bounds can use any threshold tests.
  Counting chosen steps supplies one such family of tests.
-}
module Towers.Liveness.Bounds.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Liveness.Base

module _ {ℓ} where

  module Count (C : System {ℓ}) (step : Test C) (x : Category.ob C) where
    -- A chosen factorization, never a canonical history of a transition.
    data Segment : ℕ → {y : Category.ob C} → C [ x , y ] → Type ℓ where
      start : Segment zero (Category.id C)
      next : ∀ {n y z} {f : C [ x , y ]} (s : Segment n f)
        (g : C [ y , z ]) → step g → Segment (suc n) (f ⋆⟨ C ⟩ g)

    private Arr = Σ[ y ∈ Category.ob C ] C [ x , y ]
    At : ∀ {n y} {f : C [ x , y ]} → Segment n f → AcceptableFuture C x
    At start {z} u = Path Arr (x , Category.id C) (z , u)
    At (next {f = f} s g _) {z} u = Path Arr (_ , f ⋆⟨ C ⟩ g) (z , u) ⊎ At s u

  module _ (C : System {ℓ}) where
    LongEnough : Test C → Test C → Type (ℓ-suc ℓ)
    LongEnough S Q = (x : Category.ob C) (T : AcceptableFuture C x) →
      T (Category.id C) → Productive C x S T →
      Σ[ z ∈ Category.ob C ] Σ[ f ∈ C [ x , z ] ] T f × Q f

    counted : (S : Test C) (n : ℕ) → Test C
    counted S n {x} f = Count.Segment C S x n f

  module _ {A C : System {ℓ}} (I : Implementation A C) where
    open View I

    BoundedLiveness : Test A → Test C → Type ℓ
    BoundedLiveness P Q = (x : O.ob) {c z : Category.ob C}
      (d : C [ concrete x , c ]) (f : C [ c , z ]) → Q f →
      Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ x , y ] ] Σ[ e ∈ C [ concrete y , z ] ]
        ((d ⋆⟨ C ⟩ f) ≡ (effect g ⋆⟨ C ⟩ e)) × P (Functor.F-hom φ g)

    -- A bound for each demanded abstract threshold. Threshold tests can
    -- come from lengths or from factorization counts.
    UniformLiveness : (ℕ → Test A) → (ℕ → Test C) → Type ℓ
    UniformLiveness P Q = (n : ℕ) → Σ[ m ∈ ℕ ] BoundedLiveness (P n) (Q m)

    -- The chosen observable prefix must occur at an actual segment boundary.
    -- With P = atomic abstract step this is bounded strong step preservation.
    BoundedStrongLiveness : Test A → Test C → ℕ → Type ℓ
    BoundedStrongLiveness P S n = (x : O.ob) {y : Category.ob C}
      {f : C [ concrete x , y ]}
      (s : Count.Segment C S (concrete x) n f) →
      Hit I P x (Count.At C S (concrete x) s)
