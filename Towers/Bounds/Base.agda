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

    private
      along : (T : Tree.Nodes C x) {a b : Arr} → T (a .snd) → a ≡ b → T (b .snd)
      along T t p = subst (λ a → T (a .snd)) p t

    sample : (T : Tree.Nodes C x) → T (Category.id C) →
      Tree.Productive C x step T →
      (n : ℕ) → Σ[ y ∈ Category.ob C ] Σ[ f ∈ C [ x , y ] ] Σ[ s ∈ Segment n f ]
        T f × (∀ {z} {u : C [ x , z ]} → At s u → T u)
    sample T i more zero = _ , _ , start , i , λ p → along T i p
    sample T i more (suc n) with sample T i more n
    ... | y , f , s , tf , incl with more f tf
    ... | z , g , pg , tg = z , _ , next s g pg , tg ,
      λ { (inl p) → along T tg p ; (inr at) → incl at }

  module Bounds {A C : System {ℓ}} (I : Implementation A C) where
    open View I
    open Runs I

    BoundedLiveness : Test A → Test C → Type ℓ
    BoundedLiveness P Q = ∀ (x : O.ob) {z} (f : C [ concrete x , z ]) → Q f →
      Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ x , y ] ] Σ[ r ∈ C [ concrete y , z ] ]
        ((effect g ⋆⟨ C ⟩ r) ≡ f) × P (Functor.F-hom Φ {x} {y} g)
    -- A bound for each demanded abstract threshold. Threshold tests can
    -- come from lengths or from factorization counts.
    Uniform : (ℕ → Test A) → (ℕ → Test C) → Type ℓ
    Uniform P Q = (n : ℕ) → Σ[ m ∈ ℕ ] BoundedLiveness (P n) (Q m)

    LongEnough : Test C → Test C → Type (ℓ-suc ℓ)
    LongEnough S Q = (x : O.ob) (T : Tree.Nodes C (concrete x)) →
      T (Category.id C) → Tree.Productive C _ S T →
      Σ[ z ∈ Category.ob C ] Σ[ f ∈ C [ concrete x , z ] ] T f × Q f

    bounded→live : (P : Test A) (S Q : Test C) →
      BoundedLiveness P Q → LongEnough S Q → Liveness P S
    bounded→live P S Q bounded diverges x T i more closed
      with diverges x T i more
    ... | z , f , tf , qf with bounded x f qf
    ... | y , g , r , eq , pg =
      y , g , closed (effect g) r (subst T (sym eq) tf) , pg

    counted : (S : Test C) (n : ℕ) → Test C
    counted S n {x} f = Count.Segment C S x n f

    countDiverges : (S : Test C) (n : ℕ) → LongEnough S (counted S n)
    countDiverges S n x T i more with Count.sample C S (concrete x) T i more n
    ... | y , f , s , tf , _ = y , f , tf , s

    -- The chosen observable prefix must occur at an actual segment boundary.
    -- With P = atomic abstract step this is bounded strong step preservation.
    BoundedStrong : Test A → Test C → ℕ → Type ℓ
    BoundedStrong P S n = (x : O.ob) {y : Category.ob C}
      {f : C [ concrete x , y ]}
      (s : Count.Segment C S (concrete x) n f) →
      Hit P x (Count.At C S (concrete x) s)

    bounded→strong : (P : Test A) (S : Test C) (n : ℕ) →
      BoundedStrong P S n → StrongLiveness P S
    bounded→strong P S n b x T i more
      with Count.sample C S (concrete x) T i more n
    ... | y , f , s , tf , incl with b x s
    ... | z , g , at , pg = z , g , incl at , pg
