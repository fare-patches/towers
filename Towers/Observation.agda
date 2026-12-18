module Towers.Observation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Cubical.Data.Nat.Order using (_≤_)

module _ {ℓ} where
 open Impl {ℓ} {ℓ} {ℓ} {ℓ} {ℓ}

 module Observation {A C : Category ℓ ℓ} (I : Implementation A C) where
  open Implementation _ _ I
  -- A reachable state need not be observable. Recoveries keep the
  -- transition, so multiple effects with the same target are allowed.
  Recovery : Test C → Category.ob C → Type ℓ
  Recovery safe z = Σ[ y ∈ O.ob ] Σ[ g ∈ C [ z , y .fst ] ] safe g

  On : (O.ob → Type ℓ) → Test C → Type ℓ
  On valid safe = (x : O.ob) → valid x → ∀ {z} → C [ x .fst , z ] → Recovery safe z

  all : O.ob → Type ℓ
  all _ = Unit*
  Reachable = Σ[ z ∈ Category.ob C ] Σ[ x ∈ O.ob ] C [ x .fst , z ]

  module _ (safe : Test C) where
   Everywhere = On all safe
   from-record : IsObservable safe → Everywhere
   from-record obs x _ f with IsObservable.proof obs f (x .snd)
   ... | y , g , oy , sg = (y , oy) , g , sg

   to-record : Everywhere → IsObservable safe
   IsObservable.proof (to-record obs) f ox with obs (_ , ox) tt* f
   ... | (y , oy) , g , sg = y , g , oy , sg

   for-correct : (valid : Category.ob A → Type ℓ) → Type ℓ
   for-correct valid = On (λ x → valid (Φ ⟅ x ⟆)) safe

   restrict : IsObservable safe → (valid : Category.ob A → Type ℓ) →
     for-correct valid
   restrict obs valid x _ = from-record obs x tt*

   Bounded : Test C → Type ℓ
   Bounded budget = On all (λ f → safe f × budget f)

   IsBoundedlyObservable : (∀ {x y} → C [ x , y ] → ℕ) → Type ℓ
   IsBoundedlyObservable cost = Σ[ n ∈ ℕ ] Bounded (λ f → Lift ℓ (cost f ≤ n))

   forget-bound : (budget : Test C) → Bounded budget → IsObservable safe
   IsObservable.proof (forget-bound budget obs) f ox with obs (_ , ox) tt* f
   ... | (y , oy) , g , sg , _ = y , g , oy , sg

   meaning : ∀ {z} → Recovery safe z → Category.ob A
   meaning r = Φ ⟅ r .fst ⟆

   -- Instantiate E with equality or with equivalence modulo simple reductions.
   UniqueUpTo : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
   UniqueUpTo E = (x : O.ob) {z : Category.ob C} → C [ x .fst , z ] →
     (r s : Recovery safe z) → E (meaning r) (meaning s)

   IsStronglyObservable : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
   IsStronglyObservable E = IsObservable safe × UniqueUpTo E

   extend : IsObservable safe → Reachable → Category.ob A
   extend obs (_ , x , f) = meaning (from-record obs x tt* f)

   independent : ∀ {E} (strong : IsStronglyObservable E)
     {z} (x y : O.ob) (f : C [ x .fst , z ]) (g : C [ y .fst , z ]) →
     E (extend (strong .fst) (z , x , f)) (extend (strong .fst) (z , y , g))
   independent (obs , unique) x y f g =
     unique x f (from-record obs x tt* f) (from-record obs y tt* g)

   agrees : ∀ {E} (strong : IsStronglyObservable E)
     (ids : ∀ {z} → safe (Category.id C {z})) (x : O.ob) →
     E (extend (strong .fst) (x .fst , x , Category.id C)) (Φ ⟅ x ⟆)
   agrees (obs , unique) ids x =
     unique x (Category.id C) (from-record obs x tt* (Category.id C))
       (x , Category.id C , ids)
