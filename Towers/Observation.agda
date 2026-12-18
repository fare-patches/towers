module Towers.Observation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Structural using (SplitFull)
open import Cubical.Data.Nat.Order using (_≤_)

module _ {ℓ} where

 module Observation {A C : Category ℓ ℓ} (I : Implementation A C) where
  open View I
  -- A reachable state need not be observable. Recoveries keep the
  -- transition, so multiple effects with the same target are allowed.
  Recovery : Test C → Category.ob C → Type ℓ
  Recovery isSimple z = Σ[ y ∈ O.ob ] Σ[ g ∈ C [ z , concrete y ] ] isSimple g

  Reachable = Σ[ z ∈ Category.ob C ] Σ[ x ∈ O.ob ] C [ concrete x , z ]

  module _ (isSimple : Test C) where
   EndpointRecovery = (x : O.ob) {z : Category.ob C} →
     C [ concrete x , z ] → Recovery isSimple z

   forget-effect : IsObservable isSimple → EndpointRecovery
   forget-effect obs x f with obs x f
   ... | y , _ , g , sg , _ = y , g , sg

   -- Endpoint recovery suffices when concrete transitions between
   -- representatives can be lifted to the apex.
   lift-recovery : SplitFull I → EndpointRecovery → IsObservable isSimple
   lift-recovery full obs x f with obs x f
   ... | y , g , sg with full x y (f ⋆⟨ C ⟩ g)
   ... | h , e = y , h , g , sg , e

   for-correct : (valid : Category.ob A → Type ℓ) → Type ℓ
   for-correct valid =
     (x : O.ob) → valid (Φ ⟅ x ⟆) → IsObservableFrom isSimple x

   restrict : IsObservable isSimple → (valid : Category.ob A → Type ℓ) →
     for-correct valid
   restrict obs valid x _ = obs x

   Bounded : Test C → Type ℓ
   Bounded budget = IsObservable (λ f → isSimple f × budget f)

   IsBoundedlyObservable : (∀ {x y} → C [ x , y ] → ℕ) → Type ℓ
   IsBoundedlyObservable cost = Σ[ n ∈ ℕ ] Bounded (λ f → Lift ℓ (cost f ≤ n))

   forget-bound : (budget : Test C) → Bounded budget → IsObservable isSimple
   forget-bound budget obs x f with obs x f
   ... | y , h , g , (sg , _) , e = y , h , g , sg , e

   meaning : ∀ {z} → Recovery isSimple z → Category.ob A
   meaning r = Φ ⟅ r .fst ⟆

   -- Instantiate E with equality or with equivalence modulo simple reductions.
   UniqueUpTo : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
   UniqueUpTo E = (x : O.ob) {z : Category.ob C} → C [ concrete x , z ] →
     (r s : Recovery isSimple z) → E (meaning r) (meaning s)

   IsStronglyObservable : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
   IsStronglyObservable E = IsObservable isSimple × UniqueUpTo E

   extend : IsObservable isSimple → Reachable → Category.ob A
   extend obs (_ , x , f) = meaning (forget-effect obs x f)

   independent : ∀ {E} (strong : IsStronglyObservable E)
     {z} (x y : O.ob) (f : C [ concrete x , z ]) (g : C [ concrete y , z ]) →
     E (extend (strong .fst) (z , x , f)) (extend (strong .fst) (z , y , g))
   independent (obs , unique) x y f g =
     unique x f (forget-effect obs x f) (forget-effect obs y g)

   agrees : ∀ {E} (strong : IsStronglyObservable E)
     (ids : ∀ {z} → isSimple (Category.id C {z})) (x : O.ob) →
     E (extend (strong .fst) (concrete x , x , Category.id C)) (Φ ⟅ x ⟆)
   agrees (obs , unique) ids x =
     unique x (Category.id C) (forget-effect obs x (Category.id C))
       (x , Category.id C , ids)
