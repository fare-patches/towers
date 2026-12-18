{-
  Observability extends any concrete prefix from an observable state
  by a simple suffix. Composition uses completeness of the lower layer
  to realize the suffix requested by the upper layer.
-}
module Towers.Observation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Completeness
open import Towers.Paths
open import Towers.Structural using (SplitFull)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-+-≤)

open Category
open Functor

module _ {ℓ} {A C : Category ℓ ℓ} (I : Implementation A C) where
 open View I

 IsObservableFrom : Test C → O.ob → Type ℓ
 IsObservableFrom isSimple x = {z : Category.ob C} (f : C [ concrete x , z ]) →
   Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ x , y ] ] Σ[ k ∈ C [ z , concrete y ] ]
     isSimple k × (effect g ≡ (f ⋆⟨ C ⟩ k))

 IsObservable : Test C → Type ℓ
 IsObservable isSimple = (x : O.ob) → IsObservableFrom isSimple x

 extendAlong : {isSimple : Test C} → IsObservable isSimple →
   (x : O .ob) {m z : C .ob} (p : j ⟅ x ⟆ ≡ m) (h : C [ m , z ]) →
   Σ[ y ∈ O .ob ] Σ[ g ∈ O [ x , y ] ] Σ[ k ∈ C [ z , j ⟅ y ⟆ ] ]
     isSimple k × PathP (λ i → C [ p i , j ⟅ y ⟆ ]) (j .F-hom g) (h ⋆⟨ C ⟩ k)
 extendAlong {isSimple} ext x {z = z} = J (λ m p → (h : C [ m , z ]) →
   Σ[ y ∈ O .ob ] Σ[ g ∈ O [ x , y ] ] Σ[ k ∈ C [ z , j ⟅ y ⟆ ] ]
     isSimple k × PathP (λ i → C [ p i , j ⟅ y ⟆ ]) (j .F-hom g) (h ⋆⟨ C ⟩ k))
   (ext x)

module _ {ℓ} (X : System {ℓ}) (simple : Test X)
  (ids : ∀ {x} → simple (Category.id X {x})) where
 observable-id : IsObservable (IdImpl X) simple
 observable-id x {z} f = z , f , Category.id X , ids , sym (Category.⋆IdR X f)

module _ {ℓ} {C : Category ℓ ℓ} where
 ComposableTests : Test C → Test C → Test C → Type ℓ
 ComposableTests P Q R = ∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
   P s → Q t → R (s ⋆⟨ C ⟩ t)

 IsClosedUnderComposition : Test C → Type ℓ
 IsClosedUnderComposition S = ComposableTests S S S

module _ {ℓ} {A M C : Category ℓ ℓ}
    (U : Implementation A M) (L : Implementation M C) where
 private module VU = View U
 private module VL = View L

 -- The concrete suffix first restores lower observability, then
 -- realizes the middle suffix requested by the upper implementation.
 observable-compose :
   {isSimpleMU isSimpleML : Test M} →
   {lowerSuffix liftedSuffix compositeSuffix : Test C} →
   MiddleCompatible {M = M} isSimpleMU isSimpleML →
   ComposableTests {C = C} lowerSuffix liftedSuffix compositeSuffix →
   IsObservable U isSimpleMU → IsObservable L lowerSuffix →
   IsComplete L isSimpleML liftedSuffix →
   IsObservable (U I⋆ L) compositeSuffix
 observable-compose {isSimpleMU} compat combine hi lo lifting ((x , y) , p) f
   with lo y f
 ... | z , g , s , ss , e with extendAlong U {isSimpleMU} hi x p
   (VL.Φ .F-hom {y} {z} g)
 ... | u , h , t , qt , a with lifting z t (compat t qt)
 ... | v , k , sk , q , b =
   ((u , v) , sym q) , ((h , g ⋆⟨ VL.O ⟩ k) , match) ,
   (s ⋆⟨ C ⟩ VL.effect k) , combine s _ ss sk ,
   (VL.j .F-seq g k ∙ cong (λ r → r ⋆⟨ C ⟩ VL.effect k) e ∙
    C .⋆Assoc f s (VL.effect k))
   where
   match : PathP (λ i → M [ p i , q (~ i) ]) (VU.effect h)
     (VL.Φ .F-hom {y} {v} (g ⋆⟨ VL.O ⟩ k))
   match = stitch M p (sym q) a
     ((λ i → VL.Φ .F-hom {y} {z} g ⋆⟨ M ⟩ b (~ i)) ▷
       sym (VL.Φ .F-seq {y} {z} {v} g k))

module _ {ℓ} where

 within : {C : Category ℓ ℓ} → (∀ {x y} → C [ x , y ] → ℕ) → ℕ → Test C
 within cost n f = Lift ℓ (cost f ≤ n)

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

   forget-effect : IsObservable I isSimple → EndpointRecovery
   forget-effect obs x f with obs x f
   ... | y , _ , g , sg , _ = y , g , sg

   -- Endpoint recovery suffices when concrete transitions between
   -- representatives can be lifted to the apex.
   lift-recovery : SplitFull I → EndpointRecovery → IsObservable I isSimple
   lift-recovery full obs x f with obs x f
   ... | y , g , sg with full x y (f ⋆⟨ C ⟩ g)
   ... | h , e = y , h , g , sg , e

   for-correct : (valid : Category.ob A → Type ℓ) → Type ℓ
   for-correct valid =
     (x : O.ob) → valid (Φ ⟅ x ⟆) → IsObservableFrom I isSimple x

   restrict : IsObservable I isSimple → (valid : Category.ob A → Type ℓ) →
     for-correct valid
   restrict obs valid x _ = obs x

   Bounded : Test C → Type ℓ
   Bounded budget = IsObservable I (λ f → isSimple f × budget f)

   IsBoundedlyObservable : (∀ {x y} → C [ x , y ] → ℕ) → Type ℓ
   IsBoundedlyObservable cost = Σ[ n ∈ ℕ ] Bounded (within {C} cost n)

   forget-bound : (budget : Test C) → Bounded budget → IsObservable I isSimple
   forget-bound budget obs x f with obs x f
   ... | y , h , g , (sg , _) , e = y , h , g , sg , e

   meaning : ∀ {z} → Recovery isSimple z → Category.ob A
   meaning r = Φ ⟅ r .fst ⟆

   -- Instantiate E with equality or with equivalence modulo simple reductions.
   UniqueUpTo : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
   UniqueUpTo E = (x : O.ob) {z : Category.ob C} → C [ concrete x , z ] →
     (r s : Recovery isSimple z) → E (meaning r) (meaning s)

   IsStronglyObservable : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
   IsStronglyObservable E = IsObservable I isSimple × UniqueUpTo E

   extend : IsObservable I isSimple → Reachable → Category.ob A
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

 module _ (X : System {ℓ}) (simple : Test X)
   (ids : ∀ {x} → simple (Category.id X {x})) where
  open Observation (IdImpl X)

  bounded-observable-id : (B : Test X) →
    (∀ {x} → B (Category.id X {x})) → Bounded simple B
  bounded-observable-id B b =
    observable-id X (λ f → simple f × B f) (ids , b)

  -- Simple transitions from the same state must end in equivalent states.
  strongly-observable-id : (E : Category.ob X → Category.ob X → Type ℓ) →
    (∀ {x y z} (f : X [ x , y ]) (g : X [ x , z ]) →
      simple f → simple g → E y z) →
    IsStronglyObservable simple E
  strongly-observable-id E agree = observable-id X simple ids , λ _ _ r s →
    agree (r .snd .fst) (s .snd .fst) (r .snd .snd) (s .snd .snd)

 -- Only the two suffixes contribute to the cost after interruption.
 module _ {A M C : Category ℓ ℓ} (U : Implementation A M)
   (L : Implementation M C) (cost : ∀ {x y} → C [ x , y ] → ℕ) where
  private
   budget = within {C} cost

  bounded-observable-compose :
    (subadditive : ∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
      cost (s ⋆⟨ C ⟩ t) ≤ cost s + cost t) →
    (isSimpleM : Test M) (r l : ℕ) →
    IsObservable U isSimpleM →
    IsObservable L (budget r) →
    IsComplete L isSimpleM (budget l) →
    IsObservable (U I⋆ L) (budget (r + l))
  bounded-observable-compose subadditive isSimpleM r l =
    observable-compose U L {isSimpleM} {isSimpleM}
      {budget r} {budget l} {budget (r + l)} (λ _ p → p)
      (λ s t p q → lift (≤-trans (subadditive s t)
        (≤-+-≤ (lower p) (lower q))))
