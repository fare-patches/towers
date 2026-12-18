{-
  Observability extends any concrete prefix from an observable state
  by a simple suffix. Composition uses completeness of the lower layer
  to realize the suffix requested by the upper layer.
-}
module Towers.Observation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-+-≤)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Completeness
open import Towers.Paths
open import Towers.Structural using (SplitFull)

open Category
open Functor

module _ {ℓ} {A C : System {ℓ}} (I : Implementation A C) where
  open View I

  ObservabilityFrom : Test C → O.ob → Type ℓ
  ObservabilityFrom isSimple x =
    {z : Category.ob C} (f : C [ concrete x , z ]) →
    Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ x , y ] ] Σ[ k ∈ C [ z , concrete y ] ]
      isSimple k × (effect g ≡ (f ⋆⟨ C ⟩ k))

  Observability : Test C → Type ℓ
  Observability isSimple = (x : O.ob) → ObservabilityFrom isSimple x

  extendAlong : {isSimple : Test C} → Observability isSimple →
    (x : O .ob) {m z : C .ob} (p : j ⟅ x ⟆ ≡ m) (h : C [ m , z ]) →
    Σ[ y ∈ O .ob ] Σ[ g ∈ O [ x , y ] ] Σ[ k ∈ C [ z , j ⟅ y ⟆ ] ]
      isSimple k × PathP (λ i → C [ p i , j ⟅ y ⟆ ]) (j .F-hom g) (h ⋆⟨ C ⟩ k)
  extendAlong {isSimple} ext x {z = z} = J (λ m p → (h : C [ m , z ]) →
    Σ[ y ∈ O .ob ] Σ[ g ∈ O [ x , y ] ] Σ[ k ∈ C [ z , j ⟅ y ⟆ ] ]
      isSimple k × PathP (λ i → C [ p i , j ⟅ y ⟆ ]) (j .F-hom g) (h ⋆⟨ C ⟩ k))
    (ext x)

module _ {ℓ} (X : System {ℓ}) (simple : Test X)
  (ids : ∀ {x} → simple (Category.id X {x})) where
  observableId : Observability (idImpl X) simple
  observableId x {z} f = z , f , Category.id X , ids , sym (Category.⋆IdR X f)

module _ {ℓ} {C : System {ℓ}} where
  ComposableTests : Test C → Test C → Test C → Type ℓ
  ComposableTests P Q R = ∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
    P s → Q t → R (s ⋆⟨ C ⟩ t)

  ClosureUnderComposition : Test C → Type ℓ
  ClosureUnderComposition S = ComposableTests S S S

module _ {ℓ} {A M C : System {ℓ}}
    (U : Implementation A M) (L : Implementation M C) where
  private module VU = View U
  private module VL = View L

  -- The concrete suffix first restores lower observability, then
  -- realizes the middle suffix requested by the upper implementation.
  observableCompose :
    {isSimpleMU isSimpleML : Test M} →
    {lowerSuffix liftedSuffix compositeSuffix : Test C} →
    MiddleCompatible {M = M} isSimpleMU isSimpleML →
    ComposableTests {C = C} lowerSuffix liftedSuffix compositeSuffix →
    Observability U isSimpleMU → Observability L lowerSuffix →
    Completeness L isSimpleML liftedSuffix →
    Observability (U I⋆ L) compositeSuffix
  observableCompose {isSimpleMU} compat combine hi lo lifting ((x , y) , p) f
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

  within : {C : System {ℓ}} → (∀ {x y} → C [ x , y ] → ℕ) → ℕ → Test C
  within cost n f = Lift ℓ (cost f ≤ n)

  module Observation {A C : System {ℓ}} (I : Implementation A C) where
    open View I
    -- A reachable state need not be observable. Recoveries keep the
    -- transition, so multiple effects with the same target are allowed.
    Recovery : Test C → Category.ob C → Type ℓ
    Recovery isSimple z = Σ[ y ∈ O.ob ] Σ[ g ∈ C [ z , concrete y ] ] isSimple g

    Reachable : Type ℓ
    Reachable = Σ[ z ∈ Category.ob C ] Σ[ x ∈ O.ob ] C [ concrete x , z ]

    module _ (isSimple : Test C) where
      EndpointRecovery : Type ℓ
      EndpointRecovery = (x : O.ob) {z : Category.ob C} →
        C [ concrete x , z ] → Recovery isSimple z

      forgetEffect : Observability I isSimple → EndpointRecovery
      forgetEffect obs x f with obs x f
      ... | y , _ , g , sg , _ = y , g , sg

      -- Endpoint recovery suffices when concrete transitions between
      -- representatives can be lifted to the apex.
      liftRecovery : SplitFull I → EndpointRecovery → Observability I isSimple
      liftRecovery full obs x f with obs x f
      ... | y , g , sg with full x y (f ⋆⟨ C ⟩ g)
      ... | h , e = y , h , g , sg , e

      forCorrect : (valid : Category.ob A → Type ℓ) → Type ℓ
      forCorrect valid =
        (x : O.ob) → valid (Φ ⟅ x ⟆) → ObservabilityFrom I isSimple x

      restrict : Observability I isSimple → (valid : Category.ob A → Type ℓ) →
        forCorrect valid
      restrict obs valid x _ = obs x

      Bounded : Test C → Type ℓ
      Bounded budget = Observability I (λ f → isSimple f × budget f)

      BoundedObservability : (∀ {x y} → C [ x , y ] → ℕ) → Type ℓ
      BoundedObservability cost = Σ[ n ∈ ℕ ] Bounded (within {C} cost n)

      forgetBound : (budget : Test C) →
        Bounded budget → Observability I isSimple
      forgetBound budget obs x f with obs x f
      ... | y , h , g , (sg , _) , e = y , h , g , sg , e

      meaning : ∀ {z} → Recovery isSimple z → Category.ob A
      meaning r = Φ ⟅ r .fst ⟆

      -- E can be equality or equivalence modulo simple reductions.
      UniqueUpTo : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
      UniqueUpTo E = (x : O.ob) {z : Category.ob C} → C [ concrete x , z ] →
        (r s : Recovery isSimple z) → E (meaning r) (meaning s)

      StrongObservability : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
      StrongObservability E = Observability I isSimple × UniqueUpTo E

      extend : Observability I isSimple → Reachable → Category.ob A
      extend obs (_ , x , f) = meaning (forgetEffect obs x f)

      independent : ∀ {E} (strong : StrongObservability E)
        {z} (x y : O.ob) (f : C [ concrete x , z ]) (g : C [ concrete y , z ]) →
        E (extend (strong .fst) (z , x , f)) (extend (strong .fst) (z , y , g))
      independent (obs , unique) x y f g =
        unique x f (forgetEffect obs x f) (forgetEffect obs y g)

      agrees : ∀ {E} (strong : StrongObservability E)
        (ids : ∀ {z} → isSimple (Category.id C {z})) (x : O.ob) →
        E (extend (strong .fst) (concrete x , x , Category.id C)) (Φ ⟅ x ⟆)
      agrees (obs , unique) ids x =
        unique x (Category.id C) (forgetEffect obs x (Category.id C))
          (x , Category.id C , ids)

  module _ (X : System {ℓ}) (simple : Test X)
    (ids : ∀ {x} → simple (Category.id X {x})) where
    open Observation (idImpl X)

    boundedObservableId : (B : Test X) →
      (∀ {x} → B (Category.id X {x})) → Bounded simple B
    boundedObservableId B b =
      observableId X (λ f → simple f × B f) (ids , b)

    -- Simple transitions from the same state must end in equivalent states.
    stronglyObservableId : (E : Category.ob X → Category.ob X → Type ℓ) →
      (∀ {x y z} (f : X [ x , y ]) (g : X [ x , z ]) →
        simple f → simple g → E y z) →
      StrongObservability simple E
    stronglyObservableId E agree = observableId X simple ids , λ _ _ r s →
      agree (r .snd .fst) (s .snd .fst) (r .snd .snd) (s .snd .snd)

  -- Only the two suffixes contribute to the cost after interruption.
  module _ {A M C : System {ℓ}} (U : Implementation A M)
    (L : Implementation M C) (cost : ∀ {x y} → C [ x , y ] → ℕ) where
    private
      budget = within {C} cost

    boundedObservableCompose :
      (subadditive : ∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
        cost (s ⋆⟨ C ⟩ t) ≤ cost s + cost t) →
      (isSimpleM : Test M) (r l : ℕ) →
      Observability U isSimpleM →
      Observability L (budget r) →
      Completeness L isSimpleM (budget l) →
      Observability (U I⋆ L) (budget (r + l))
    boundedObservableCompose subadditive isSimpleM r l =
      observableCompose U L {isSimpleM} {isSimpleM}
        {budget r} {budget l} {budget (r + l)} (λ _ p → p)
        (λ s t p q → lift (≤-trans (subadditive s t)
          (≤-+-≤ (lower p) (lower q))))
