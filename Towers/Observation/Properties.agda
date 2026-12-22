{-
  Composition of observable implementations and bounds on recovery.
-}
module Towers.Observation.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Realizability.Base
open import Towers.Paths
open import Cubical.Categories.Functor.Modal using (SplitFull)
open import Towers.Observation.Base

open Category
open Functor

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open Implementation I

  realizable→weaklyRealizable : {P : Test A} →
    Realizability I P → WeakRealizability I
  realizable→weaklyRealizable real x h with real x h
  ... | y , g , k , _ , eq = y , g , k , eq

  extendAlong : {isSimple : Test C} → Observability I isSimple →
    (x : B .ob) {m z : C .ob} (p : concreteState x ≡ m) (h : C [ m , z ]) →
    Σ[ y ∈ B .ob ] Σ[ g ∈ B [ x , y ] ] Σ[ k ∈ C [ z , concreteState y ] ]
      isSimple k × PathP (λ i → C [ p i , concreteState y ]) (concreteTransition g) (h ⋆⟨ C ⟩ k)
  extendAlong {isSimple} ext x {z = z} = J (λ m p → (h : C [ m , z ]) →
    Σ[ y ∈ B .ob ] Σ[ g ∈ B [ x , y ] ] Σ[ k ∈ C [ z , concreteState y ] ]
      isSimple k × PathP (λ i → C [ p i , concreteState y ]) (concreteTransition g) (h ⋆⟨ C ⟩ k))
    (ext x)

module _ {ℓ} (X : Computation {ℓ}) (simple : Test X)
  (idSimple : ∀ {x} → simple (Category.id X {x})) where
  observableId : Observability (idImpl X) simple
  observableId x {z} f =
    z , f , Category.id X , idSimple , sym (Category.⋆IdR X f)

module _ {ℓ} {A M C : Computation {ℓ}}
    (U : Implementation A M) (L : Implementation M C) where
  private module VU = Implementation U
  private module VL = Implementation L

  -- The concrete suffix first restores lower observability, then
  -- realizes the middle suffix requested by the upper implementation.
  observableCompose :
    {isSimpleMU isSimpleML : Test M} →
    {lowerSuffix liftedSuffix compositeSuffix : Test C} →
    MiddleCompatible {M = M} isSimpleMU isSimpleML →
    ComposableTests {C = C} lowerSuffix liftedSuffix compositeSuffix →
    Observability U isSimpleMU → Observability L lowerSuffix →
    StrongRealizability L isSimpleML liftedSuffix →
    Observability (U I⋆ L) compositeSuffix
  observableCompose {isSimpleMU} compat combine hi lo lifting ((x , y) , p) f
    with lo y f
  ... | z , g , s , ss , e with extendAlong U {isSimpleMU} hi x p
    (VL.abstractTransition {y} {z} g)
  ... | u , h , t , qt , a with lifting z t (compat t qt)
  ... | v , k , sk , q , b =
    ((u , v) , sym q) , ((h , g ⋆⟨ VL.B ⟩ k) , match) ,
    (s ⋆⟨ C ⟩ VL.concreteTransition k) , combine s _ ss sk ,
    (VL.concreteLeg .F-seq g k ∙ cong (λ r → r ⋆⟨ C ⟩ VL.concreteTransition k) e ∙
     C .⋆Assoc f s (VL.concreteTransition k))
    where
    match : PathP (λ i → M [ p i , q (~ i) ]) (VU.concreteTransition h)
      (VL.abstractTransition {y} {v} (g ⋆⟨ VL.B ⟩ k))
    match = stitch M p (sym q) a
      ((λ i → VL.abstractTransition {y} {z} g ⋆⟨ M ⟩ b (~ i)) ▷
        sym (VL.abstractLeg .F-seq {y} {z} {v} g k))

-- Apply the shared trip laws with the same span in both directions.
-- A chosen lift supplies the whole answer, including its evidence.
module _ {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away)
         {S : Test Away} where
  open Journey I
  private module T = Shared I

  returnability→safePointReachability : Returnability I S → SafePointReachability I S
  returnability→safePointReachability travel =
    T.returnability→safePointReachability {alignedCorrespondence I} {S} (toShared I {S} travel)

  safePointReachability→returnability :
    SplitFull awayLeg → SafePointReachability I S → Returnability I S
  safePointReachability→returnability chooseLift reach =
    fromShared I {S} (T.safePointReachability→returnability {alignedCorrespondence I} {S}
      (λ x y f → let g , p = chooseLift x y f in homeTransition g , g , p , refl) reach)

module _ {ℓ} where

  module RecoveryLaws {A C : Computation {ℓ}} (I : Implementation A C) where
    open Implementation I
    open RecoveryConditions I using (Recovery; Reachable)

    module _ (isSimple : Test C) where
      open RecoveryConditions.AtTest I isSimple

      private
        reach : Observability I isSimple → SafePointReachability I isSimple
        reach = returnability→safePointReachability I {isSimple}

      restrict : Observability I isSimple → (valid : Category.ob A → Type ℓ) →
        RestrictedObservability valid
      restrict obs valid x _ = obs x

      forgetBound : (budget : Test C) →
        BudgetedObservability budget → Observability I isSimple
      forgetBound budget obs x f with obs x f
      ... | y , h , g , (sg , _) , e = y , h , g , sg , e

      extend : Observability I isSimple → Reachable → Category.ob A
      extend obs (_ , x , f) = meaning (reach obs x f)

      independent : ∀ {E} (deterministic : DeterministicObservability E)
        {z} (x y : B.ob) (f : C [ concreteState x , z ]) (g : C [ concreteState y , z ]) →
        E (extend (deterministic .fst) (z , x , f)) (extend (deterministic .fst) (z , y , g))
      independent (obs , unique) x y f g =
        unique x f (reach obs x f) (reach obs y g)

      agrees : ∀ {E} (deterministic : DeterministicObservability E)
        (idSimple : ∀ {z} → isSimple (Category.id C {z})) (x : B.ob) →
        E (extend (deterministic .fst) (concreteState x , x , Category.id C)) (abstractState x)
      agrees (obs , unique) idSimple x =
        unique x (Category.id C) (reach obs x (Category.id C))
          (x , Category.id C , idSimple)

  module _ (X : Computation {ℓ}) (simple : Test X)
    (idSimple : ∀ {x} → simple (Category.id X {x})) where
    open RecoveryConditions (idImpl X)

    boundedObservableId : (B : Test X) →
      (∀ {x} → B (Category.id X {x})) → BudgetedObservability simple B
    boundedObservableId B b =
      observableId X (λ f → simple f × B f) (idSimple , b)

    -- Simple transitions from the same state must end in equivalent states.
    deterministicallyObservableId : (E : Category.ob X → Category.ob X → Type ℓ) →
      (∀ {x y z} (f : X [ x , y ]) (g : X [ x , z ]) →
        simple f → simple g → E y z) →
      DeterministicObservability simple E
    deterministicallyObservableId E agree = observableId X simple idSimple , λ _ _ r s →
      agree (r .snd .fst) (s .snd .fst) (r .snd .snd) (s .snd .snd)

  -- Only the two suffixes contribute to the cost after interruption.
  module _ {A M C : Computation {ℓ}} (U : Implementation A M)
    (L : Implementation M C) (cost : ∀ {x y} → C [ x , y ] → ℕ) where
    private
      budget = within {C = C} cost

    boundedObservableCompose :
      (subadditive : ∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
        cost (s ⋆⟨ C ⟩ t) ≤ cost s + cost t) →
      (isSimpleM : Test M) (r l : ℕ) →
      Observability U isSimpleM →
      Observability L (budget r) →
      StrongRealizability L isSimpleM (budget l) →
      Observability (U I⋆ L) (budget (r + l))
    boundedObservableCompose subadditive isSimpleM r l =
      observableCompose U L {isSimpleM} {isSimpleM}
        {budget r} {budget l} {budget (r + l)} (λ _ p → p)
        (withinCompose {C = C} cost subadditive r l)
