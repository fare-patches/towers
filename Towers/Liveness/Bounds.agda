{-
  BoundedLiveness specifies how much new machine work suffices
  to establish a given amount of program progress.
  Outstanding work may help us meet the goal,
  but only fresh work counts towards the threshold.

  UniformLiveness supplies such a threshold for each goal.
  BoundedStrongLiveness instead counts progressing steps and
  requires an answer at one of the supplied boundaries. A bound
  indexed by n allows n + 1 steps.
-}
module Towers.Liveness.Bounds where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (tt*)
open import Towers.Test using (Test)
open import Cubical.Categories.Category
open import Towers.Bridge
open import Towers.Liveness.Progress using (Progress)
open import Towers.Liveness.Measure
open import Towers.Liveness.Base

open ProgressMeasure using (measure; atLeast)
open Progress using (isProgress)

module _ {ℓ} where

  module Count (C : Computation {ℓ}) (step : Progress C ℓ)
               (x : Category.ob C) where
    -- A chosen factorization, never a canonical history of a transition.
    data Segment : ℕ → {y : Category.ob C} → C [ x , y ] → Type ℓ where
      start : Segment zero (Category.id C)
      next : ∀ {n y z} {f : C [ x , y ]} (s : Segment n f)
        (g : C [ y , z ]) → isProgress step g → Segment (suc n) (f ⋆⟨ C ⟩ g)

    private Arr = Σ[ y ∈ Category.ob C ] C [ x , y ]
    At : ∀ {n y} {f : C [ x , y ]} → Segment n f → AcceptableFuture C x
    At start {z} u = Path Arr (x , Category.id C) (z , u)
    At (next {f = f} s g _) {z} u = Path Arr (_ , f ⋆⟨ C ⟩ g) (z , u) ⊎ At s u

  module _ (C : Computation {ℓ}) where
    LongEnough : Progress C ℓ → Progress C ℓ → Type (ℓ-suc ℓ)
    LongEnough S Q = (x : Category.ob C) (T : AcceptableFuture C x) →
      T (Category.id C) → Productive C x S T →
      Σ[ z ∈ Category.ob C ] Σ[ f ∈ C [ x , z ] ] T f × isProgress Q f


  private
    module _ (C : Computation {ℓ}) (step : Progress C ℓ)
             (x : Category.ob C) where
      open Count C step x
      Arr = Σ[ y ∈ Category.ob C ] C [ x , y ]
      along : (T : AcceptableFuture C x) {a b : Arr} →
        T (a .snd) → a ≡ b → T (b .snd)
      along T t p = subst (λ a → T (a .snd)) p t

      productivePrefix : (T : AcceptableFuture C x) → T (Category.id C) →
        Productive C x step T →
        (n : ℕ) → Σ[ y ∈ Category.ob C ] Σ[ f ∈ C [ x , y ] ]
          Σ[ s ∈ Segment n f ]
          T f × (∀ {z} {u : C [ x , z ]} → At s u → T u)
      productivePrefix T i more zero = _ , _ , start , i , λ p → along T i p
      productivePrefix T i more (suc n) with productivePrefix T i more n
      ... | y , f , s , tf , incl with more f tf
      ... | z , g , pg , tg = z , _ , next s g pg , tg ,
        λ { (inl p) → along T tg p ; (inr at) → incl at }

  -- A segment retains its exact boundaries, even if its composite transition has
  -- another factorization with a different number of steps.
  countDiverges : (C : Computation {ℓ}) (S : Progress C ℓ) (n : ℕ) →
    (x : Category.ob C) (T : AcceptableFuture C x) →
    T (Category.id C) → Productive C x S T →
    Σ[ y ∈ Category.ob C ] Σ[ f ∈ C [ x , y ] ]
      T f × Count.Segment C S x n f
  countDiverges C S n x T i more with productivePrefix C S x T i more n
  ... | y , f , s , tf , _ = y , f , tf , s

  module _ (C : Computation {ℓ}) (atomic : Test C)
           (exclude : ∀ {x} → ContainsAtLeast C atomic 1
             (Category.id C {x}) → ⊥) where
    -- Each step contains a designated occurrence. Keep one per step.
    segment→contains : ∀ {n x y} {f : C [ x , y ]} →
      Count.Segment C (atomicProgress C atomic exclude 0) x n f →
      ContainsAtLeast C atomic n f
    segment→contains Count.start = tt*
    segment→contains (Count.next {n} {f = f} s g step) =
      let a , b , p , h , q , _ , t , e = step
          prev = append C atomic n f p (segment→contains s)
          more = addStep C atomic {n} {f = f ⋆⟨ C ⟩ p} h prev t
          eq = cong (λ u → u ⋆⟨ C ⟩ q) (Category.⋆Assoc C f p h) ∙
               Category.⋆Assoc C f (p ⋆⟨ C ⟩ h) q ∙ cong (λ u → f ⋆⟨ C ⟩ u) e
      in subst (ContainsAtLeast C atomic (suc n)) eq
           (append C atomic (suc n) ((f ⋆⟨ C ⟩ p) ⋆⟨ C ⟩ h) q more)

    atomicDiverges : (n : ℕ) → LongEnough C
      (atomicProgress C atomic exclude 0) (atomicProgress C atomic exclude n)
    atomicDiverges n x T root more
      with countDiverges C (atomicProgress C atomic exclude 0)
        (suc n) x T root more
    ... | y , f , tf , s = y , f , tf , segment→contains s

  module BoundsFrom {A C : Computation {ℓ}} (I : Bridge A C)
           {D : Type ℓ} (depart : D → Bridge.B.ob I) where
    open Bridge I
    open From I depart

    -- The program can make progress while the machine keeps running.
    -- Only fresh work f counts toward the threshold. Some prefix of
    -- d ⋆ f must account for abstract progress, leaving the suffix e.
    BoundedLiveness : Progress A ℓ → Progress C ℓ → Type ℓ
    BoundedLiveness P Q = (r : D) {c z : Category.ob C}
      (d : C [ concreteState (depart r) , c ]) (f : C [ c , z ]) → isProgress Q f →
      Σ[ y ∈ B.ob ] Σ[ g ∈ B.Hom[ depart r , y ] ]
      Σ[ e ∈ C [ concreteState y , z ] ]
        ((d ⋆⟨ C ⟩ f) ≡ (concreteTransition g ⋆⟨ C ⟩ e)) ×
          isProgress P (abstractTransition g)

    -- For each abstract goal P n, find a concrete threshold Q m
    -- that suffices to reach it. The proof needs no ordering of
    -- the goals or thresholds by their indices.
    UniformLiveness : (ℕ → Progress A ℓ) → (ℕ → Progress C ℓ) → Type ℓ
    UniformLiveness P Q = (n : ℕ) → Σ[ m ∈ ℕ ] BoundedLiveness (P n) (Q m)

    -- The chosen prefix must occur at an actual segment boundary.
    BoundedStrongLiveness : Progress A ℓ → Progress C ℓ → ℕ → Type ℓ
    BoundedStrongLiveness P S n = (r : D) {y : Category.ob C}
      {f : C [ concreteState (depart r) , y ]}
      (s : Count.Segment C S (concreteState (depart r)) (suc n) f) →
      Hit I P (depart r) (Count.At C S (concreteState (depart r)) s)

    -- Measure the composite transition of a segment of progressing steps.
    MeasuredStrongLiveness :
      Progress A ℓ → ProgressMeasure C → ℕ → Progress C ℓ → Type ℓ
    MeasuredStrongLiveness P μ t S =
      (r : D) {n : ℕ} {y : Category.ob C}
      {f : C [ concreteState (depart r) , y ]}
      (s : Count.Segment C S (concreteState (depart r)) n f) → suc t ≤ measure μ f →
      Hit I P (depart r) (Count.At C S (concreteState (depart r)) s)

    measured→counted :
      (P : Progress A ℓ) (μ : ProgressMeasure C) (t : ℕ)
      (S : Progress C ℓ) (n : ℕ) →
      (∀ {x y} {f : C [ x , y ]} → Count.Segment C S x (suc n) f →
        suc t ≤ measure μ f) →
      MeasuredStrongLiveness P μ t S → BoundedStrongLiveness P S n
    measured→counted P μ t S n long hit x s = hit x s (long s)

    boundedStrongLive→strongLive :
      (P : Progress A ℓ) (S : Progress C ℓ) (n : ℕ) →
      BoundedStrongLiveness P S n → StrongLiveness P S
    boundedStrongLive→strongLive P S n b x T i more
      with productivePrefix C S (concreteState (depart x)) T i more (suc n)
    ... | y , f , s , tf , incl with b x s
    ... | z , g , at , pg = z , g , incl at , pg

    -- Enough new input eventually accumulates from any current state.
    boundedLive→live : (P : Progress A ℓ) (Q S : Progress C ℓ) →
      BoundedLiveness P Q →
      LongEnough C S Q → Liveness P S
    boundedLive→live P Q S live enough ((x , c) , d) T root more
      with enough c T root more
    ... | z , f , tf , q with live x d f q
    ... | y , g , e , eq , pg = ((y , z) , e) , ((g , f) , eq) , tf , pg

    stepBound→live : (P : Progress A ℓ) (Q : Progress C ℓ) →
      BoundedLiveness P Q → Liveness P Q
    stepBound→live P Q live =
      boundedLive→live P Q Q live enough
      where
      enough : LongEnough C Q Q
      enough c T root more with more (Category.id C) root
      ... | z , f , q , t = z , f , subst T (Category.⋆IdL C f) t , q
