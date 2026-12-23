{-
  Bounded liveness tells us how long "eventually" is.

  For instance, an implementation might guarantee that
  executing a thousand concrete instructions suffices
  to execute at least one abstract instruction.

  Uniform liveness supplies a concrete bound for each
  requested amount of abstract progress.

  Such bounds imply liveness provided the concrete
  computation eventually reaches them. A bound expressed
  in packets emitted is of little use if the concrete
  computation can run forever without emitting a packet.
-}
module Towers.Liveness.Bounds where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Empty using (⊥)
open import Towers.Test using (Test)
open import Cubical.Categories.Category
open import Towers.Bridge
open import Towers.Liveness.Progress using (Progress)
open import Towers.Liveness.Measure public using (module Count; segment→contains)
open import Towers.Liveness.Measure using (ProgressMeasure; eventProgress; ContainsAtLeast)
open import Towers.Liveness.Base

open ProgressMeasure using (measure)
open Progress using (isProgress)

module _ {ℓ} where

  module _ (C : Computation {ℓ}) where
    -- If we keep making progress by S, we eventually meet Q.
    -- For example, each step may emit a packet and Q may require ten.
    LongEnough : Progress C ℓ → Progress C ℓ → Type (ℓ-suc ℓ)
    LongEnough S Q = (x : Category.ob C) (T : AcceptableFuture C x) →
      T (Category.id C) → Productive C x (isProgress S) T →
      Σ[ z ∈ Category.ob C ] Σ[ f ∈ C [ x , z ] ] T f × isProgress Q f

  private
    module _ (C : Computation {ℓ}) (step : Test C)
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
    T (Category.id C) → Productive C x (isProgress S) T →
    Σ[ y ∈ Category.ob C ] Σ[ f ∈ C [ x , y ] ]
      T f × Count.Segment C (isProgress S) x n f
  countDiverges C S n x T i more with productivePrefix C (isProgress S) x T i more n
  ... | y , f , s , tf , _ = y , f , tf , s

  module _ (C : Computation {ℓ}) (event : Test C)
           (exclude : ∀ {x} → ContainsAtLeast C event 1
             (Category.id C {x}) → ⊥) where
    -- If each step contains a counted event, every finite event
    -- threshold is eventually met, even if a step contains many events.
    eventDiverges : (n : ℕ) → LongEnough C
      (eventProgress C event exclude 0) (eventProgress C event exclude n)
    eventDiverges n x T root more
      with countDiverges C (eventProgress C event exclude 0)
        (suc n) x T root more
    ... | y , f , tf , s = y , f , tf , segment→contains C event s

  module BoundsFrom {A C : Computation {ℓ}} (I : Bridge A C)
           {D : Type ℓ} (depart : D → Bridge.B.ob I) where
    open Bridge I
    open From I depart

    -- Work already done in d may contribute to the abstract goal.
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

    -- Within n + 1 designated concrete steps, the abstract goal must be met
    -- at one of the supplied boundaries.
    BoundedStrongStepPreservation : Test A → Test C → ℕ → Type ℓ
    BoundedStrongStepPreservation P S n = (r : D) {y : Category.ob C}
      {f : C [ concreteState (depart r) , y ]}
      (s : Count.Segment C S (concreteState (depart r)) (suc n) f) →
      Accomplishment I P (depart r) (Count.At C S (concreteState (depart r)) s)

    BoundedStrongLiveness : Progress A ℓ → Test C → ℕ → Type ℓ
    BoundedStrongLiveness P = BoundedStrongStepPreservation (isProgress P)

    -- Measure the composite transition of a segment of designated steps.
    MeasuredStrongLiveness :
      Progress A ℓ → ProgressMeasure C → ℕ → Test C → Type ℓ
    MeasuredStrongLiveness P μ t S =
      (r : D) {n : ℕ} {y : Category.ob C}
      {f : C [ concreteState (depart r) , y ]}
      (s : Count.Segment C S (concreteState (depart r)) n f) → suc t ≤ measure μ f →
      Accomplishment I (isProgress P) (depart r) (Count.At C S (concreteState (depart r)) s)

    measured→counted :
      (P : Progress A ℓ) (μ : ProgressMeasure C) (t : ℕ)
      (S : Test C) (n : ℕ) →
      (∀ {x y} {f : C [ x , y ]} → Count.Segment C S x (suc n) f →
        suc t ≤ measure μ f) →
      MeasuredStrongLiveness P μ t S → BoundedStrongLiveness P S n
    measured→counted P μ t S n long hit x s = hit x s (long s)

    -- A productive family supplies as many steps as the bound requests.
    boundedStep→step : (P : Test A) (S : Test C) (n : ℕ) →
      BoundedStrongStepPreservation P S n → StrongStepPreservation P S
    boundedStep→step P S n b x T i more
      with productivePrefix C S (concreteState (depart x)) T i more (suc n)
    ... | y , f , s , tf , incl with b x s
    ... | z , g , at , pg = z , g , incl at , pg

    boundedStrongLive→strongLive :
      (P : Progress A ℓ) (S : Test C) (n : ℕ) →
      BoundedStrongLiveness P S n → StrongLiveness P S
    boundedStrongLive→strongLive P = boundedStep→step (isProgress P)

    boundedStep→boundedStrongLive :
      (a : Test A) (c : Test C) (P : Progress A ℓ) (n : ℕ) →
      (∀ {x y} (f : A [ x , y ]) → a f → isProgress P f) →
      BoundedStrongStepPreservation a c n → BoundedStrongLiveness P c n
    boundedStep→boundedStrongLive a c P n advances b r s =
      let y , f , t , p = b r s in y , f , t , advances (abstractTransition f) p

    -- LongEnough supplies the concrete prefix to which the bound applies.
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
