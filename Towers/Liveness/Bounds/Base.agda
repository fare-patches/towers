{-
  How much new machine work suffices to see progress in the
  program? BoundedLiveness takes a concrete threshold and an
  abstract goal. Outstanding work may help us meet the goal,
  but only fresh work counts towards the threshold.

  UniformLiveness supplies such a threshold for each goal.
  BoundedStrongLiveness instead counts progressing steps and
  requires an answer at one of the supplied boundaries. A bound
  indexed by n allows n + 1 steps.
-}
module Towers.Liveness.Bounds.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Skew.Base using (SkewImplementation; fromSimple)
open import Towers.Progress.Base using (Progress)
open import Towers.Progress.Measure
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

  module _ {A C : Computation {ℓ}} (I : SkewImplementation A C) where
    open SkewImplementation I

    -- Only fresh work f counts toward the threshold. Some prefix of the combined run
    -- d ⋆ f must account for abstract progress. The
    -- suffix e may be left for a later account.
    BoundedLivenessTo : {Y : Type ℓ} → (Y → B.ob) → Progress A ℓ → Progress C ℓ → Type ℓ
    BoundedLivenessTo {Y} endAt P Q = (r : R.ob) {c z : Category.ob C}
      (d : C [ R.concreteState r , c ]) (f : C [ c , z ]) → isProgress Q f →
      Σ[ y ∈ Y ] Σ[ g ∈ B.Hom[ realizeAt r , endAt y ] ]
      Σ[ e ∈ C [ concreteState (endAt y) , z ] ]
        ((d ⋆⟨ C ⟩ f) ≡ (concreteTransition g ⋆⟨ C ⟩ e)) ×
          isProgress P (abstractTransition g)

    -- The program can make progress while the machine keeps running.
    -- The suffix e may already contain irreversible choices. Accounting
    -- for progress gives us no control over those choices.
    SkewBoundedLiveness = BoundedLivenessTo (λ x → x)

    -- Ask for this only if the prefix must end where we can observe.
    BoundedLivenessAtObservation = BoundedLivenessTo observeAt

  module _ {A C : Computation {ℓ}} (I : Implementation A C) where
    open Implementation I

    -- In a simple bridge both endpoints range over all bridge states.
    BoundedLiveness = SkewBoundedLiveness (fromSimple I)

    -- A bound for each demanded abstract threshold. Thresholds can
    -- come from lengths or from factorization counts.
    UniformLiveness : Thresholds A → Thresholds C → Type ℓ
    UniformLiveness P Q = (n : ℕ) → Σ[ m ∈ ℕ ] BoundedLiveness (P n) (Q m)

    -- The chosen observable prefix must occur at an actual segment boundary.
    BoundedStrongLiveness : Progress A ℓ → Progress C ℓ → ℕ → Type ℓ
    BoundedStrongLiveness P S n = (x : B.ob) {y : Category.ob C}
      {f : C [ concreteState x , y ]}
      (s : Count.Segment C S (concreteState x) (suc n) f) →
      Hit I P x (Count.At C S (concreteState x) s)

    -- Measure the composite transition of a segment of progressing steps.
    MeasuredStrongLiveness :
      Progress A ℓ → ProgressMeasure C → ℕ → Progress C ℓ → Type ℓ
    MeasuredStrongLiveness P μ t S =
      (x : B.ob) {n : ℕ} {y : Category.ob C}
      {f : C [ concreteState x , y ]}
      (s : Count.Segment C S (concreteState x) n f) → suc t ≤ measure μ f →
      Hit I P x (Count.At C S (concreteState x) s)
