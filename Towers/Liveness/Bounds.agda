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
    LongEnough S Q = (x : Category.ob C) (T : AcceptablePrefixes C x) →
      T (Category.id C) → Productive C x (isProgress S) T →
      Σ[ z ∈ Category.ob C ] Σ[ f ∈ C [ x , z ] ] T f × isProgress Q f

  private
    module _ (C : Computation {ℓ}) (step : Test C)
             (x : Category.ob C) where
      open Count C step x
      Arr = Σ[ y ∈ Category.ob C ] C [ x , y ]
      -- Move membership along an equality of endpoints and runs.
      along : (T : AcceptablePrefixes C x) {a b : Arr} →
        T (a .snd) → a ≡ b → T (b .snd)
      -- Transport the evidence for T with the endpoint and run paired.
      along T t p = subst (λ a → T (a .snd)) p t

      -- The bound may be met at any of the supplied boundaries.
      -- Keep evidence that each one belongs to T, so we can use
      -- whichever prefix the bounded liveness proof returns.
      productivePrefix : (T : AcceptablePrefixes C x) → T (Category.id C) →
        Productive C x step T →
        (n : ℕ) → Σ[ y ∈ Category.ob C ] Σ[ f ∈ C [ x , y ] ]
          Σ[ s ∈ Segment n f ]
          T f × (∀ {z} {u : C [ x , z ]} → At s u → T u)
      -- Start at the empty prefix. Each call to more adds one boundary
      -- while preserving membership for all the earlier ones.
      productivePrefix T i more zero = _ , _ , start , i , λ p → along T i p
      productivePrefix T i more (suc n) with productivePrefix T i more n
      ... | y , f , s , tf , incl with more f tf
      ... | z , g , pg , tg = z , _ , next s g pg , tg ,
        λ { (inl p) → along T tg p ; (inr at) → incl at }

  -- A productive family supplies a segment of any requested length.
  -- Its composite may also admit shorter or longer factorizations.
  segmentOfLength : (C : Computation {ℓ}) (S : Progress C ℓ) (n : ℕ) →
    (x : Category.ob C) (T : AcceptablePrefixes C x) →
    T (Category.id C) → Productive C x (isProgress S) T →
    Σ[ y ∈ Category.ob C ] Σ[ f ∈ C [ x , y ] ]
      T f × Count.Segment C (isProgress S) x n f
  -- Keep the final membership and segment from productivePrefix.
  segmentOfLength C S n x T i more with productivePrefix C (isProgress S) x T i more n
  ... | y , f , s , tf , _ = y , f , tf , s

  module _ (C : Computation {ℓ}) (event : Test C)
           (exclude : ∀ {x} → ContainsAtLeast C event 1
             (Category.id C {x}) → ⊥) where
    -- If each step contains a counted event, every finite event
    -- threshold is eventually met, even if a step contains many events.
    eventDiverges : (n : ℕ) → LongEnough C
      (eventProgress C event exclude 0) (eventProgress C event exclude n)
    -- Take n + 1 steps and count one occurrence in each.
    eventDiverges n x T root more
      with segmentOfLength C (eventProgress C event exclude 0)
        (suc n) x T root more
    ... | y , f , tf , s = y , f , tf , segment→contains C event s

  module BoundsFrom {A C : Computation {ℓ}} (I : Bridge A C)
           {D : Type ℓ} (depart : D → Bridge.B.ob I) where
    open Bridge I
    open From I depart

    -- Once a concrete run from departure meets Q, some prefix must
    -- account for abstract progress P. The rest e is concrete slack.
    -- If only the latest part meets Q, the whole run does too, since
    -- prefixing a progressing transition preserves progress.
    BoundedLiveness : Progress A ℓ → Progress C ℓ → Type ℓ
    BoundedLiveness P Q = (r : D) {z : Category.ob C}
      (f : C [ concreteState (depart r) , z ]) → isProgress Q f →
      Σ[ y ∈ B.ob ] Σ[ g ∈ B.Hom[ depart r , y ] ]
      Σ[ e ∈ C [ concreteState y , z ] ]
        (f ≡ (concreteTransition g ⋆⟨ C ⟩ e)) × isProgress P (abstractTransition g)

    -- For each abstract goal P n, find a concrete threshold Q m
    -- that suffices to reach it. The proof needs no ordering of
    -- the goals or thresholds by their indices.
    UniformLiveness : (ℕ → Progress A ℓ) → (ℕ → Progress C ℓ) → Type ℓ
    UniformLiveness P Q = (n : ℕ) → Σ[ m ∈ ℕ ] BoundedLiveness (P n) (Q m)

    -- Within n + 1 designated concrete steps, the abstract goal must be met
    -- at one of the supplied boundaries.
    BoundedStrongStepLiveness : Test A → Test C → ℕ → Type ℓ
    BoundedStrongStepLiveness P S n = (r : D) {y : Category.ob C}
      {f : C [ concreteState (depart r) , y ]}
      (s : Count.Segment C S (concreteState (depart r)) (suc n) f) →
      Accomplishment I P (depart r) (Count.At C S (concreteState (depart r)) s)

    -- Allow any abstract progress at the chosen boundary, keeping
    -- the same limit of n + 1 concrete steps.
    BoundedStrongLiveness : Progress A ℓ → Test C → ℕ → Type ℓ
    BoundedStrongLiveness P = BoundedStrongStepLiveness (isProgress P)

    -- Once the whole segment measures more than t, some supplied
    -- boundary must account for abstract progress, however many
    -- concrete steps the segment contains.
    MeasuredStrongLiveness :
      Progress A ℓ → ProgressMeasure C → ℕ → Test C → Type ℓ
    MeasuredStrongLiveness P μ t S =
      (r : D) {n : ℕ} {y : Category.ob C}
      {f : C [ concreteState (depart r) , y ]}
      (s : Count.Segment C S (concreteState (depart r)) n f) → suc t ≤ measure μ f →
      Accomplishment I (isProgress P) (depart r) (Count.At C S (concreteState (depart r)) s)

    -- Convert a bound on measured work to a step count when every
    -- segment of n + 1 steps exceeds the measurement threshold t.
    measuredStrongLiveness→boundedStrongLiveness :
      (P : Progress A ℓ) (μ : ProgressMeasure C) (t : ℕ)
      (S : Test C) (n : ℕ) →
      (∀ {x y} {f : C [ x , y ]} → Count.Segment C S x (suc n) f →
        suc t ≤ measure μ f) →
      MeasuredStrongLiveness P μ t S → BoundedStrongLiveness P S n
    -- Use long to certify the measurement of the supplied segment s.
    measuredStrongLiveness→boundedStrongLiveness P μ t S n long hit x s = hit x s (long s)

    -- A productive family supplies as many steps as the bound requests.
    boundedStrongStepLiveness→strongStepLiveness : (P : Test A) (S : Test C) (n : ℕ) →
      BoundedStrongStepLiveness P S n → StrongStepLiveness P S
    -- Take n + 1 steps. Use incl to recover membership in T at
    -- whichever boundary b selects.
    boundedStrongStepLiveness→strongStepLiveness P S n b x T i more
      with productivePrefix C S (concreteState (depart x)) T i more (suc n)
    ... | y , f , s , tf , incl with b x s
    ... | z , g , at , pg = z , g , incl at , pg

    -- Ask the productive family for n + 1 steps and keep the boundary
    -- where the bounded guarantee supplies abstract progress.
    boundedStrongLiveness→strongLiveness :
      (P : Progress A ℓ) (S : Test C) (n : ℕ) →
      BoundedStrongLiveness P S n → StrongLiveness P S
    -- Use boundedStrongStepLiveness→strongStepLiveness with abstract progress as the goal.
    boundedStrongLiveness→strongLiveness P = boundedStrongStepLiveness→strongStepLiveness (isProgress P)

    -- If the requested abstract step always makes progress, the same
    -- concrete bound and the same boundary witness that progress.
    boundedStrongStepLiveness→boundedStrongLiveness :
      (a : Test A) (c : Test C) (P : Progress A ℓ) (n : ℕ) →
      (∀ {x y} (f : A [ x , y ]) → a f → isProgress P f) →
      BoundedStrongStepLiveness a c n → BoundedStrongLiveness P c n
    -- Apply advances to the abstract image of the returned run f.
    boundedStrongStepLiveness→boundedStrongLiveness a c P n advances b r s =
      let y , f , t , p = b r s in y , f , t , advances (abstractTransition f) p

    -- A bound in Q suffices for liveness under S if continued S-progress
    -- eventually meets Q.
    boundedLivenessAndLongEnough→liveness : (P : Progress A ℓ) (Q S : Progress C ℓ) →
      BoundedLiveness P Q →
      LongEnough C S Q → Liveness P S
    -- LongEnough supplies a concrete prefix meeting Q. Apply the bound
    -- to that prefix and keep the slack after abstract progress.
    boundedLivenessAndLongEnough→liveness P Q S live enough x T root more
      with enough (concreteState (depart x)) T root more
    ... | z , f , tf , q with live x f q
    ... | y , g , e , eq , pg = y , g , (z , f , e , tf , eq) , pg

    -- When Q itself defines concrete progress, the first progressing
    -- step already meets the bound.
    boundedLiveness→liveness : (P : Progress A ℓ) (Q : Progress C ℓ) →
      BoundedLiveness P Q → Liveness P Q
    -- Use boundedLivenessAndLongEnough→liveness with the same test in both roles.
    boundedLiveness→liveness P Q live =
      boundedLivenessAndLongEnough→liveness P Q Q live enough
      where
      -- One Q-step suffices to reach Q.
      enough : LongEnough C Q Q
      -- Extend the empty prefix and remove its leading identity.
      enough c T root more with more (Category.id C) root
      ... | z , f , q , t = z , f , subst T (Category.⋆IdL C f) t , q
