{-
  The upper layer visits zero and the odd intermediate ticks.
  The lower layer visits the even ticks. Every two ticks suffice
  for upper progress, yet the layers never meet again after zero.
  Each layer preserves Running, but their straight composite cannot
  return with progress even from the empty prefix.
  Even strong liveness of the lower layer leaves the straight
  composite unable to account for any abstract progress.
  The skew stack remains live and retains the bound for any
  choice of slack tests.
-}
module Towers.Examples.Parity where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt; tt*)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory
  using (FullInclusion; FullSubcategory)
import Cubical.Categories.Span as S
open import Towers.Straight.Base
open import Towers.Liveness.Progress using (Progress; module JourneyProgress)
open import Towers.Straight.Liveness
import Towers.Skew.Liveness as Skew
open import Towers.Examples.Fixtures.Chain using (chain; rankProgress)

private
  Even : ℕ → Type₀
  Even zero = Unit
  Even (suc zero) = ⊥
  Even (suc (suc n)) = Even n

  Visible : ℕ → Type₀
  Visible zero = Unit
  Visible (suc n) = Even n

  M = chain (λ (n : ℕ) → n)
  A = FullSubcategory M Visible
  C = FullSubcategory M Even

  upper : StraightImplementation A M
  upper = S.span A 𝟙⟨ A ⟩ (FullInclusion M Visible)

  lower : StraightImplementation M C
  lower = S.span C (FullInclusion M Even) 𝟙⟨ C ⟩

  P : Progress A ℓ-zero
  P = rankProgress A fst (λ f → f) 0
  Q : Progress M ℓ-zero
  Q = rankProgress M (λ n → n) (λ f → f) 1
  R : Progress C ℓ-zero
  R = rankProgress C fst (λ f → f) 1

  hi : BoundedLiveness upper P Q
  hi (zero , _) d f q =
    (1 , tt) , zero-≤ , ≤-trans ≤-sucℕ
      (≤-trans (suc-≤-suc (suc-≤-suc d)) q) , isProp≤ _ _ , ≤-refl
  hi (suc n , en) d f q =
    (suc (suc (suc n)) , en) , ≤-suc ≤-sucℕ ,
    ≤-trans (suc-≤-suc (suc-≤-suc d)) q , isProp≤ _ _ , ≤-sucℕ

  lo : BoundedLiveness lower Q R
  lo x {z = z} d f r = z , ≤-trans d f , ≤-refl , isProp≤ _ _ ,
    ≤-trans (suc-≤-suc (suc-≤-suc d)) r

  disjoint : (n : ℕ) → Even n → Even (suc n) → ⊥
  disjoint zero _ ()
  disjoint (suc zero) () _
  disjoint (suc (suc n)) = disjoint n

  upperLive : Liveness upper P Q
  upperLive = stepBound→live upper P Q hi

  lowerLive : Liveness lower Q R
  lowerLive = stepBound→live lower Q R lo

  evenAtLeast : (n : ℕ) → Σ[ k ∈ ℕ ] Even k × (n ≤ k)
  evenAtLeast zero = 0 , tt , ≤-refl
  evenAtLeast (suc zero) = 2 , tt , ≤-sucℕ
  evenAtLeast (suc (suc n)) with evenAtLeast n
  ... | k , e , p = suc (suc k) , e , suc-≤-suc (suc-≤-suc p)

-- After any intermediate prefix, advance to a strictly later odd tick.
upperPreservesRunning : JourneyProgress.RunningPreservation upper P
upperPreservesRunning x _ {n} f with evenAtLeast n
... | k , e , p =
  ((suc k , e) , ≤-suc (≤-trans f p) , ≤-suc p , tt* , isProp≤ _ _) ,
  suc-≤-suc (≤-trans f p)

-- The concrete computation visits even ticks. Two more ticks always suffice.
lowerPreservesRunning : JourneyProgress.RunningPreservation lower Q
lowerPreservesRunning x _ {n , e} f =
  ((suc (suc n) , e) , ≤-suc (≤-suc f) , ≤-suc ≤-sucℕ , tt* , isProp≤ _ _) ,
  suc-≤-suc (suc-≤-suc f)

-- The abstract computation can advance from zero to one. Ask for any progress
-- from the shared start, before any concrete step.
-- A return at zero makes no progress. A later return would require
-- an intermediate tick that is both odd and even.
runningPreservationFails : JourneyProgress.RunningPreservation (upper I⋆ lower) P → ⊥
runningPreservationFails keep with keep (((0 , tt) , (0 , tt)) , refl)
  ((1 , tt) , zero-≤ , ≤-refl) (Category.id C)
... | ((((zero , _) , _) , _) , _) , p = ¬-<-zero p
... | ((((suc n , v) , (_ , en)) , e) , _) , _ = disjoint n v (subst Even (sym e) en)

-- At even ticks the lower layer records the entire concrete run.
-- Its intermediate and concrete progress tests agree by definition.
lowerStrong : StrongLiveness lower Q (λ {x} {y} → Progress.isProgress R {x} {y})
lowerStrong = stronglyLiveId C R

layersLive : Liveness upper P Q × StrongLiveness lower Q (λ {x} {y} → Progress.isProgress R {x} {y})
layersLive = upperLive , lowerStrong

-- From zero the concrete computation can keep advancing by two.
-- No positive tick can be a safe point of the straight composite.
exactFails : Liveness (upper I⋆ lower) P R → ⊥
exactFails live with live (((((0 , tt) , (0 , tt)) , refl) , (0 , tt)) , ≤-refl)
  (λ _ → Unit) tt
  (λ { {n , en} _ _ → (suc (suc n) , en) , ≤-suc ≤-sucℕ , ≤-refl , tt })
... | (((((zero , _) , _) , _) , _) , _) , _ , _ , p = ¬-<-zero p
... | (((((suc n , v) , (_ , en)) , e) , _) , _) , _ = disjoint n v (subst Even (sym e) en)

open import Towers.Test using (Test; anyTransition)
open import Towers.Straight.AsSkew using (fromStraight)
open import Towers.Skew.Composition using (module Stack)

module _ (up down : Test M) where
  private module K = Stack (fromStraight upper) (fromStraight lower) up down

  skewBound : Skew.BoundedLiveness K.stack P R
  skewBound = Skew.stackBoundedLiveness (fromStraight upper) (fromStraight lower)
    up down P Q R hi lo

  skewLive : Skew.Liveness K.stack P R
  skewLive = stackLiveness (fromStraight upper) (fromStraight lower)
    up down P Q R upperLive lowerLive

import Towers.Skew.Progress as SP
import Towers.Skew.Base as SB

-- Allow the lower layer to round an intermediate request up to an
-- even tick. The two layers then need never synchronize again.
module _ (up : Test M) where
  private
    module K = Stack (fromStraight upper) (fromStraight lower) up (anyTransition M)

    observeEven : SB.Observability (fromStraight lower) (λ {x} {y} → anyTransition C {x} {y})
    observeEven x {z} f = z , f , ≤-refl , tt* , isProp≤ _ _

    roundUp : SB.Realizability (fromStraight lower) (anyTransition M)
    roundUp x {n} f with evenAtLeast n
    ... | k , e , p = (k , e) , ≤-trans f p , p , tt* , isProp≤ _ _

  skewPreservesRunning : SP.RunningPreservation K.stack P
  skewPreservesRunning = SP.runningPreservationCompose (fromStraight upper)
    (fromStraight lower) up (anyTransition M) P
    (SP.returnToRealization (fromStraight upper) P upperPreservesRunning)
    observeEven roundUp
