{-
  Above, observe zero and the odds. Below, visit the evens. Every two
  middle ticks suffice for upper progress. After zero the observations
  can stay one tick apart forever without coinciding again.
  Each layer preserves Running, but their straight composite cannot
  return with progress even from the empty prefix.
  The skew stack retains the bound for any choice of slack tests.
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
open import Cubical.Categories.Span.Comma
open import Towers.Straight.Liveness
import Towers.Skew.Liveness as Skew
open import Towers.Examples.Fixtures.Chain using (chain; rankProgress)

private
  -- The historical formulation starts at a simultaneous observation.
  -- Keep it here solely to exhibit the composition failure.
  module _ {A C : Computation {ℓ-zero}} (I : StraightImplementation A C) where
    open StraightImplementation I

    Aligned : Progress A ℓ-zero → Progress C ℓ-zero → Type₁
    Aligned P S = (x : B.ob) (T : AcceptableFuture C (concreteState x)) →
      T (Category.id C) → Productive C _ S T →
      (∀ {y z} (f : C [ concreteState x , y ]) (g : C [ y , z ]) →
        T (f ⋆⟨ C ⟩ g) → T f) → Hit I P x T

    aligned : (P : Progress A ℓ-zero) (Q : Progress C ℓ-zero) →
      Liveness I P Q → Aligned P Q
    aligned P Q live x T root more cut
      with live ((x , concreteState x) , Category.id C) T root more
    ... | ((y , z) , e) , ((g , f) , square) , tf , pg =
      y , g , cut (concreteTransition g) e
        (subst T (sym (Category.⋆IdL C f) ∙ square) tf) , pg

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

-- After any middle prefix, advance to a strictly later odd tick.
upperPreservesRunning : JourneyProgress.RunningPreservation upper P
upperPreservesRunning x _ {n} f with evenAtLeast n
... | k , e , p =
  ((suc k , e) , ≤-suc (≤-trans f p) , ≤-suc p , tt* , isProp≤ _ _) ,
  suc-≤-suc (≤-trans f p)

-- The machine visits even ticks. Two more ticks always suffice.
lowerPreservesRunning : JourneyProgress.RunningPreservation lower Q
lowerPreservesRunning x _ {n , e} f =
  ((suc (suc n) , e) , ≤-suc (≤-suc f) , ≤-suc ≤-sucℕ , tt* , isProp≤ _ _) ,
  suc-≤-suc (suc-≤-suc f)

-- The program can advance from zero to one. Ask for any progress
-- from the shared start, before the machine has even taken a step.
-- A return at zero makes no progress. A later return would require
-- an intermediate tick that is both odd and even.
runningPreservationFails : JourneyProgress.RunningPreservation (upper I⋆ lower) P → ⊥
runningPreservationFails keep with keep (((0 , tt) , (0 , tt)) , refl)
  ((1 , tt) , zero-≤ , ≤-refl) (Category.id C)
... | ((((zero , _) , _) , _) , _) , p = ¬-<-zero p
... | ((((suc n , v) , (_ , en)) , e) , _) , _ = disjoint n v (subst Even (sym e) en)

staggeredBound : BoundedLiveness (commaCompose upper lower) P R
staggeredBound = boundedLiveCompose upper lower P Q R hi lo

staggeredLive : Liveness (commaCompose upper lower) P R
staggeredLive = liveCompose upper lower P Q R upperLive lowerLive

-- Both original layers are live even in the old sense.
layersLive : Aligned upper P Q ×
             Aligned lower Q R
layersLive = aligned upper P Q upperLive ,
             aligned lower Q R lowerLive

-- All bottom transitions from zero form a prefix-closed productive family.
alignedFails : Aligned (upper I⋆ lower) P R → ⊥
alignedFails live with live (((0 , tt) , (0 , tt)) , refl) (λ _ → Unit) tt
  (λ { {n , en} _ _ → (suc (suc n) , en) , ≤-suc ≤-sucℕ , ≤-refl , tt })
  (λ _ _ _ → tt)
... | (((zero , _) , _) , _) , _ , _ , p = ¬-<-zero p
... | (((suc n , v) , (_ , en)) , e) , _ = disjoint n v (subst Even (sym e) en)

-- Changing only the property cannot repair exact span composition.
exactFails : Liveness (upper I⋆ lower) P R → ⊥
exactFails live = alignedFails (aligned (upper I⋆ lower) P R live)

open import Towers.Test using (Test)
open import Towers.Straight.AsSkew using (fromStraight)
open import Towers.Skew.Composition using (module Stack)

module _ (up down : Test M) where
  private module K = Stack (fromStraight upper) (fromStraight lower) up down

  skewBound : Skew.BoundedLiveness K.stack P R
  skewBound = Skew.stackBoundedLiveness (fromStraight upper) (fromStraight lower)
    up down P Q R hi lo

  skewLive : Skew.Liveness K.stack P R
  skewLive = Skew.stepBound→live K.stack P R skewBound
