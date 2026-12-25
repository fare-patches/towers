{-
  Each abstract instruction takes two concrete ticks. At every
  even tick we have a safe point. Starting at zero we see the
  first abstract step at two, the second at four, and so on.

  Group the same execution into transitions ending at 1, 3, 5, …
  and none of the supplied boundaries after zero is a safe point.
  The computation still reaches every even tick. Strong liveness
  for atomic steps and ordinary liveness both hold.
-}
module Towers.Examples.AtomicSteps where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty as E using (⊥)
open import Cubical.Categories.Category
open import Cubical.Categories.Instances.FullSubcategory using (FullInclusion; FullSubcategory)
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Towers.Examples.Fixtures.Chain using (chain; rankProgress)
open import Towers.Test using (Test)
open import Towers.Straight.Base
open import Towers.Straight.Liveness

-- Each pair of ticks brings us back to a safe point.
Even : ℕ → Type₀
Even zero = Unit
Even (suc zero) = ⊥
Even (suc (suc n)) = Even n

C = chain (λ (n : ℕ) → n)
A = FullSubcategory C Even
-- Pair each completed instruction with its even tick count.
impl : StraightImplementation A C
impl = S.span A 𝟙⟨ A ⟩ (FullInclusion C Even)
P = rankProgress A fst (λ f → f) 0
Q = rankProgress C (λ n → n) (λ f → f) 0

-- One concrete step advances the clock by one tick.
one : Test C
one {m} {n} _ = suc m ≡ n
-- One abstract instruction advances the same clock by two.
two : Test A
two {m , _} {n , _} _ = suc (suc m) ≡ n

private
  module _ (X : Computation {ℓ-zero}) (rank : Category.ob X → ℕ) where
    -- Measure a tick by the change in rank, independently of the state type.
    tick : Test X
    tick {x} {y} _ = suc (rank x) ≡ rank y
    -- A segment of k ticks raises the rank by exactly k.
    distance : ∀ {x y k} {f : X [ x , y ]} →
      Count.Segment X tick x k f → k + rank x ≡ rank y
    -- Accumulate the unit increase of each successive tick.
    distance Count.start = refl
    distance (Count.next s g q) = cong suc (distance s) ∙ q

-- The second tick is already a boundary of the supplied segment.
withinTwo : BoundedStrongStepLiveness impl (λ {x} {y} → two {x} {y}) one 1
-- The second tick ends at an even position. Take the last boundary.
withinTwo (m , e) {n} {f} s =
  let p = distance C (λ i → i) {m} {n} s
  in (n , subst Even p e) , f , Count.last C one m s , p

-- Every productive execution of single ticks completes an instruction.
singleStep : StrongStepLiveness impl (λ {x} {y} → two {x} {y}) one
-- Ask for the first two ticks of that execution.
singleStep = boundedStrongStepLiveness→strongStepLiveness impl (λ {x} {y} → two {x} {y}) one 1 withinTwo

-- Completing an instruction strictly increases the abstract rank.
atomAdvances : ∀ {x y} (f : A [ x , y ]) → two {x} {y} f → Progress.isProgress P {x} {y} f
-- Substitute the exact two-tick distance in the progress inequality.
atomAdvances {m , _} f p = subst (λ k → suc m ≤ k) p ≤-sucℕ

-- Abstract progress is visible at a supplied single-tick boundary.
strong : StrongLiveness impl P one
-- Use the completed instruction as evidence of progress.
strong = strongStepLiveness→strongLiveness impl (λ {x} {y} → two {x} {y}) one P
  (λ {x} {y} → atomAdvances {x} {y}) singleStep

-- Progress from m to n gives us suc m ≤ n directly. Take the
-- first tick and leave that proof as the remaining transition.
firstTick : StartsWithStep C one Q
-- Split at m + 1. The original progress inequality covers the suffix.
firstTick {m} f p = suc m , ≤-sucℕ , p , refl , isProp≤ _ _

-- Even grouped ticks still admit a prefix making abstract progress.
live : Liveness impl P Q
-- Expose individual ticks with firstTick and apply strong.
live = strongLiveness→liveness impl P Q one firstTick strong

-- A productive family containing zero and all the odd boundaries.
oddOnly : AcceptablePrefixes C 0
oddOnly {n} _ = Even n → n ≡ 0

-- We can always choose a later odd boundary.
later : (n : ℕ) → Σ[ k ∈ ℕ ] (suc n ≤ k) × (Even k → ⊥)
-- Start at 1 or 3. Shifting both ends by two preserves parity.
later zero = 1 , ≤-refl , λ ()
later (suc zero) = 3 , ≤-sucℕ , λ ()
later (suc (suc n)) with later n
... | k , p , q = suc (suc k) , suc-≤-suc (suc-≤-suc p) , q

-- Requiring progress at a supplied boundary fails for grouped ticks.
fails : StrongLiveness impl P (Progress.isProgress Q) → ⊥
-- Use oddOnly. Its only even endpoint is zero, where no progress occurred.
fails live with live (0 , tt) oddOnly (λ _ → refl)
  (λ { {n} _ _ → let k , p , q = later n in k , ≤-trans ≤-sucℕ p , p , λ e → E.rec (q e) })
... | (n , e) , f , t , p = ¬-<-zero (subst (λ k → 1 ≤ k) (t e) p)
