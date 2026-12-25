{-
  Where can we report progress? AtomicSteps varies the boundaries
  of a single run. Skipped and Parity stack two layers whose safe
  points cease to coincide, first on a finite chain, then forever.
-}
module Towers.Examples.Liveness where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty as E using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
import Cubical.Categories.Span as S
open import Towers.Straight.Base
open import Towers.Test using (Test)
open import Towers.Straight.Liveness
open import Towers.Straight.AsSkew using (fromStraight)
open import Towers.Skew.Composition using (module Stack)
import Towers.Skew.Liveness as Skew
open import Towers.Liveness.Progress using (Progress)

{-
  Each abstract instruction takes two concrete ticks. At every
  even tick we have a safe point. Starting at zero we see the
  first abstract step at two, the second at four, and so on.

  Group the same execution into transitions ending at 1, 3, 5, …
  and none of the supplied boundaries after zero is a safe point.
  The computation still reaches every even tick. Strong liveness
  for atomic steps and ordinary liveness both hold.
-}
module AtomicSteps where
  open import Towers.Examples.Fixtures.Chain using (rankProgress)
  open import Towers.Examples.Fixtures.Parity using (Even; disjoint; evenAtLeast)
    renaming (M to C; C to A; lower to evenTicks)

  -- Read the lower span in reverse. The even clock now counts
  -- completed abstract instructions and the concrete clock ticks freely.
  impl : StraightImplementation A C
  impl = S.converseSpan evenTicks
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
  -- Take the successor of the next even tick.
  later n with evenAtLeast n
  ... | k , e , p = suc k , suc-≤-suc p , disjoint k e

  -- Requiring progress at a supplied boundary fails for grouped ticks.
  fails : StrongLiveness impl P (Progress.isProgress Q) → ⊥
  -- Use oddOnly. Its only even endpoint is zero, where no progress occurred.
  fails live with live (0 , tt) oddOnly (λ _ → refl)
    (λ { {n} _ _ → let k , p , q = later n in k , ≤-trans ≤-sucℕ p , p , λ e → E.rec (q e) })
  ... | (n , e) , f , t , p = ¬-<-zero (subst (λ k → 1 ≤ k) (t e) p)

{-
  A single concrete transition jumps from a to c. The upper
  layer can account for progress at b, but the lower layer has
  no state there. The straight composite has nowhere to report
  progress. The skew bridge can keep the remaining run b → c
  as slack and retain the original bound.
-}
module Skipped where
  open import Towers.Examples.Fixtures.Chain
  open import Cubical.Data.Bool using (Bool; false; true)
  open import Cubical.Categories.Functor.Base
  open import Cubical.Categories.Instances.FullSubcategory
    using (FullInclusion; FullSubcategory)

  private
    -- The concrete bit jumps directly from a to c.
    jump : Bool → Point
    jump false = a
    jump true = c

    -- Measure concrete distance in intermediate positions.
    rank : Bool → ℕ
    rank x = height (jump x)

    C = chain rank

    -- Report that jump as the whole intermediate run a → c.
    lower : StraightImplementation M C
    lower .S.Span.apex = C
    lower .S.Span.right = 𝟙⟨ _ ⟩
    lower .S.Span.left .Functor.F-ob x = jump x
    lower .S.Span.left .Functor.F-hom f = f
    lower .S.Span.left .Functor.F-id = refl
    lower .S.Span.left .Functor.F-seq _ _ = refl

    -- The upper layer can report only a and b.
    upper : StraightImplementation M M
    upper = S.span (FullSubcategory M visible)
      (FullInclusion _ _) (FullInclusion _ _)

    -- Abstract progress takes one step. The intermediate bound requires two.
    P Q : Progress M ℓ-zero
    P = rankProgress M height (λ f → f) 0
    Q = rankProgress M height (λ f → f) 1
    -- The one concrete change covers two intermediate steps.
    R : Progress C ℓ-zero
    R = rankProgress C rank (λ f → f) 1

  -- The lower layer accounts for the entire required distance.
  lo : BoundedLiveness lower Q R
  -- Project the jump without leaving any suffix.
  lo x {z = z} f r = z , f , ≤-refl , isProp≤ _ _ , r

  -- Two intermediate steps suffice for one abstract step.
  hi : BoundedLiveness upper P Q
  -- Starting at a, report b. From b fewer than two steps remain.
  hi (a , _) {z = z} f q = (b , tt) , zero-≤ ,
    ≤-trans ≤-sucℕ q ,
    isProp≤ _ _ , ≤-refl
  hi (b , _) {z = z} f q = E.rec
    (<-irrefl (≤-trans q (heightBound z)))
  hi (c , ()) f q

  -- The straight composite cannot account for progress on the jump.
  fails : BoundedLiveness (upper I⋆ lower) P R → ⊥
  -- A shared endpoint at a makes no progress. One at c would require
  -- an upper representative of c.
  fails live with live (((a , tt) , false) , refl) {true} zero-≤ ≤-refl
  ... | (((z , oz) , false) , e) , _ , _ , _ , p =
    ¬-<-zero (subst (λ w → 0 < height w) e p)
  ... | (((z , oz) , true) , e) , _ = subst visible e oz

  -- The lower layer skips b on its way to c. The bridge can
  -- retain the suffix b → c even though the upper layer has no
  -- observation at c and we require observations to synchronize.
  private
    -- Require agreement at each crossing point.
    same : Test M
    same {x} {y} _ = x ≡ y
    module K = Stack (fromStraight upper) (fromStraight lower) same same

  -- The skew bound survives even this restriction on crossings.
  skewBound : Skew.BoundedLiveness K.stack P R
  -- Compose the two bounds. The accomplishment may end inside B.
  skewBound = Skew.boundedLivenessCompose (fromStraight upper) (fromStraight lower)
    same same P Q R hi lo

-- Each layer is live, but after zero the layers never agree on a
-- safe point. A skew stack retains the two-tick bound for any tests.
module Parity where
  open import Towers.Examples.Fixtures.Parity

  private
    -- Two intermediate ticks always suffice for abstract progress.
    hi : BoundedLiveness upper P Q
    -- From zero, stop at one. From an odd tick, take two ticks.
    hi (zero , _) f q =
      (1 , tt) , zero-≤ , ≤-trans ≤-sucℕ q , isProp≤ _ _ , ≤-refl
    hi (suc n , en) f q =
      (suc (suc (suc n)) , en) , ≤-suc ≤-sucℕ ,
      q , isProp≤ _ _ , ≤-sucℕ

    -- Concrete progress meets the intermediate threshold with no slack.
    lo : BoundedLiveness lower Q R
    -- Use the concrete endpoint itself. It is even by construction.
    lo x {z = z} f r = z , f , ≤-refl , isProp≤ _ _ , r

    -- Continued intermediate progress eventually gives abstract progress.
    upperLive : Liveness upper P Q
    -- Use the two-tick bound at the first intermediate advance.
    upperLive = boundedLiveness→liveness upper P Q hi

    -- Continued concrete progress eventually gives intermediate progress.
    lowerLive : Liveness lower Q R
    -- Every concrete step meeting R already meets Q.
    lowerLive = boundedLiveness→liveness lower Q R lo

  -- The lower layer guarantees progress at a supplied concrete boundary.
  lowerStrong : StrongLiveness lower Q (λ {x} {y} → Progress.isProgress R {x} {y})
  -- On even ticks the two tests agree by definition.
  lowerStrong = strongLivenessId C R

  -- These are the two layer guarantees that exactFails shows
  -- are insufficient for ordinary liveness of the straight composite.
  layersLive : Liveness upper P Q × StrongLiveness lower Q (λ {x} {y} → Progress.isProgress R {x} {y})
  -- The lower layer reports every concrete progress boundary exactly.
  layersLive = upperLive , lowerStrong

  -- Ordinary liveness fails for the straight composite.
  exactFails : Liveness (upper I⋆ lower) P R → ⊥
  -- Start at zero and advance by two forever. The only possible
  -- shared endpoint is zero, where the abstract run has made no progress.
  exactFails live with live start
    (λ _ → Unit) tt
    (λ { {n , en} _ _ → (suc (suc n) , en) , ≤-suc ≤-sucℕ , ≤-refl , tt })
  ... | x , _ , _ , p = onlyZero x p

  module _ (up down : Test M) where
    private module K = Stack (fromStraight upper) (fromStraight lower) up down

    -- In the skew stack, two concrete ticks suffice for abstract
    -- progress even though the layers never synchronize again.
    skewBound : Skew.BoundedLiveness K.stack P R
    -- Compose the bounds, leaving any unmatched ticks in the bridge.
    skewBound = Skew.boundedLivenessCompose (fromStraight upper) (fromStraight lower)
      up down P Q R hi lo

    -- The skew stack is live even if we use only the liveness proofs.
    skewLive : Skew.Liveness K.stack P R
    -- The straight lower layer is live at every reachable bridge state.
    skewLive = Skew.livenessCompose (fromStraight upper) (fromStraight lower)
      up down P Q R upperLive (λ { (_ , y , _) → lowerLive y })
