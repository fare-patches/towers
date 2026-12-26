{-
  Two steps can implement three, and three can implement two.
  We pair the starts and the finishes. In between, neither
  computation has to represent any state of the other.

  If interrupted after the first step, we must finish the sequence
  before we can cross. This gives different slack budgets for
  observation and realization, even though a whole run in either
  direction has a unique interpretation. Backward simulation would
  require a match at that first step, whatever effects we count.
-}
module Towers.Examples.Endpoints where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (propBiimpl→isEquiv; fiber)
open import Cubical.Foundations.HLevels using (isSetΣ)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Data.Empty using (⊥; rec; isProp⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc; _∸_; isSetℕ; znots)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (span)
open import Towers.Examples.Fixtures.Chain using (chain)
open import Towers.Straight.Base
open import Towers.Straight.Interpretability using (StrongInterpretability)
open import Towers.Straight.Return using (ObservabilityAndRealizability; Returnability)
open import Towers.Test using (Test; within)

-- n intermediate states give n + 1 steps. A transition from i to j
-- is the unique run through the intervening positions, provided i ≤ j.
Position : ℕ → Type₀
Position n = Σ[ i ∈ ℕ ] i ≤ suc n

-- Runs can only move forward through the numbered positions.
withInteriorStates : ℕ → Computation {ℓ-zero}
withInteriorStates n = chain {Position n} fst

data Endpoint : Type₀ where
  start finish : Endpoint

-- Order the two shared endpoints from start to finish.
index : Endpoint → ℕ
index start = 0
index finish = 1

-- The bridge has no interior positions.
B : Computation {ℓ-zero}
B = chain index

-- Place the endpoints at zero and n + 1.
at : (n : ℕ) → Endpoint → Position n
at n start = 0 , zero-≤
at n finish = suc n , ≤-refl

-- Neither leg exposes an intermediate position.
interiorUnsafe : ∀ n (i : Position n) → 0 < fst i → fst i < suc n →
  fiber (at n) i → ⊥
-- Neither endpoint can equal a strictly interior index.
interiorUnsafe n i positive before (start , p) =
  ¬-<-zero (subst (0 <_) (sym (cong fst p)) positive)
interiorUnsafe n i positive before (finish , p) =
  <-irrefl (subst (_< suc n) (sym (cong fst p)) before)

-- Map each bridge run to the corresponding run of the given length.
leg : ∀ n → Functor B (withInteriorStates n)
leg n .Functor.F-ob = at n
leg n .Functor.F-hom {start} _ = zero-≤
leg n .Functor.F-hom {finish} {start} f = rec (¬-<-zero f)
leg n .Functor.F-hom {finish} {finish} _ = ≤-refl
leg n .Functor.F-id = isProp≤ _ _
leg n .Functor.F-seq _ _ = isProp≤ _ _

-- The lengths may differ independently on the two sides.
pair : ∀ m n → StraightImplementation (withInteriorStates m) (withInteriorStates n)
pair m n = span B (leg m) (leg n)

-- The concrete endpoints and the run determine the whole bridge run.
strong : ∀ m n → StrongInterpretability (pair m n)
-- Zero and n + 1 distinguish the endpoints. Between any fixed pair
-- there is at most one run and both orders agree.
strong m n .fst = injEmbedding (isSetΣ isSetℕ (λ _ → isProp→isSet isProp≤))
  λ { {start} {start} _ → refl
    ; {finish} {finish} _ → refl
    ; {start} {finish} p → rec (znots (cong fst p))
    ; {finish} {start} p → rec (znots (sym (cong fst p))) }
strong m n .snd start y = propBiimpl→isEquiv isProp≤ isProp≤ (λ _ → zero-≤)
strong m n .snd finish start = propBiimpl→isEquiv isProp≤ isProp≤ (λ f → rec (¬-<-zero f))
strong m n .snd finish finish = propBiimpl→isEquiv isProp≤ isProp≤ (λ _ → ≤-refl)

-- At the start we can return immediately. Once we have taken a
-- step, at most n steps remain before the finish.
steps : ∀ n {i j} → withInteriorStates n [ i , j ] → ℕ
steps n {i} {j} _ = fst j ∸ fst i

-- Bound the number of remaining steps by b.
budget : ∀ n → ℕ → Test (withInteriorStates n)
budget n b {i} {j} = within {C = withInteriorStates n} (λ {x} {y} → steps n {x} {y}) b {i} {j}

-- We can always return within n further steps.
back : ∀ m n → Returnability (pair m n) (λ {i} {j} → budget n n {i} {j})
-- Stay at zero if still there. From any positive index finish the run.
back m n start {zero , _} f = start , ≤-refl , ≤-refl , lift zero-≤ , isProp≤ _ _
back m n finish {zero , _} f = rec (¬-<-zero f)
back m n x {suc i , bound} f =
  finish , toEnd x , bound , lift (∸-≤ n i) , isProp≤ _ _
  where
  -- Both bridge states can reach the finish.
  toEnd : (y : Endpoint) → index y ≤ 1
  toEnd start = zero-≤
  toEnd finish = ≤-refl

-- After just one step we cannot go back to the start. Returning
-- at the finish costs exactly n more steps, so the bound is tight.
necessary : ∀ m n b → Returnability (pair m n) (λ {i} {j} → budget n b {i} {j}) → n ≤ b
-- Interrupt after one step. Only finish can answer.
necessary m n b run with run start {1 , suc-≤-suc zero-≤} zero-≤
... | start , _ , k , _ = rec (¬-<-zero k)
... | finish , _ , _ , cost , _ = lower cost

-- The tight return bound in each direction depends on the length
-- of the computation we interrupt.
bothWays : ∀ m n →
  ObservabilityAndRealizability (pair m n)
    (λ {i} {j} → budget m m {i} {j}) (λ {i} {j} → budget n n {i} {j})
-- Exchange the lengths for the reverse trip.
bothWays m n = back m n , back n m

-- Three concrete steps implement two abstract steps.
twoByThree : StraightImplementation (withInteriorStates 1) (withInteriorStates 2)
twoByThree = pair 1 2

-- Two concrete steps implement three abstract steps.
threeByTwo : StraightImplementation (withInteriorStates 2) (withInteriorStates 1)
threeByTwo = pair 2 1

open import Cubical.Categories.Span.Base using (converseSpan)
import Cubical.HITs.PropositionalTruncation as PT
open import Towers.Appendix.Simulation using (Effect; Simulation; backward→represented)

-- Even ignoring every effect cannot make this particular pairing
-- a backward simulation when the concrete run has an interior state.
noBackward : ∀ m n {E : Type₀} (a : Effect (withInteriorStates m) E)
  (c : Effect (withInteriorStates (suc n)) E) →
  Simulation (converseSpan (pair m (suc n))) (λ {i} {j} → c {i} {j}) (λ {i} {j} → a {i} {j}) → ⊥
-- Stop at position one. The only representatives are at zero and n + 2.
noBackward m n a c sim =
  PT.rec isProp⊥
    (interiorUnsafe (suc n) first ≤-refl (suc-≤-suc zero-<suc))
    (backward→represented (pair m (suc n)) (λ {i} {j} → a {i} {j})
      (λ {i} {j} → c {i} {j}) sim start {first} zero-≤)
  where
  first : Position (suc n)
  first = 1 , suc-≤-suc zero-≤

-- Count one operation when we leave the start. Internal steps
-- contribute nothing further, however many we take.
open import Towers.Straight.AsSkew using (fromStraight)
open import Towers.Skew.Interpretability using (WeakInterpretability)
open import Towers.Straight.Interpretability using (faithful→ordinary; ordinary→weak)
open import Towers.Appendix.MutualImplementation

operations : ∀ n → Effect (withInteriorStates n) ℕ
operations n {zero , _} {suc _ , _} _ = 1
operations n _ = 0

-- The two strong interpretations use the same bridge in opposite directions.
eachImplementsTheOther : ∀ m n → MutualImplementation (fromStraight (pair m n))
eachImplementsTheOther m n = weak m n , weak n m
  where
  weak : ∀ i j → WeakInterpretability (fromStraight (pair i j))
  weak i j = ordinary→weak (pair i j) (faithful→ordinary (pair i j) (strong i j .snd))

-- The count agrees on each pair of runs, so the same counts are
-- possible on both machines despite the failure of simulation above.
sameCounts : ∀ m n → SameBehaviors (fromStraight (pair m n))
  (λ {i} {j} → operations m {i} {j}) (λ {i} {j} → operations n {i} {j})
sameCounts m n = mutual→sameBehaviors (fromStraight (pair m n))
  (λ {i} {j} → operations m {i} {j}) (λ {i} {j} → operations n {i} {j})
  (λ { start start h → refl ; start finish h → refl ; finish _ h → refl })
  (eachImplementsTheOther m n)
