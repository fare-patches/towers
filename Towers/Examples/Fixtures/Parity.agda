{-
  Three clocks share a tick count. M admits every tick, A admits
  zero and the odd ticks, and C admits only the even ticks. Both
  layers agree at zero and never again.

  Examples.Liveness and Examples.Progress stack the layers.
  Examples.Liveness.AtomicSteps also runs the lower span backwards.
  Examples.DeltaLens.Batching rounds requests up to an even tick.
  Examples.ForwardSimulation uses the same rounding to match steps.
-}
module Towers.Examples.Fixtures.Parity where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Empty using (⊥; rec)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory
  using (FullInclusion; FullSubcategory)
import Cubical.Categories.Span as S
open import Towers.Straight.Base
open import Towers.Test using (Test)
open import Towers.Liveness.Progress using (Progress)
open import Towers.Examples.Fixtures.Chain using (ticks; rankProgress)

-- Concrete states occur at zero and every second tick thereafter.
Even : ℕ → Type₀
Even zero = Unit
Even (suc zero) = ⊥
Even (suc (suc n)) = Even n

-- The abstract computation starts at zero and visits the odd ticks.
Visible : ℕ → Type₀
Visible zero = Unit
Visible (suc n) = Even n

-- The intermediate computation can advance from any tick to any later tick.
M = ticks

-- Allow rounding up to the next even tick.
oneTick : Test M
oneTick {n} {k} _ = k ≤ suc n

-- Restrict the abstract states to visible ticks.
A = FullSubcategory M Visible
-- Restrict the concrete states to even ticks.
C = FullSubcategory M Even

-- Each abstract run is the same run of intermediate ticks.
upper : StraightImplementation A M
upper = S.span A 𝟙⟨ A ⟩ (FullInclusion M Visible)

-- Each concrete run accounts for the entire intermediate interval it spans.
lower : StraightImplementation M C
lower = S.span C (FullInclusion M Even) 𝟙⟨ C ⟩

-- Any strict increase of the abstract tick counts as progress.
P : Progress A ℓ-zero
P = rankProgress A fst (λ f → f) 0
-- Intermediate progress requires at least two ticks.
Q : Progress M ℓ-zero
Q = rankProgress M (λ n → n) (λ f → f) 1
-- Concrete progress uses the same threshold on even endpoints.
R : Progress C ℓ-zero
R = rankProgress C fst (λ f → f) 1

-- Two consecutive ticks cannot both be even. In particular,
-- no positive visible tick can also be concrete.
disjoint : (n : ℕ) → Even n → Even (suc n) → ⊥
-- Remove pairs of ticks until one of the two positions is 1.
disjoint zero _ ()
disjoint (suc zero) () _
disjoint (suc (suc n)) = disjoint n

-- Every tick has an even tick at or ahead of it.
evenAtLeast : (n : ℕ) → Σ[ k ∈ ℕ ] Even k × (n ≤ k)
-- Round zero to itself and one to two, then shift by pairs.
evenAtLeast zero = 0 , tt , ≤-refl
evenAtLeast (suc zero) = 2 , tt , ≤-sucℕ
evenAtLeast (suc (suc n)) with evenAtLeast n
... | k , e , p = suc (suc k) , e , suc-≤-suc (suc-≤-suc p)

-- The next even tick is never more than one tick away.
evenBound : (n : ℕ) → evenAtLeast n .fst ≤ suc n
evenBound zero = ≤-sucℕ
evenBound (suc zero) = ≤-refl
evenBound (suc (suc n)) = suc-≤-suc (suc-≤-suc (evenBound n))

-- Any admissible endpoint is the least even tick at or beyond n.
leastEven : ∀ {n k m} → Even k → n ≤ k → k ≤ suc n → Even m → n ≤ m → k ≤ m
leastEven {n} {k} {m} ek nk bound em nm with ≤-split nm
... | inl strictly = ≤-trans bound strictly
... | inr sameTick with ≤-split nk
... | inr e = subst (λ j → j ≤ m) e nm
... | inl strictly = rec (disjoint n (subst Even (sym sameTick) em)
  (subst Even (≤-antisym bound strictly) ek))

evenProp : ∀ n → isProp (Even n)
evenProp zero = isPropUnit
evenProp (suc zero) ()
evenProp (suc (suc n)) = evenProp n

private module Composite = Bridge (upper I⋆ lower)

start : Composite.B.ob
start = ((0 , tt) , (0 , tt)) , refl

-- At a shared safe point, the abstract clock cannot have advanced.
onlyZero : (x : Composite.B.ob) → 0 < fst (Composite.abstractState x) → ⊥
onlyZero (((zero , _) , _) , _) p = ¬-<-zero p
onlyZero (((suc n , v) , (_ , en)) , e) _ = disjoint n v (subst Even (sym e) en)
