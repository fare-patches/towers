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
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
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

Even : ℕ → Type₀
Even zero = Unit
Even (suc zero) = ⊥
Even (suc (suc n)) = Even n

C = chain (λ (n : ℕ) → n)
A = FullSubcategory C Even
impl : StraightImplementation A C
impl = S.span A 𝟙⟨ A ⟩ (FullInclusion C Even)
P = rankProgress A fst (λ f → f) 0
Q = rankProgress C (λ n → n) (λ f → f) 0

one : Test C
one {m} {n} _ = suc m ≡ n
two : Test A
two {m , _} {n , _} _ = suc (suc m) ≡ n

private
  module _ (X : Computation {ℓ-zero}) (rank : Category.ob X → ℕ) where
    tick : Test X
    tick {x} {y} _ = suc (rank x) ≡ rank y
    distance : ∀ {x y k} {f : X [ x , y ]} →
      Count.Segment X tick x k f → k + rank x ≡ rank y
    distance Count.start = refl
    distance (Count.next s g q) = cong suc (distance s) ∙ q

-- The second tick is already a boundary of the supplied segment.
withinTwo : BoundedStrongStepPreservation impl (λ {x} {y} → two {x} {y}) one 1
withinTwo (m , e) {n} {f} s =
  let p = distance C (λ i → i) {m} {n} s
  in (n , subst Even p e) , f , Count.last C one m s , p

singleStep : StrongStepPreservation impl (λ {x} {y} → two {x} {y}) one
singleStep = boundedStep→step impl (λ {x} {y} → two {x} {y}) one 1 withinTwo

atomAdvances : ∀ {x y} (f : A [ x , y ]) → two {x} {y} f → Progress.isProgress P {x} {y} f
atomAdvances {m , _} f p = subst (λ k → suc m ≤ k) p ≤-sucℕ

strong : StrongLiveness impl P one
strong = step→strong impl (λ {x} {y} → two {x} {y}) one P
  (λ {x} {y} → atomAdvances {x} {y}) singleStep

-- The witness k of suc m ≤ n counts the ticks after the first.
block : (k : ℕ) {m n : ℕ} (f : m ≤ n) → k + suc m ≡ n → Block C one {m} {n} f
block zero f path = single f path
block (suc k) {m} {n} f path =
  let p : suc (suc m) ≤ n
      p = k , +-suc k (suc m) ∙ path
      g = ≤-trans ≤-sucℕ p
  in subst (λ h → Block C one {m} {n} h) (isProp≤ (≤-trans ≤-sucℕ g) f)
       (first ≤-sucℕ refl (block k {suc m} {n} g (snd p)))

ticks : Decomposes C one Q
ticks f (k , path) = block k f path

live : Liveness impl P Q
live = strong→live impl P Q one ticks strong

-- A productive family containing zero and all the odd boundaries.
oddOnly : AcceptableFuture C 0
oddOnly {n} _ = Even n → n ≡ 0

later : (n : ℕ) → Σ[ k ∈ ℕ ] (suc n ≤ k) × (Even k → ⊥)
later zero = 1 , ≤-refl , λ ()
later (suc zero) = 3 , ≤-sucℕ , λ ()
later (suc (suc n)) with later n
... | k , p , q = suc (suc k) , suc-≤-suc (suc-≤-suc p) , q

fails : StrongLiveness impl P (Progress.isProgress Q) → ⊥
fails live with live (0 , tt) oddOnly (λ _ → refl)
  (λ { {n} _ _ → let k , p , q = later n in k , ≤-trans ≤-sucℕ p , p , λ e → E.rec (q e) })
... | (n , e) , f , t , p = ¬-<-zero (subst (λ k → 1 ≤ k) (t e) p)
