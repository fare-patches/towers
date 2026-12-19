{-
  Above, observe zero and the odds. Below, visit the evens. Every two
  middle ticks suffice for upper progress. After zero the observations
  can stay one tick apart forever without coinciding again.
-}
module Towers.Counterexamples.Parity where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory
  using (FullInclusion; FullSubcategory)
import Cubical.Categories.Span as S
open import Towers.Implementation
open import Towers.Test
open import Towers.Runs.Base
open import Towers.Liveness.Staggered
open import Towers.Counterexamples.Fixtures.Chain using (chain)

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

  upper : Implementation A M
  upper = S.span A 𝟙⟨ A ⟩ (FullInclusion M Visible)

  lower : Implementation M C
  lower = S.span C (FullInclusion M Even) 𝟙⟨ C ⟩

  P : Test A
  P {x} {y} _ = x .fst < y .fst
  Q : Test M
  Q {x} {y} _ = suc (suc x) ≤ y
  R : Test C
  R {x} {y} _ = suc (suc (x .fst)) ≤ y .fst

  hi : StaggeredBoundedLiveness upper (λ {x} {y} → P {x} {y}) Q
  hi (zero , _) d f q =
    (1 , tt) , zero-≤ , ≤-trans ≤-sucℕ
      (≤-trans (suc-≤-suc (suc-≤-suc d)) q) , isProp≤ _ _ , ≤-refl
  hi (suc n , en) d f q =
    (suc (suc (suc n)) , en) , ≤-suc ≤-sucℕ ,
    ≤-trans (suc-≤-suc (suc-≤-suc d)) q , isProp≤ _ _ , ≤-sucℕ

  lo : StaggeredBoundedLiveness lower Q (λ {x} {y} → R {x} {y})
  lo x {z = z} d f r = z , ≤-trans d f , ≤-refl , isProp≤ _ _ ,
    ≤-trans (suc-≤-suc (suc-≤-suc d)) r

  disjoint : (n : ℕ) → Even n → Even (suc n) → ⊥
  disjoint zero _ ()
  disjoint (suc zero) () _
  disjoint (suc (suc n)) = disjoint n

  upperLive : StaggeredLiveness upper (λ {x} {y} → P {x} {y}) Q
  upperLive = staggeredStep→live upper (λ {x} {y} → P {x} {y}) Q hi

  lowerLive : StaggeredLiveness lower Q (λ {x} {y} → R {x} {y})
  lowerLive = staggeredStep→live lower Q (λ {x} {y} → R {x} {y}) lo

staggeredBound : StaggeredBoundedLiveness (staggered upper lower)
  (λ {x} {y} → P {x} {y}) (λ {x} {y} → R {x} {y})
staggeredBound = staggeredBoundedCompose upper lower
  (λ {x} {y} → P {x} {y}) Q (λ {x} {y} → R {x} {y}) hi lo

staggeredLive : StaggeredLiveness (staggered upper lower)
  (λ {x} {y} → P {x} {y}) (λ {x} {y} → R {x} {y})
staggeredLive = staggeredLiveCompose upper lower
  (λ {x} {y} → P {x} {y}) Q (λ {x} {y} → R {x} {y}) upperLive lowerLive

-- Both original layers are live even in the old sense.
layersLive : Runs.Liveness upper (λ {x} {y} → P {x} {y}) Q ×
             Runs.Liveness lower Q (λ {x} {y} → R {x} {y})
layersLive = startAlignedLive upper (λ {x} {y} → P {x} {y}) Q upperLive ,
             startAlignedLive lower Q (λ {x} {y} → R {x} {y}) lowerLive

-- All bottom effects from zero form a prefix-closed productive family.
exactFails : Runs.Liveness (upper I⋆ lower)
  (λ {x} {y} → P {x} {y}) (λ {x} {y} → R {x} {y}) → ⊥
exactFails live with live (((0 , tt) , (0 , tt)) , refl) (λ _ → Unit) tt
  (λ { {n , en} _ _ → (suc (suc n) , en) , ≤-suc ≤-sucℕ , ≤-refl , tt })
  (λ _ _ _ → tt)
... | (((zero , _) , _) , _) , _ , _ , p = ¬-<-zero p
... | (((suc n , v) , (_ , en)) , e) , _ = disjoint n v (subst Even (sym e) en)
