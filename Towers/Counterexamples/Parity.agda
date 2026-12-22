{-
  Above, observe zero and the odds. Below, visit the evens. Every two
  middle ticks suffice for upper progress. After zero the observations
  can stay one tick apart forever without coinciding again.
  One tick of observation slack suffices for the skew stack.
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
open import Towers.Progress.Base using (Progress)
open import Cubical.Categories.Span.Comma
open import Towers.Liveness
open import Towers.Examples.Fixtures.Chain using (chain; rankProgress)

private
  -- The historical formulation starts at a simultaneous observation.
  -- Keep it here solely to exhibit the composition failure.
  module _ {A C : Computation {ℓ-zero}} (I : Implementation A C) where
    open Implementation I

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

  upper : Implementation A M
  upper = S.span A 𝟙⟨ A ⟩ (FullInclusion M Visible)

  lower : Implementation M C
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

-- The same bounds work for the skew bridge. From an even tick
-- the upper observer can always advance to the following odd tick.
open import Towers.Test using (Test)
open import Towers.Skew.Base using (fromSimple)
open import Towers.Skew.Composition using (module Stack)
open import Towers.Observability using (Observability)

private
  oneTick : Test M
  oneTick {x} {y} _ = y ≤ suc x

  nextEven : (n : ℕ) → Σ[ m ∈ ℕ ] Even m × (n ≤ m) × (m ≤ suc n)
  nextEven zero = zero , tt , ≤-refl , ≤-sucℕ
  nextEven (suc zero) = 2 , tt , ≤-sucℕ , ≤-refl
  nextEven (suc (suc n)) with nextEven n
  ... | m , even , p , q = suc (suc m) , even , suc-≤-suc (suc-≤-suc p) ,
    suc-≤-suc (suc-≤-suc q)

  observeUpper : Observability upper oneTick
  observeUpper x {zero} f = (zero , tt) , f , ≤-refl , ≤-sucℕ , isProp≤ _ _
  observeUpper x {suc n} f with nextEven n
  ... | m , even , p , q = (suc m , even) , ≤-trans f (suc-≤-suc p) ,
    suc-≤-suc p , suc-≤-suc q , isProp≤ _ _

  module K = Stack (fromSimple upper) (fromSimple lower) oneTick oneTick

skewBound : BoundedLivenessAtObservation K.stack P R
skewBound = stackBoundedLivenessAtObservation (fromSimple upper) (fromSimple lower)
  oneTick oneTick P Q R observeUpper hi lo
