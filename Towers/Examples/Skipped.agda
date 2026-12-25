{-
  A single concrete transition jumps from a to c. The upper
  layer can account for progress at b, but the lower layer has
  no state there. The straight composite has nowhere to report
  progress. The skew bridge can keep the remaining run b → c
  as slack and retain the original bound. Compare Examples.Parity.
-}
module Towers.Examples.Skipped where

open import Cubical.Foundations.Prelude hiding (lower)
open import Towers.Examples.Fixtures.Chain
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory
  using (FullInclusion; FullSubcategory)
open import Towers.Straight.Base
open import Towers.Test
import Cubical.Categories.Span as S
open import Towers.Straight.Liveness
import Towers.Skew.Liveness as Skew
open import Towers.Liveness.Progress using (Progress)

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
hi (b , _) {z = z} f q = Cubical.Data.Empty.rec
  (<-irrefl (≤-trans q (bound z)))
  where
  -- No position lies beyond c.
  bound : (w : Point) → height w ≤ 2
  -- Compare each of the three heights with two.
  bound a = zero-≤
  bound b = ≤-sucℕ
  bound c = ≤-refl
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
open import Towers.Straight.AsSkew using (fromStraight)
open import Towers.Skew.Composition using (module Stack)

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
