{-
  A lower transition skips the only progress the upper layer can observe.
  Bounded liveness and joint progress can fail for the path pullback.
  Requiring synchronized observations also defeats bounded liveness
  for the skew stack. Compare Counterexamples.Parity.
-}
module Towers.Counterexamples.Skipped where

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
open import Towers.Implementation
open import Towers.Test
import Cubical.Categories.Span as S
open import Towers.Liveness
open import Towers.Progress using (Progress; JointProgressFor)

private
  jump : Bool → Point
  jump false = a
  jump true = c

  rank : Bool → ℕ
  rank x = height (jump x)

  C = chain rank

  lower : Implementation M C
  lower .S.Span.apex = C
  lower .S.Span.right = 𝟙⟨ _ ⟩
  lower .S.Span.left .Functor.F-ob x = jump x
  lower .S.Span.left .Functor.F-hom f = f
  lower .S.Span.left .Functor.F-id = refl
  lower .S.Span.left .Functor.F-seq _ _ = refl

  upper : Implementation M M
  upper = S.span (FullSubcategory M visible)
    (FullInclusion _ _) (FullInclusion _ _)

  P Q : Progress M ℓ-zero
  P = rankProgress M height (λ f → f) 0
  Q = rankProgress M height (λ f → f) 1
  R : Progress C ℓ-zero
  R = rankProgress C rank (λ f → f) 1

lo : BoundedLiveness lower Q R
lo x {z = z} d f r = z , ≤-trans d f , ≤-refl , isProp≤ _ _ ,
  ≤-trans (suc-≤-suc (suc-≤-suc d)) r

hi : BoundedLiveness upper P Q
hi (a , _) {z = z} d f q = (b , tt) , zero-≤ ,
  ≤-trans ≤-sucℕ (≤-trans (suc-≤-suc (suc-≤-suc d)) q) ,
  isProp≤ _ _ , ≤-refl
hi (b , _) {z = z} d f q = Cubical.Data.Empty.rec
  (<-irrefl (≤-trans (≤-trans (suc-≤-suc (suc-≤-suc d)) q) (bound z)))
  where
  bound : (w : Point) → height w ≤ 2
  bound a = zero-≤
  bound b = ≤-sucℕ
  bound c = ≤-refl
hi (c , ()) d f q

fails : BoundedLiveness (upper I⋆ lower) P R → ⊥
fails live with live (((a , tt) , false) , refl) {false} {true}
  ≤-refl zero-≤ ≤-refl
... | (((z , oz) , false) , e) , _ , _ , _ , p =
  ¬-<-zero (subst (λ w → 0 < height w) e p)
... | (((z , oz) , true) , e) , _ = subst visible e oz

-- The same jump also defeats joint progress. Give the
-- top chain ranks 0,1,1 so no progress is requested from b.
private
  topRank : Point → ℕ
  topRank a = 0
  topRank b = 1
  topRank c = 1

  abstractProgress : Test M
  abstractProgress {x} {y} _ = topRank x < topRank y
  progress : Test C
  progress {x} {y} _ = rank x < rank y

upperProgresses :
  JointProgressFor upper abstractProgress (Progress.isProgress P)
upperProgresses (a , _) _ _ = (b , tt) , zero-≤ , ≤-refl , ≤-refl
upperProgresses (b , _) {a} _ p = Cubical.Data.Empty.rec (¬-<-zero p)
upperProgresses (b , _) {b} _ p = Cubical.Data.Empty.rec (<-irrefl p)
upperProgresses (b , _) {c} _ p = Cubical.Data.Empty.rec (<-irrefl p)
upperProgresses (c , ()) _ _

lowerProgresses : JointProgressFor lower (Progress.isProgress P) progress
lowerProgresses false _ _ = true , zero-≤ , ≤-sucℕ , ≤-sucℕ
lowerProgresses true {a} _ p = Cubical.Data.Empty.rec (¬-<-zero p)
lowerProgresses true {b} _ p =
  Cubical.Data.Empty.rec (¬-<-zero (pred-≤-pred p))
lowerProgresses true {c} _ p = Cubical.Data.Empty.rec (<-irrefl p)

progressFails :
  JointProgressFor (upper I⋆ lower) abstractProgress progress → ⊥
progressFails ap with ap (((a , tt) , false) , refl) {b} zero-≤ ≤-refl
... | ((_ , false) , _) , _ , p , _ = <-irrefl p
... | (((z , oz) , true) , e) , _ = subst visible e oz

-- The lower layer skips b on its way to c. The bridge can
-- retain the suffix b → c even though the upper layer has no
-- observation at c and we require observations to synchronize.
open import Towers.Skew.Base using (fromSimple)
open import Towers.Skew.Composition using (module Stack)

private
  same : Test M
  same {x} {y} _ = x ≡ y
  module K = Stack (fromSimple upper) (fromSimple lower) same same

skewBound : SkewBoundedLiveness K.stack P R
skewBound = stackBoundedLiveness (fromSimple upper) (fromSimple lower)
  same same P Q R hi lo

observationBoundFails : BoundedLivenessAtObservation K.stack P R → ⊥
observationBoundFails live with live (false , (a , tt) , ≤-refl , refl) {false} {true}
  ≤-refl zero-≤ ≤-refl
... | (false , (z , _) , _ , e) , _ , _ , _ , p =
  ¬-<-zero (subst (λ w → 0 < height w) (sym e) p)
... | (true , (z , oz) , _ , e) , _ = subst visible (sym e) oz
