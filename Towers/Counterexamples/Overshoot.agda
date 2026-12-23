{-
  Two total, weakly realizable layers can lose weak realizability
  under pullback when the lower layer overshoots the last observation.
-}
module Towers.Counterexamples.Overshoot where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt; tt*)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory
  using (FullInclusion; FullSubcategory)
import Cubical.Categories.Span as S
open import Towers.Straight.Base
open import Towers.Test
open import Towers.Straight.Observability using (Observability)
open import Towers.Straight.Realizability using (WeakRealizability)
open import Cubical.Categories.Functor.Modal using (SplitSurjectiveOb)
open import Towers.Examples.Fixtures.Chain

private
  top = FullSubcategory M visible
  upper : StraightImplementation top M
  upper = S.span top 𝟙⟨ top ⟩ (FullInclusion M visible)

  -- Intersect the orders a < b < c and b < a < c. This leaves
  -- a → c and b → c as the only nonidentity transitions.
  rank : Point → ℕ
  rank a = 1
  rank b = 0
  rank c = 2

  bottom : Computation {ℓ-zero}
  bottom .Category.ob = Point
  bottom .Category.Hom[_,_] x y = (height x ≤ height y) × (rank x ≤ rank y)
  bottom .Category.id = ≤-refl , ≤-refl
  bottom .Category._⋆_ (f , g) (h , k) = ≤-trans f h , ≤-trans g k
  bottom .Category.⋆IdL _ = isProp× isProp≤ isProp≤ _ _
  bottom .Category.⋆IdR _ = isProp× isProp≤ isProp≤ _ _
  bottom .Category.⋆Assoc _ _ _ = isProp× isProp≤ isProp≤ _ _
  bottom .Category.isSetHom = isProp→isSet (isProp× isProp≤ isProp≤)

  lower : StraightImplementation M bottom
  lower .S.Span.apex = bottom
  lower .S.Span.right = 𝟙⟨ bottom ⟩
  lower .S.Span.left .Functor.F-ob x = x
  lower .S.Span.left .Functor.F-hom = fst
  lower .S.Span.left .Functor.F-id = refl
  lower .S.Span.left .Functor.F-seq _ _ = refl

  end : (z : Point) → height z ≤ 2
  end a = zero-≤
  end b = ≤-sucℕ
  end c = ≤-refl
  endRank : (z : Point) → rank z ≤ 2
  endRank a = ≤-sucℕ
  endRank b = zero-≤
  endRank c = ≤-refl

bothTotal : SplitSurjectiveOb (StraightImplementation.abstractLeg upper) ×
            SplitSurjectiveOb (StraightImplementation.abstractLeg lower)
bothTotal = (λ x → x , refl) , (λ x → x , refl)

upperPrefix : WeakRealizability upper
upperPrefix x {y} h = y , h , ≤-refl , tt* , isProp≤ _ _

-- Always finish at c, even for the transition a → b.
lowerPrefix : WeakRealizability lower
lowerPrefix x {y} h = c , (end x , endRank x) , end y , tt* , isProp≤ _ _

-- The lower layer can overshoot b to c. No suffix from c reaches
-- either upper observation, even if every suffix counts as simple.
upperNotObservable : (simple : Test M) → Observability upper simple → ⊥
upperNotObservable simple observe with observe (b , tt) {c} ≤-sucℕ
... | (a , _) , _ , s , _ = ¬-<-zero s
... | (b , _) , _ , s , _ = <-irrefl s
... | (c , ()) , _

compositeFails : WeakRealizability (upper I⋆ lower) → ⊥
compositeFails pc with pc (((a , tt) , a) , refl) {b , tt} zero-≤
... | (((z , oz) , y) , p) , ((_ , (_ , r)) , _) , k , _ =
  impossible z oz k (subst (λ w → 1 ≤ rank w) (sym p) r)
  where
  impossible : (w : Point) → visible w → 1 ≤ height w → 1 ≤ rank w → ⊥
  impossible a _ h _ = ¬-<-zero h
  impossible b _ _ h = ¬-<-zero h
  impossible c () _ _
