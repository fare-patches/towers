{-
  What does it take to honor a request? OneWay can realize the
  requested run exactly but cannot reach every representation of
  its target. Overshoot allows extra work and loses even weak
  realizability when we stack the layers.
-}
module Towers.Examples.Realizability where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (tt; tt*; isSetUnit*)
open import Cubical.Categories.Category
open import Towers.Straight.Realizability using (StrongRealizabilityForAllTransitions; WeakRealizability)

-- Even exact realization can leave us unable to change representation.
-- The abstract computation has one state, represented by either bit.
module OneWay where
  open import Towers.Examples.Fixtures.Erasure using (implementsUnit)
  open import Cubical.Data.Bool using (false; true)
  open import Towers.Examples.Fixtures.Return using (Bottom)
  open import Towers.Appendix.Lifting using (Convertibility)

  -- The concrete bit can be set but cannot be cleared.
  flags = implementsUnit Bottom

  -- Every abstract request can be fulfilled exactly.
  exact : StrongRealizabilityForAllTransitions flags
  -- Stay with whichever representation the caller supplied.
  exact x {tt*} f _ = x , Category.id Bottom , tt* , refl , isSetUnit* tt* tt* refl f

  -- Requiring a particular final representation can be impossible.
  cannotConvert : Convertibility flags → ⊥
  -- Converting true to false would require clearing the bit.
  cannotConvert convert = convert true false refl .fst tt

{-
  Two total, weakly realizable layers can lose weak realizability
  under pullback when the lower layer overshoots the last observation.
-}
module Overshoot where
  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Sigma
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Data.Nat.Order
  open import Cubical.Categories.Functor.Base
  open import Cubical.Categories.Instances.FullSubcategory
    using (FullInclusion; FullSubcategory)
  import Cubical.Categories.Span as S
  open import Towers.Straight.Base
  open import Towers.Test
  open import Towers.Straight.Observability using (Observability)
  open import Cubical.Categories.Functor.Modal using (SplitSurjectiveOb)
  open import Towers.Examples.Fixtures.Chain

  private
    top = FullSubcategory M visible
    -- The upper layer represents a and b but has no state for c.
    upper : StraightImplementation top M
    upper = S.span top 𝟙⟨ top ⟩ (FullInclusion M visible)

    -- Intersect the orders a < b < c and b < a < c. This leaves
    -- a → c and b → c as the only nonidentity transitions.
    rank : Point → ℕ
    -- Reverse the order of a and b in this second ranking.
    rank a = 1
    rank b = 0
    rank c = 2

    -- Requiring both rankings to increase weakly rules out a → b
    -- while retaining a → c and b → c.
    bottom : Computation {ℓ-zero}
    bottom .Category.ob = Point
    bottom .Category.Hom[_,_] x y = (height x ≤ height y) × (rank x ≤ rank y)
    bottom .Category.id = ≤-refl , ≤-refl
    bottom .Category._⋆_ (f , g) (h , k) = ≤-trans f h , ≤-trans g k
    bottom .Category.⋆IdL _ = isProp× isProp≤ isProp≤ _ _
    bottom .Category.⋆IdR _ = isProp× isProp≤ isProp≤ _ _
    bottom .Category.⋆Assoc _ _ _ = isProp× isProp≤ isProp≤ _ _
    bottom .Category.isSetHom = isProp→isSet (isProp× isProp≤ isProp≤)

    -- Forget the second ranking to report an intermediate run.
    lower : StraightImplementation M bottom
    lower .S.Span.apex = bottom
    lower .S.Span.right = 𝟙⟨ bottom ⟩
    lower .S.Span.left .Functor.F-ob x = x
    lower .S.Span.left .Functor.F-hom = fst
    lower .S.Span.left .Functor.F-id = refl
    lower .S.Span.left .Functor.F-seq _ _ = refl

    -- The lower layer also permits reaching c from everywhere.
    endRank : (z : Point) → rank z ≤ 2
    -- The second ranking still places c last.
    endRank a = ≤-sucℕ
    endRank b = zero-≤
    endRank c = ≤-refl

  -- Every abstract state in either layer has a concrete representative.
  bothTotal : SplitSurjectiveOb (StraightImplementation.abstractLeg upper) ×
              SplitSurjectiveOb (StraightImplementation.abstractLeg lower)
  -- Each layer pairs the state with itself.
  bothTotal = (λ x → x , refl) , (λ x → x , refl)

  -- Upper requests can be met exactly.
  upperPrefix : WeakRealizability upper
  -- Use the requested run with an empty suffix.
  upperPrefix x {y} h = y , h , ≤-refl , tt* , isProp≤ _ _

  -- Always finish at c, even for the transition a → b.
  lowerPrefix : WeakRealizability lower
  -- Always finish at c, including when the request ends at b.
  lowerPrefix x {y} h = c , (heightBound x , endRank x) , heightBound y , tt* , isProp≤ _ _

  -- The lower layer can overshoot b to c. No suffix from c reaches
  -- either upper observation, even if every suffix counts as simple.
  upperNotObservable : (simple : Test M) → Observability upper simple → ⊥
  -- Continue from b to c. Neither visible state remains reachable.
  upperNotObservable simple observe with observe (b , tt) {c} ≤-sucℕ
  ... | (a , _) , _ , s , _ = ¬-<-zero s
  ... | (b , _) , _ , s , _ = <-irrefl s
  ... | (c , ()) , _

  -- Even allowing unlimited extra work cannot realize a → b in the straight composite.
  compositeFails : WeakRealizability (upper I⋆ lower) → ⊥
  -- Request a → b. A joint endpoint would need to be visible,
  -- at least b in height and at least a in the second ranking.
  compositeFails pc with pc (((a , tt) , a) , refl) {b , tt} zero-≤
  ... | (((z , oz) , y) , p) , ((_ , (_ , r)) , _) , k , _ =
    impossible z oz k (subst (λ w → 1 ≤ rank w) (sym p) r)
    where
    -- No position satisfies all three conditions.
    impossible : (w : Point) → visible w → 1 ≤ height w → 1 ≤ rank w → ⊥
    -- Position a falls short, b is forbidden below, and c is invisible above.
    impossible a _ h _ = ¬-<-zero h
    impossible b _ _ h = ¬-<-zero h
    impossible c () _ _
