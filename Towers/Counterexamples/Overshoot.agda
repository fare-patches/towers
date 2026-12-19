{-
  Prefix completeness lets the caller specify a direction of progress.
  The requested effect h must be a prefix of the realized effect, but
  there need be no observable stopping point immediately after h.
  Even total layers can lose this guarantee under composition.
-}
module Towers.Counterexamples.Overshoot where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory
  using (FullInclusion; FullSubcategory)
import Cubical.Categories.Span as S
open import Towers.Implementation
open import Towers.Test
open import Towers.Completeness.Base using (PrefixCompleteness)
open import Towers.Observation.Base using (Observability)
open import Towers.Examples.PrefixCompleteness
open import Towers.Structural using (SplitTotal)
open import Towers.Counterexamples.Fixtures.Chain

module _ {ℓ} {A C : System {ℓ}} (I : Implementation A C) where
  open View I

  fromIdentity : (lag : Test A) → (∀ {x} → lag (Category.id A {x})) →
    StaggeredPrefixCompleteness I lag → PrefixCompleteness I
  fromIdentity lag simpleId liftRequest x h
    with liftRequest x (Category.id A) simpleId h
  ... | y , f , k , _ , square =
    y , f , k , sym (Category.⋆IdL A _) ∙ square

private
  top = FullSubcategory M visible
  upper : Implementation top M
  upper = S.span top 𝟙⟨ top ⟩ (FullInclusion M visible)

  -- Intersect the orders a < b < c and b < a < c. This leaves
  -- a → c and b → c as the only nonidentity transitions.
  rank : Point → ℕ
  rank a = 1
  rank b = 0
  rank c = 2

  bottom : System {ℓ-zero}
  bottom .Category.ob = Point
  bottom .Category.Hom[_,_] x y = (height x ≤ height y) × (rank x ≤ rank y)
  bottom .Category.id = ≤-refl , ≤-refl
  bottom .Category._⋆_ (f , g) (h , k) = ≤-trans f h , ≤-trans g k
  bottom .Category.⋆IdL _ = isProp× isProp≤ isProp≤ _ _
  bottom .Category.⋆IdR _ = isProp× isProp≤ isProp≤ _ _
  bottom .Category.⋆Assoc _ _ _ = isProp× isProp≤ isProp≤ _ _
  bottom .Category.isSetHom = isProp→isSet (isProp× isProp≤ isProp≤)

  lower : Implementation M bottom
  lower .S.Span.apex = bottom
  lower .S.Span.right = 𝟙⟨ bottom ⟩
  lower .S.Span.left .Functor.F-ob x = x
  lower .S.Span.left .Functor.F-hom = fst
  lower .S.Span.left .Functor.F-id = refl
  lower .S.Span.left .Functor.F-seq _ _ = refl

bothTotal : SplitTotal upper × SplitTotal lower
bothTotal = (λ x → x , refl) , (λ x → x , refl)

private
  end : (z : Point) → height z ≤ 2
  end a = zero-≤
  end b = ≤-sucℕ
  end c = ≤-refl
  endRank : (z : Point) → rank z ≤ 2
  endRank a = ≤-sucℕ
  endRank b = zero-≤
  endRank c = ≤-refl

upperPrefix : PrefixCompleteness upper
upperPrefix x {y} h = y , h , ≤-refl , isProp≤ _ _

-- Always finish at c, even for the request a → b.
lowerPrefix : PrefixCompleteness lower
lowerPrefix x {y} h = c , (end x , endRank x) , end y , isProp≤ _ _

-- The lower layer can overshoot b to c. No suffix from c reaches
-- either upper observation, even if every suffix counts as simple.
upperNotObservable : (simple : Test M) → Observability upper simple → ⊥
upperNotObservable simple observe with observe (b , tt) {c} ≤-sucℕ
... | (a , _) , _ , s , _ = ¬-<-zero s
... | (b , _) , _ , s , _ = <-irrefl s
... | (c , ()) , _

compositeFails : PrefixCompleteness (upper I⋆ lower) → ⊥
compositeFails pc with pc (((a , tt) , a) , refl) {b , tt} zero-≤
... | (((z , oz) , y) , p) , ((_ , (_ , r)) , _) , k , _ =
  impossible z oz k (subst (λ w → 1 ≤ rank w) (sym p) r)
  where
  impossible : (w : Point) → visible w → 1 ≤ height w → 1 ≤ rank w → ⊥
  impossible a _ h _ = ¬-<-zero h
  impossible b _ _ h = ¬-<-zero h
  impossible c () _ _

private
  -- Both a → b and b → c are allowed, but a → c is too long.
  oneTick : Test M
  oneTick {x} {y} _ = height y ≤ suc (height x)

  upperStaggered : StaggeredPrefixCompleteness upper (λ _ → Unit)
  upperStaggered (a , _) {z = z} e _ h =
    z , zero-≤ , ≤-refl , tt , isProp≤ _ _
  upperStaggered (b , _) {z = a , _} e _ h =
    (b , tt) , ≤-refl , zero-≤ , tt , isProp≤ _ _
  upperStaggered (b , _) {z = b , _} e _ h =
    (b , tt) , ≤-refl , ≤-refl , tt , isProp≤ _ _
  upperStaggered (b , _) {z = c , ()} e _ h
  upperStaggered (c , ()) e _ h

  -- A request ending at a can keep the old lag. Otherwise c is
  -- within one tick of the requested endpoint.
  lowerStaggered : StaggeredPrefixCompleteness lower oneTick
  lowerStaggered x {z = a} e se h =
    x , (≤-refl , ≤-refl) , zero-≤ , ≤-trans se (suc-≤-suc h) , isProp≤ _ _
  lowerStaggered x {z = b} e se h =
    c , (end x , endRank x) , ≤-sucℕ , ≤-refl , isProp≤ _ _
  lowerStaggered x {z = c} e se h =
    c , (end x , endRank x) , ≤-refl , ≤-sucℕ , isProp≤ _ _

  composite = restrictedStaggered upper lower oneTick

staggeredSucceeds : StaggeredPrefixCompleteness composite (λ _ → Unit)
staggeredSucceeds = staggeredPrefixCompose upper lower oneTick
  (λ _ → Unit) upperStaggered lowerStaggered

compositeSucceeds : PrefixCompleteness composite
compositeSucceeds = fromIdentity composite (λ _ → Unit) tt staggeredSucceeds

-- The very request that failed for the path pullback now ends
-- with the upper layer at b and the lower layer at c.
private
  request = compositeSucceeds ((((a , tt) , a) , ≤-refl) , ≤-sucℕ)
    {b , tt} zero-≤

  endpoint : request .fst .fst .fst ≡ ((b , tt) , c)
  endpoint = refl

-- Reverse the bottom fork. Having already gone from c to a prevents
-- honoring the request c → b, even with unrestricted overshoot.
identityFails : StaggeredPrefixCompleteness (idImpl (bottom ^op))
  (λ _ → Unit) → ⊥
identityFails pc with pc a {c} {b} (end a , endRank a) tt (end b , endRank b)
... | a , _ , (_ , r) , _ = ¬-<-zero r
... | b , (p , _) , _ = ¬-<-zero p
... | c , (p , _) , _ = ¬-<-zero (≤-trans ≤-sucℕ p)
