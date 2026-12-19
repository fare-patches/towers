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
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory
  using (FullInclusion; FullSubcategory)
import Cubical.Categories.Span as S
open import Towers.Implementation
open import Towers.Structural using (SplitTotal)
open import Towers.Counterexamples.Fixtures.Chain

module _ {ℓ} {A C : System {ℓ}} (I : Implementation A C) where
  open View I

  PrefixCompleteness : Type ℓ
  PrefixCompleteness = (x : O.ob) {z : Category.ob A}
    (h : A [ φ ⟅ x ⟆ , z ]) →
    Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ] Σ[ k ∈ A [ z , φ ⟅ y ⟆ ] ]
      Functor.F-hom φ f ≡ (h ⋆⟨ A ⟩ k)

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

upperPrefix : PrefixCompleteness upper
upperPrefix x {y} h = y , h , ≤-refl , isProp≤ _ _

-- Always finish at c, even for the request a → b.
lowerPrefix : PrefixCompleteness lower
lowerPrefix x {y} h = c , (end x , endRank x) , end y , isProp≤ _ _
  where
  end : (z : Point) → height z ≤ 2
  end a = zero-≤
  end b = ≤-sucℕ
  end c = ≤-refl
  endRank : (z : Point) → rank z ≤ 2
  endRank a = ≤-sucℕ
  endRank b = zero-≤
  endRank c = ≤-refl

compositeFails : PrefixCompleteness (upper I⋆ lower) → ⊥
compositeFails pc with pc (((a , tt) , a) , refl) {b , tt} zero-≤
... | (((z , oz) , y) , p) , ((_ , (_ , r)) , _) , k , _ =
  impossible z oz k (subst (λ w → 1 ≤ rank w) (sym p) r)
  where
  impossible : (w : Point) → visible w → 1 ≤ height w → 1 ≤ rank w → ⊥
  impossible a _ h _ = ¬-<-zero h
  impossible b _ _ h = ¬-<-zero h
  impossible c () _ _
