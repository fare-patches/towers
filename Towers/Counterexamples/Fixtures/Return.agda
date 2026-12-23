{-
  Both layers are observable. Their composite cannot regain observability
  because the lower layer cannot lift the return transition.
-}
module Towers.Counterexamples.Fixtures.Return where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory
  using (FullInclusion; FullSubcategory)
open import Towers.Straight.Base
import Cubical.Categories.Span as S

-- The preorder on two objects induced by implication between their labels.
private
  preorder : (P : Bool → Type₀) → ((b : Bool) → isProp (P b)) →
    Category ℓ-zero ℓ-zero
  preorder P prop .Category.ob = Bool
  preorder P prop .Category.Hom[_,_] x y = P x → P y
  preorder P prop .Category.id x = x
  preorder P prop .Category._⋆_ f g x = g (f x)
  preorder P prop .Category.⋆IdL _ = refl
  preorder P prop .Category.⋆IdR _ = refl
  preorder P prop .Category.⋆Assoc _ _ _ = refl
  preorder P prop .Category.isSetHom {y = y} =
    isProp→isSet (isPropΠ λ _ → prop y)

Label : Bool → Type₀
Label false = ⊥
Label true = Unit

private
  labelProp : (b : Bool) → isProp (Label b)
  labelProp false = isProp⊥
  labelProp true = isPropUnit

  -- Bottom permits false → true. Middle also permits the return to false.

Bottom = preorder Label labelProp
Middle = preorder (λ _ → Unit) (λ _ → isPropUnit)

Visible : Bool → Type₀
Visible false = Unit
Visible true = ⊥

lower : StraightImplementation Middle Bottom
lower .S.Span.apex = Bottom
lower .S.Span.right = 𝟙⟨ _ ⟩
lower .S.Span.left .Functor.F-ob x = x
lower .S.Span.left .Functor.F-hom _ _ = tt
lower .S.Span.left .Functor.F-id = refl
lower .S.Span.left .Functor.F-seq _ _ = refl

upper : StraightImplementation Middle Middle
upper = S.span (FullSubcategory Middle Visible)
  (FullInclusion _ _) (FullInclusion _ _)

private
  module VC = StraightImplementation (upper I⋆ lower)

start : VC.B.ob
start = ((false , tt) , false) , refl

invisible : VC.Observations true → ⊥
invisible ((((z , oz) , y) , p) , q) = subst Visible (p ∙ q) oz
