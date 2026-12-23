{-
  Both layers are observable. Their composite cannot regain observability
  because the lower layer cannot lift the return transition.
-}
module Towers.Examples.Fixtures.Return where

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
  -- A run from x to y carries evidence for P x to evidence for P y.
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

-- This choice makes setting the flag possible and clearing it impossible.
Label : Bool → Type₀
Label false = ⊥
Label true = Unit

private
  -- At either bit there is at most one proof of its label.
  labelProp : (b : Bool) → isProp (Label b)
  -- The false case is empty and the true case has one inhabitant.
  labelProp false = isProp⊥
  labelProp true = isPropUnit

  -- Bottom permits false → true. Middle also permits the return to false.

Bottom = preorder Label labelProp
Middle = preorder (λ _ → Unit) (λ _ → isPropUnit)

-- Only the clear flag is visible above.
Visible : Bool → Type₀
Visible false = Unit
Visible true = ⊥

-- Keep the concrete flag. Forget the restriction on clearing it.
lower : StraightImplementation Middle Bottom
lower .S.Span.apex = Bottom
lower .S.Span.right = 𝟙⟨ _ ⟩
lower .S.Span.left .Functor.F-ob x = x
lower .S.Span.left .Functor.F-hom _ _ = tt
lower .S.Span.left .Functor.F-id = refl
lower .S.Span.left .Functor.F-seq _ _ = refl

-- The upper bridge contains just the clear state.
upper : StraightImplementation Middle Middle
upper = S.span (FullSubcategory Middle Visible)
  (FullInclusion _ _) (FullInclusion _ _)

private
  module VC = StraightImplementation (upper I⋆ lower)

-- Both layers initially agree that the flag is clear.
start : VC.B.ob
start = ((false , tt) , false) , refl

-- The set state has no representative in the composite.
invisible : VC.Observations true → ⊥
-- Transport visibility through both endpoint identifications.
invisible ((((z , oz) , y) , p) , q) = subst Visible (p ∙ q) oz
