{-
  Both layers are observable. Their composite cannot regain observability
  because the lower layer cannot lift the return transition.
-}
module Towers.Counterexamples.MissingLift where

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
open import Towers.Implementation
open import Towers.Observation.Base using (Observability)
import Cubical.Categories.Span as S

-- The preorder on two objects induced by implication between their labels.
preorder : (P : Bool → Type₀) → ((b : Bool) → isProp (P b)) →
  Category ℓ-zero ℓ-zero
preorder P prop .Category.ob = Bool
preorder P prop .Category.Hom[_,_] x y = P x → P y
preorder P prop .Category.id x = x
preorder P prop .Category._⋆_ f g x = g (f x)
preorder P prop .Category.⋆IdL _ = refl
preorder P prop .Category.⋆IdR _ = refl
preorder P prop .Category.⋆Assoc _ _ _ = refl
preorder P prop .Category.isSetHom {y = y} = isProp→isSet (isPropΠ λ _ → prop y)

Label : Bool → Type₀
Label false = ⊥
Label true = Unit

labelProp : (b : Bool) → isProp (Label b)
labelProp false = isProp⊥
labelProp true = isPropUnit

-- Bottom permits false → true. Middle also permits the return to false.
Bottom = preorder Label labelProp
Middle = preorder (λ _ → Unit) (λ _ → isPropUnit)

Visible : Bool → Type₀
Visible false = Unit
Visible true = ⊥

lower : Implementation Middle Bottom
lower .S.Span.apex = Bottom
lower .S.Span.right = 𝟙⟨ _ ⟩
lower .S.Span.left .Functor.F-ob x = x
lower .S.Span.left .Functor.F-hom _ _ = tt
lower .S.Span.left .Functor.F-id = refl
lower .S.Span.left .Functor.F-seq _ _ = refl

upper : Implementation Middle Middle
upper = S.span (FullSubcategory Middle Visible)
  (FullInclusion _ _) (FullInclusion _ _)

module VC = View (upper I⋆ lower)

lowerObservable : Observability lower (λ _ → Unit)
lowerObservable x {y} f = y , f , (λ x → x) , tt , refl

upperObservable : Observability upper (λ _ → Unit)
upperObservable x f = (false , tt) , (λ _ → tt) , (λ _ → tt) , tt , refl

-- The same upper layer cannot recover if the suffix must stay put.
-- In this preorder every endomorphism is the identity.
upperFailsStay : Observability upper (λ {x} {y} _ → x ≡ y) → ⊥
upperFailsStay obs with obs (false , tt) {true} (λ _ → tt)
... | (z , oz) , _ , _ , p , _ = subst Visible (sym p) oz

start : VC.O.ob
start = ((false , tt) , false) , refl

invisible : VC.ObservationWitness true → ⊥
invisible ((((z , oz) , y) , p) , q) = subst Visible (p ∙ q) oz

compositeFails : Observability (upper I⋆ lower) (λ _ → Unit) → ⊥
compositeFails obs with obs start {true} (λ _ → tt)
... | ((_ , false) , _) , _ , finish , _ = finish tt
... | ((x , true) , p) , _ = invisible (((x , true) , p) , refl)
