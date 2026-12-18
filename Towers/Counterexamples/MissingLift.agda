{-
  Both layers are observable. Their composite cannot regain observability
  because the lower layer cannot lift the return transition.
-}
module Towers.Counterexamples.MissingLift where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Sigma
open import Towers.Implementation using (_I⋆_)
open import Towers.Observation.Base using (Observability)
open import Towers.Counterexamples.Fixtures.Return

lowerObservable : Observability lower (λ _ → Unit)
lowerObservable x {y} f = y , f , (λ x → x) , tt , refl

upperObservable : Observability upper (λ _ → Unit)
upperObservable x f = (false , tt) , (λ _ → tt) , (λ _ → tt) , tt , refl

-- The same upper layer cannot recover if the suffix must stay put.
-- In this preorder every endomorphism is the identity.
upperFailsStay : Observability upper (λ {x} {y} _ → x ≡ y) → ⊥
upperFailsStay obs with obs (false , tt) {true} (λ _ → tt)
... | (z , oz) , _ , _ , p , _ = subst Visible (sym p) oz

compositeFails : Observability (upper I⋆ lower) (λ _ → Unit) → ⊥
compositeFails obs with obs start {true} (λ _ → tt)
... | ((_ , false) , _) , _ , finish , _ = finish tt
... | ((x , true) , p) , _ = invisible (((x , true) , p) , refl)
