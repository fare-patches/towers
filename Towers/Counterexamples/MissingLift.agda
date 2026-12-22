{-
  Both layers are observable. The machine can set a flag but cannot
  clear it. The middle computation can do both, and the upper layer
  can observe only when the flag is clear.

  After the machine sets the flag, the upper layer clears it to
  observe. Regular composition would require the machine to clear
  it too. The skew bridge records the clearing as observation slack
  and lets the machine keep its flag set.
-}
module Towers.Counterexamples.MissingLift where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Sigma
open import Towers.Implementation using (_I⋆_)
open import Towers.Observability using (Observability)
open import Towers.Counterexamples.Fixtures.Return

import Towers.Skew.Base as Skew
open import Towers.Skew.Crossings using (aligned)
open import Towers.Skew.Composition using (module Stack)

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

-- The same two observation procedures suffice when the upper
-- continuation can be recorded in the composite observation point.
private
  module K = Stack (aligned upper) (aligned lower) (λ _ → Unit) (λ _ → Unit)

skewSucceeds : Skew.Observability K.stack (λ _ → Unit)
skewSucceeds = K.observabilityCompose {λ _ → Unit} upperObservable lowerObservable
