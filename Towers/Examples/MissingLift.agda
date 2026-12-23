{-
  Both layers are observable. The machine can set a flag but cannot
  clear it. The middle computation can do both, and the upper layer
  can observe only when the flag is clear.

  After the machine sets the flag, the upper layer clears it to
  observe. Straight composition would require the machine to clear
  it too. The skew bridge records the clearing as observation slack
  and lets the machine keep its flag set.
-}
module Towers.Examples.MissingLift where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Sigma
open import Towers.Straight.Base using (_I⋆_)
open import Towers.Straight.Observability using (Observability)
open import Towers.Examples.Fixtures.Return

import Towers.Skew.Base as Skew
open import Towers.Straight.AsSkew using (fromStraight)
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
  module K = Stack (fromStraight upper) (fromStraight lower) (λ _ → Unit) (λ _ → Unit)

skewSucceeds : Skew.Observability K.stack (λ _ → Unit)
skewSucceeds = K.observabilityCompose {λ _ → Unit} upperObservable lowerObservable

-- Both legs of upper are the same full inclusion. Starting at false,
-- either side can visit true and return to false before reporting.
-- Even with no visible effects, simulation needs a pair at true.
open import Towers.Appendix.Simulation using (Simulation)
open import Towers.Straight.Interpretability using (WeakInterpretability)
open import Cubical.Data.Empty using (isProp⊥)
import Cubical.HITs.PropositionalTruncation as PT

upperWeak : WeakInterpretability upper
upperWeak x y f = PT.∣ f , refl ∣₁

upperCannotSimulate : Simulation upper (λ _ → tt) (λ _ → tt) → ⊥
upperCannotSimulate match = PT.rec isProp⊥
  (λ { ((x , visible) , p , _) → subst Visible p visible })
  (match (false , tt) {true} (λ _ → tt))

-- A program and machine can even be identical, with different rules
-- for when we hand over control. A flag can be set and cleared.
-- We resume with it clear and report with it set. Neither crossing
-- can serve both purposes. The identity relation still relates
-- every state to itself and is a bisimulation.
module Alternating where
  open import Towers.Straight.Base using (idImpl)
  open import Towers.Appendix.Simulation using (Bisimulation)
  open import Cubical.Data.Bool using (true≢false)
  open Skew.SkewImplementation

  layer : Skew.SkewImplementation Middle Middle
  layer .bridgeSpan = idImpl Middle
  layer .ObservationPoint = Unit
  layer .RealizationPoint = Unit
  layer .observeAt _ = true
  layer .realizeAt _ = false

  disjoint : (o : Unit) (r : Unit) → observeAt layer o ≡ realizeAt layer r → ⊥
  disjoint _ _ = true≢false

  report : Skew.Observability layer (λ _ → Unit)
  report _ f = tt , (λ _ → tt) , (λ _ → tt) , tt , refl

  resume : Skew.Realizability layer (λ _ → Unit)
  resume _ f = tt , (λ _ → tt) , (λ _ → tt) , tt , refl

  identical : Bisimulation (bridgeSpan layer) (λ _ → tt) (λ _ → tt)
  identical .fst x {z} f = PT.∣ z , refl , f , refl ∣₁
  identical .snd x {z} f = PT.∣ z , refl , f , refl ∣₁

  -- The resumption relation alone cannot match setting the flag.
  -- The observation relation alone cannot match clearing it.
  cannotStayInR : Simulation (Skew.realize layer) (λ _ → tt) (λ _ → tt) → ⊥
  cannotStayInR match = PT.rec isProp⊥ (λ { (_ , p , _) → true≢false (sym p) })
    (match tt {true} (λ _ → tt))

  cannotStayInO : Simulation (Skew.observe layer) (λ _ → tt) (λ _ → tt) → ⊥
  cannotStayInO match = PT.rec isProp⊥ (λ { (_ , p , _) → true≢false p })
    (match tt {false} (λ _ → tt))
