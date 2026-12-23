{-
  Two observable layers can lose observability under straight
  composition. The concrete computation can set a flag but cannot
  clear it. The intermediate computation can do both. The upper
  layer can report a result only when the flag is clear.

  Once the flag is set, the upper layer needs to clear it to
  observe. Straight composition would require clearing it below
  as well. The skew bridge records the change as observation
  slack and lets the concrete flag remain set.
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

-- The lower layer reports the current flag immediately.
lowerObservable : Observability lower (λ _ → Unit)
-- Use the concrete run itself as the bridge run.
lowerObservable x {y} f = y , f , (λ x → x) , tt , refl

-- The upper layer can always recover by clearing the intermediate flag.
upperObservable : Observability upper (λ _ → Unit)
-- Return to false, the sole upper safe point.
upperObservable x f = (false , tt) , (λ _ → tt) , (λ _ → tt) , tt , refl

-- The same upper layer cannot recover if the suffix must stay put.
-- In this preorder every endomorphism is the identity.
upperFailsStay : Observability upper (λ {x} {y} _ → x ≡ y) → ⊥
-- Stop at true. Returning to false changes the flag.
upperFailsStay obs with obs (false , tt) {true} (λ _ → tt)
... | (z , oz) , _ , _ , p , _ = subst Visible (sym p) oz

-- Straight composition loses observability even with unrestricted slack.
compositeFails : Observability (upper I⋆ lower) (λ _ → Unit) → ⊥
-- Set the flag. No concrete continuation can clear it again.
compositeFails obs with obs start {true} (λ _ → tt)
... | ((_ , false) , _) , _ , finish , _ = finish tt
... | ((x , true) , p) , _ = invisible (((x , true) , p) , refl)

-- The same two observation procedures suffice when the upper
-- continuation can be recorded in the composite observation point.
private
  module K = Stack (fromStraight upper) (fromStraight lower) (λ _ → Unit) (λ _ → Unit)

-- The skew stack still observes the run.
skewSucceeds : Skew.Observability K.stack (λ _ → Unit)
-- Store the clearance as intermediate slack instead of executing it below.
skewSucceeds = K.observabilityCompose {λ _ → Unit} upperObservable lowerObservable

-- Both legs of upper are the same full inclusion. Starting at false,
-- either side can visit true and return to false before reporting.
-- Even with no visible effects, simulation needs a pair at true.
open import Towers.Appendix.Simulation using (Simulation)
open import Towers.Straight.Interpretability using (WeakInterpretability)
open import Cubical.Data.Empty using (isProp⊥)
import Cubical.HITs.PropositionalTruncation as PT

-- Every run between upper safe points has an explanation.
upperWeak : WeakInterpretability upper
-- Full inclusion keeps the run itself.
upperWeak x y f = PT.∣ f , refl ∣₁

-- The simulation game may demand a destination outside those safe points.
upperCannotSimulate : Simulation upper (λ _ → tt) (λ _ → tt) → ⊥
-- Request true. The required pairing would make true visible.
upperCannotSimulate match = PT.rec isProp⊥
  (λ { ((x , visible) , p , _) → subst Visible p visible })
  (match (false , tt) {true} (λ _ → tt))

-- The two computations can even be identical, with different rules
-- for when we hand over control. A flag can be set and cleared.
-- We resume with it clear and report with it set. Neither crossing
-- can serve both purposes. The identity relation still relates
-- every state to itself and is a bisimulation.
module Alternating where
  open import Towers.Straight.Base using (idImpl)
  open import Towers.Appendix.Simulation using (Bisimulation)
  open import Cubical.Data.Bool using (true≢false)
  open Skew.SkewImplementation

  -- Use the identity bridge with different departure and return states.
  layer : Skew.SkewImplementation Middle Middle
  layer .bridgeSpan = idImpl Middle
  layer .ObservationPoint = Unit
  layer .RealizationPoint = Unit
  layer .observeAt _ = true
  layer .realizeAt _ = false

  -- No point serves both purposes.
  disjoint : (o : Unit) (r : Unit) → observeAt layer o ≡ realizeAt layer r → ⊥
  -- A shared point would identify the two flag values.
  disjoint _ _ = true≢false

  -- Every concrete prefix can be reported.
  report : Skew.Observability layer (λ _ → Unit)
  -- Finish by setting the flag.
  report _ f = tt , (λ _ → tt) , (λ _ → tt) , tt , refl

  -- Every abstract prefix can be realized.
  resume : Skew.Realizability layer (λ _ → Unit)
  -- Finish by clearing the flag.
  resume _ f = tt , (λ _ → tt) , (λ _ → tt) , tt , refl

  -- With all states available for pairing, matching works both ways.
  identical : Bisimulation (bridgeSpan layer) (λ _ → tt) (λ _ → tt)
  -- Reply with the same run and its endpoint in either direction.
  identical .fst x {z} f = PT.∣ z , refl , f , refl ∣₁
  identical .snd x {z} f = PT.∣ z , refl , f , refl ∣₁

  -- The resumption relation alone cannot match setting the flag.
  cannotStayInR : Simulation (Skew.realize layer) (λ _ → tt) (λ _ → tt) → ⊥
  -- Set the flag. The only realization point still says false.
  cannotStayInR match = PT.rec isProp⊥ (λ { (_ , p , _) → true≢false (sym p) })
    (match tt {true} (λ _ → tt))

  -- The observation relation alone cannot match clearing the flag.
  cannotStayInO : Simulation (Skew.observe layer) (λ _ → tt) (λ _ → tt) → ⊥
  -- Clear the flag. The only observation point still says true.
  cannotStayInO match = PT.rec isProp⊥ (λ { (_ , p , _) → true≢false p })
    (match tt {false} (λ _ → tt))
