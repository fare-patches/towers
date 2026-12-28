{-
  After a call the machine goes idle, forgetting the bit it returned.
  Our observer remembers it. During the next call the specification
  has already chosen the new bit, while the machine can still return
  either value. We can defer observation until the reply arrives.

  The same concrete idle state thus has two meanings, both reachable
  from the same start. The prediction has been discharged in each
  case. Requiring the machine to determine the whole bridge state
  would rule out this implementation.
-}
module Towers.Examples.RememberedReply where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; false; true; isSetBool; false≢true)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Maybe using (Maybe; just; nothing; just-inj; isOfHLevelMaybe)
open import Cubical.Data.Unit using (Unit; tt; tt*; isSetUnit)
open import Cubical.Data.List using ([]; _∷_; length)
open import Cubical.Data.Graph.Base using (Node; Edge; GraphHom; _$g_; _<$g>_)
open import Cubical.Data.Graph.Path as G using (pnil; pcons)
open import Cubical.Categories.Category using (_[_,_])
open import Cubical.Categories.Functor.Base using (Functor)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Bridge using (Bridge)
open import Towers.Appendix.CompCert using (Semantics)
open import Towers.Appendix.Refinement using (mapping; module WithHistory; Sound)
open import Towers.Straight.Observability using (Observability)
open import Towers.Straight.Return using (CrossingPointReachability)
open import Towers.Test using (Test; within; noSlack)
open import Cubical.Data.Nat.Order using (zero-≤; ≤-refl)
open Semantics

-- The concrete machine alternates calls and replies. A call emits
-- the event nothing. A reply emits just b for the bit b.
idle busy : Bool
idle = false
busy = true

machine : Semantics (Maybe Bool)
machine .graph .Node = Bool
machine .graph .Edge false false = ⊥
machine .graph .Edge false true = Unit
machine .graph .Edge true false = Bool
machine .graph .Edge true true = ⊥
machine .states = isSetBool
machine .steps false false = isProp→isSet isProp⊥
machine .steps false true = isSetUnit
machine .steps true false = isSetBool
machine .steps true true = isProp→isSet isProp⊥
machine .emit {false} {true} _ = nothing ∷ []
machine .emit {true} {false} b = just b ∷ []

module C = Semantics machine

-- Between calls remember the previous reply. Once the next call
-- begins, we have no further use for it.
history : Semantics (Maybe Bool)
history .graph .Node = Maybe Bool
history .graph .Edge (just _) nothing = Unit
history .graph .Edge nothing (just _) = Unit
history .graph .Edge _ _ = ⊥
history .states = isOfHLevelMaybe 0 isSetBool
history .steps (just _) nothing = isSetUnit
history .steps nothing (just _) = isSetUnit
history .steps (just _) (just _) = isProp→isSet isProp⊥
history .steps nothing nothing = isProp→isSet isProp⊥
history .emit {just _} {nothing} _ = nothing ∷ []
history .emit {nothing} {just b} _ = just b ∷ []

module H = Semantics history

erase : GraphHom H.graph C.graph
erase $g just _ = idle
erase $g nothing = busy
erase ._<$g>_ {just _} {nothing} _ = tt
erase ._<$g>_ {nothing} {just b} _ = b

-- In the specification, the bit at idle is the previous reply.
-- The bit while busy predicts the reply and must survive the return.
spec : Semantics (Maybe Bool)
spec .graph .Node = Bool × Bool
spec .graph .Edge (false , _) (true , _) = Unit
spec .graph .Edge (true , p) (false , b) = p ≡ b
spec .graph .Edge _ _ = ⊥
spec .states = isSet× isSetBool isSetBool
spec .steps (false , _) (true , _) = isSetUnit
spec .steps (true , _) (false , _) = isProp→isSet (isSetBool _ _)
spec .steps (false , _) (false , _) = isProp→isSet isProp⊥
spec .steps (true , _) (true , _) = isProp→isSet isProp⊥
spec .emit {false , _} {true , _} _ = nothing ∷ []
spec .emit {true , _} {false , b} _ = just b ∷ []

module A = Semantics spec

discharge : GraphHom A.graph H.graph
discharge $g (false , b) = just b
discharge $g (true , _) = nothing
discharge ._<$g>_ {false , _} {true , _} _ = tt
discharge ._<$g>_ {true , _} {false , _} _ = tt

onRuns : (X Y : Semantics (Maybe Bool)) → GraphHom (graph X) (graph Y) →
  Functor (runs X) (runs Y)
onRuns X Y F .Functor.F-ob = λ x → F $g x
onRuns X Y F .Functor.F-hom = G.map F
onRuns X Y F .Functor.F-id = refl
onRuns X Y F .Functor.F-seq = G.map++ F

-- The augmented machine itself serves as the abstract computation.
upper : Bridge A.runs H.runs
upper = converseSpan (mapping (onRuns spec history discharge))

module R = WithHistory history machine upper (λ b → idle , b) (onRuns history machine erase)

-- Read the actual reply forward. In reverse, the remembered reply
-- tells us the prediction to put back before the return.
remember : R.Past.StepLifts
remember (just b) {true} tt = nothing , pcons tt pnil , tt* , refl , refl
remember nothing {false} b = just b , pcons tt pnil , tt* , refl , refl

predict : R.P.StepLifts
predict = R.P.atEnd λ where
  {nothing} (false , b) tt → (busy , b) , pcons refl pnil , refl , refl
  {just b} (true , p) tt → (idle , b) , pcons tt pnil , refl , refl

-- In the middle of the call both predictions are possible.
unsettled : isProp (Bridge.Observations upper nothing) → ⊥
unsettled one = false≢true (cong (λ r → r .fst .snd)
  (one ((busy , false) , refl) ((busy , true) , refl)))

-- At idle, history determines the entire augmented state.
fixed : R.W.Fixed
fixed b ((false , a) , p) = Σ≡Prop (λ _ → H.states _ _) (λ i → idle , just-inj a b p i)
fixed b ((true , _) , p) = Cubical.Data.Empty.rec
  (subst (λ { nothing → Unit ; (just _) → ⊥ }) p tt)

budget : Test C.runs
budget = within {C = C.runs} (λ g → length (G.pathToList g)) 1

-- Either reply will do. The observer controlling this continuation
-- chooses false. If the caller has already received true we retain it.
reach : CrossingPointReachability R.W.bridge (R.projected budget)
reach {z = just r} _ _ = r , pnil , lift zero-≤
reach {z = nothing} _ _ = false , pcons tt pnil , lift ≤-refl

waiting : Observability R.bridge budget
waiting = R.wait remember predict fixed budget reach

-- Immediately after the call we are busy. Every safe point is idle.
noImmediate : Observability R.bridge (noSlack C.runs) → ⊥
noImmediate obs with obs false (pcons {x = busy} tt pnil)
... | _ , _ , _ , (p , _) , _ = false≢true p

-- Both projections preserve calls and the actual reply values.
sound : Sound spec machine R.bridge
sound = R.sound A.trace above below
  where
  above : Sound spec history upper
  above pnil = refl
  above {false , _} (pcons {x = true , _} _ f) = cong (nothing ∷_) (above f)
  above {true , _} (pcons {x = false , b} _ f) = cong (just b ∷_) (above f)

  below : Sound history machine (converseSpan (mapping (onRuns history machine erase)))
  below pnil = refl
  below {just _} (pcons {x = nothing} _ g) = cong (nothing ∷_) (below g)
  below {nothing} (pcons {x = just b} _ g) = cong (just b ∷_) (below g)

-- Both answers can follow the same initial state. They determine
-- different safe points over exactly the same concrete state.
reply : (b : Bool) → Bridge.B R.bridge [ false , b ]
reply b = pcons {x = busy , b} tt (pcons refl pnil)

distinct : isProp (Bridge.Observations R.bridge idle) → ⊥
distinct one = false≢true (cong fst (one (false , refl) (true , refl)))
