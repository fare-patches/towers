{-
  Skew implementations generalize straight implementations
  by allowing observation and realization at different points.

  In a straight implementation, the two computations synchronize
  at safe points where the same correspondence serves both
  directions. In a skew implementation, the two computations
  may never synchronize, yet still recognizably implement
  the same computation.

  We specify which states of the bridge B serve as observation
  points (O) and which as realization points (R).
  A bridge state may serve either role, both or neither.
  Both crossings allow forward-only computational slack.
  Deriving both relations from B ensures their coherence.

  A run in B from R to O can be seen as a roundtrip from the
  abstract computation A through the concrete computation C and back.
  A run in B from O to R can likewise be seen as a roundtrip
  from C through A and back.
-}
module Towers.Skew.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.Categories.Span.Map using (module InducedSpan)
open import Towers.Bridge
open import Towers.Test using (Test)
import Towers.Return as Return

record SkewImplementation {ℓ} (A C : Computation {ℓ}) : Type (ℓ-suc ℓ) where
  no-eta-equality
  field
    -- All crossings use the same correspondence between A and C.
    bridge : Bridge A C
  open Bridge bridge public

  -- Two crossing points may name the same bridge state and carry
  -- different evidence that the work fits the allowed budget.
  field
    RealizationPoint ObservationPoint : Type ℓ
    -- Where a concrete run may start.
    realizeAt : RealizationPoint → B.ob
    -- Where we may report the result of a concrete run.
    observeAt : ObservationPoint → B.ob

  -- Why give only the crossing points of O → B ← R? Observability,
  -- realizability and interpretability all ask about runs in B
  -- between specified points. Even if we started with arbitrary
  -- maps of spans, keeping just their object maps would leave the
  -- same points and the same bridge runs to consider.
  --
  -- InducedSpan gives O and R the very same transitions as B between
  -- their points. Both inclusions act as the identity on transitions,
  -- so they are fully faithful. The abstract and concrete projections
  -- agree by definition, with no transport required.
  --
  -- Coherence alone would allow an observation protocol to accept
  -- only runs with a change log, or to distinguish several audits
  -- of one run. That would call for separate transitions in O.
  module R where
    open InducedSpan bridge realizeAt public
    open Category induced public
    open Bridge inducedSpan public

  module O where
    open InducedSpan bridge observeAt public
    open Category induced public
    open Bridge inducedSpan public

  R = R.induced
  O = O.induced

  -- Both inclusions above preserve the abstract and concrete legs.
  -- For a journey starting on the machine, exchange the legs of O.
  realize = R.inducedSpan
  observe = converseSpan O.inducedSpan

open SkewImplementation public using (realize; observe)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I
  -- To observe, A is Home. To realize, C is Home.
  module Observe = Return.Between bridge realizeAt observeAt
  module Realize = Return.Between (converseSpan bridge) observeAt realizeAt

  -- The bridge records how the computations correspond. The crossing
  -- points specify where this interface lets us switch. For a fixed
  -- implementation, the caller can vary the test on the extra work
  -- allowed to reach a crossing point without changing either.
  -- See Towers.Skew.Composition for how a test on the intermediate
  -- computation becomes part of the composite interface.

  -- To start a fresh machine, the caller need never have observed one.
  -- RealizationReachabilityFrom I initial S applies after any abstract
  -- run from a state satisfying initial. An interpreter can then reach
  -- a point where the JIT can take over within slack S.
  RealizationReachabilityFrom = Realize.ReachabilityFrom
  -- Likewise, we may inspect a machine started by somebody else.
  ObservationReachabilityFrom = Observe.ReachabilityFrom

  -- More generally P may test the whole run, e.g. whether the
  -- interpreter has reached a loop header. S still tests only slack.
  RealizationReachabilityFor = Realize.ReachabilityFor
  ObservationReachabilityFor = Observe.ReachabilityFor

  -- When switching back, we already know the previous crossing point.
  -- Observation starts at a realization point and vice versa.
  ObservationReachability = Observe.CrossingPointReachability
  RealizationReachability = Realize.CrossingPointReachability

  -- Observability also supplies a bridge run from the realization
  -- point where the machine started. Its abstract transition tells
  -- us what the machine accomplished up to the observation point.
  Observability = Observe.Returnability

  -- Realizability also supplies a bridge run from the observation
  -- point where the abstract computation started. Its concrete
  -- transition accounts for the whole run up to the realization
  -- point, including the work we did before switching sides.
  Realizability = Realize.Returnability

  module _ {S : Test C} where
    -- Observability guarantees a reachable observation point.
    observability→observationReachability :
      Observability S → ObservationReachability S
    -- Keep the concrete continuation and forget the bridge run.
    observability→observationReachability = Observe.returnability→crossingPointReachability {S}

  module _ {S : Test A} where
    -- Realizability guarantees a reachable realization point.
    realizability→realizationReachability :
      Realizability S → RealizationReachability S
    -- Keep the abstract continuation and forget the bridge run.
    realizability→realizationReachability = Realize.returnability→crossingPointReachability {S}
