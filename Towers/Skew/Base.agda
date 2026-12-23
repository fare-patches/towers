{-
  Skew implementations generalize simple implementations.

  In a simple implementation, the two computations synchronize at
  safe points where the same correspondence serves both directions.
  A skew implementation allows two coherent relations, one for
  observation and one for realization. Each allows forward-only
  computational slack. The two computations may never synchronize,
  yet still recognizably implement the same computation.

  We ensure coherence by deriving both relations from a common
  bridge B. We distinguish two kinds of crossing point in B
  (see Towers.Crossability). A bridge state may serve for
  observation (O), realization (R), both or neither.

  A run in B from R to O is a roundtrip from the abstract
  computation A through the concrete computation C and back.
  A run in B from O to R is a roundtrip from C through A and back.
-}
module Towers.Skew.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.Categories.Span.Map using (module InducedSpan)
open import Towers.Implementation
import Towers.Return as Return
open import Towers.Crossability using (TotalCrossability)

record SkewImplementation {ℓ} (A C : Computation {ℓ}) : Type (ℓ-suc ℓ) where
  no-eta-equality
  field
    bridgeSpan : Implementation A C
  open Implementation bridgeSpan public

  -- Two crossing points may name the same bridge state and carry
  -- different evidence that the work fits the allowed budget.
  field
    RealizationPoint ObservationPoint : Type ℓ
    realizeAt : RealizationPoint → B.ob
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
    open InducedSpan bridgeSpan realizeAt public
    open Category induced public
    open Implementation inducedSpan public

  module O where
    open InducedSpan bridgeSpan observeAt public
    open Category induced public
    open Implementation inducedSpan public

  R = R.induced
  O = O.induced

  -- Both inclusions above preserve the abstract and concrete legs.
  -- For a journey starting on the machine, exchange the legs of O.
  realize = R.inducedSpan
  observe = converseSpan O.inducedSpan

open SkewImplementation public using (realize; observe)

-- Every state of a simple bridge serves both purposes.
fromSimple : ∀ {ℓ} {A C : Computation {ℓ}} → Implementation A C → SkewImplementation A C
fromSimple I .SkewImplementation.bridgeSpan = I
fromSimple I .SkewImplementation.RealizationPoint = Implementation.B.ob I
fromSimple I .SkewImplementation.ObservationPoint = Implementation.B.ob I
fromSimple I .SkewImplementation.realizeAt x = x
fromSimple I .SkewImplementation.observeAt x = x

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I
  module Observe = Return.Between bridgeSpan realizeAt observeAt
  module Realize = Return.Between (converseSpan bridgeSpan) observeAt realizeAt

  -- These searches start anywhere. The two roundtrips below
  -- start at a specified crossing and must account for the run.
  TotalObservation = TotalCrossability (SkewImplementation.observe I)
  TotalRealization = TotalCrossability (SkewImplementation.realize I)

  -- Observability: given a concrete computation that was running autonomously,
  -- we can stop it (virtually as a thought experiment, or actually via a reflective API)
  -- after a simple enough transition, we can retrieve an abstract computation point
  Observability = Observe.Returnability

  -- Realizability: given an abstract computation that was running autonomously,
  -- we can stop it (virtually as a thought experiment, or actually via a reflective API)
  -- after a simple enough abstract transition, we can cross into the concrete computation,
  -- and reinterpret
  -- TODO: in practice we often only want RealizationPointReachability without realizability:
  -- the concrete computation only implements disconnected "islands" of the abstract semantics,
  -- and can represent enough states to be useful, but without transitions between those islands.
  Realizability = Realize.Returnability
