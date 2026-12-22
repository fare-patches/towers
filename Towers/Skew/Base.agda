{-
  An optimizing compiler may fuse the end of one source statement
  with the beginning of the next. To observe the state between them,
  an interpreter can finish the first statement. To resume on the
  machine, it may have to start the second. See Towers.Skew.

  We designate two kinds of crossing point (see Towers.Crossability).
  A bridge state may serve for observation, realization, both or neither.
  A run in B from R to O tells us what the machine did and what it
  meant for the program. A run from O to R tells us how the machine
  carried out a request made by the program.
-}
module Towers.Skew.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.Categories.Span.Map using (module InducedSpan)
open import Towers.Implementation
import Towers.Return as Return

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
  -- So O and R inherit all runs between their points directly from B.
  -- Both inclusions are fully faithful by construction. Coherence
  -- alone would allow an observation protocol to accept only runs
  -- with a change log, or to distinguish several audits of one run.
  -- Studying such protocols would call for separate transitions in O.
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

  Observability = Observe.Returnability
  Realizability = Realize.Returnability
