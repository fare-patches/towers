{-
  How can we pause a machine, inspect the source computation and
  resume when adjacent implementations have different safe points?
  We can bridge the gap by advancing the middle computation.

  Consider three computations and two implementations.
  The upper layer implements source statements A in bytecode M.
  The lower layer implements that bytecode M in machine code C.

  Suppose the source says x := x + 1 followed by y := x + 2.
  The first statement ends with STORE x and the second starts
  with LOAD x. The upper layer exposes the source state between
  those instructions. The lower layer compiles them into one
  block with safe points only at its entry and exit.

  Observe. Pause the machine at block entry. The lower layer
  recovers the bytecode state just before STORE x. Execute STORE x
  in the bytecode interpreter. Now the upper layer can report the
  source state between statements, with x updated and y unchanged.

  Resume. The upper layer realizes that source state as a bytecode
  state just before LOAD x. Execute LOAD x in the interpreter.
  Now the lower layer can install the resulting machine state
  at block exit and resume there.

  The machine skipped the block. The interpreter did its work.
  STORE x was the observation slack and LOAD x the realization slack.

  Read the imports below in order, starting with the spans in
  Towers.Implementation. Use crossings I to work with the underlying
  pair alone, for instance to study an alternative translation.
-}
module Towers.Skew where

-- How do we switch computations?
--
-- Realization takes us from abstract to concrete. Observation brings
-- us back. Skew.Crossings selects both from a common history.
-- Roundtrip derives the effect of switching twice by composing
-- history arrows. Excursion asks how translating a transition
-- depends on when we switch.

open import Towers.Skew.Pair public using (CrossingPair)
open import Towers.Skew.Crossings public
open import Towers.Skew.Coherence.Roundtrip public
open import Towers.Skew.Excursion public

-- How do two layers meet?
--
-- Slack is the extra transition needed to reach a safe point.
-- Comma records it between the layers. Composition accounts for
-- that work in the translation. Budget restricts the allowed slack.

open import Towers.Skew.Slack public
import Towers.Comma
open import Towers.Skew.Excursion.Properties public
open import Towers.Skew.Composition public
open import Towers.Skew.Budget public
-- Stitch the mixed transitions too. Stack.stack takes two slack
-- tests. composeSkew accepts every middle transition.
import Towers.Skew.Coherence.Stitching
open import Towers.Skew.Coherence.Composition public

-- Can we get back, and what happened while we were away?
--
-- Towers.Trips defines a Trip and its Answer. Skew.Trips applies
-- them to our two spans. Returnability lets us choose a safe point
-- within budget and account for the whole trip. Returning by
-- observation gives Observability, by realization Realizability.

import Towers.Trips
open import Towers.Skew.Trips public renaming
  (Observability to pairObservability; Realizability to pairRealizability)

open import Towers.Implementation using (Computation)
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  Observability = pairObservability (crossings I) (correspondence I)
  Realizability = pairRealizability (crossings I) (reverseCorrespondence I)

-- Interpretability fixes both crossings. Every concrete transition
-- between them must have exactly one abstract answer.
-- FaithfulInterpretability also determines the transition witness.

open import Towers.Skew.Interpretability public
open import Towers.Skew.Coherence.Correspondence public
open import Towers.Skew.Coherence.Interpretation public
import Towers.Skew.Interpretability.ForPair
import Towers.Skew.Interpretability.Aligned
import Towers.Skew.Interpretability.Composition

-- What must we remember for reflection?
--
-- Totality asks whether we can reach a safe point. Slack.Span
-- stores the advance in the witness. Slack.Properties explains
-- what we lose when we forget it.

open import Towers.Skew.Totality public
open import Towers.Skew.Slack.Span public renaming (withSlack to spanWithSlack)
open import Towers.Skew.Slack.Properties public

-- Strong interpretability lets us reconstruct the witnesses.
-- UniqueSlack accounts for the extra choice introduced by stacking.
-- WithSlack shows what to save when that choice is ambiguous.

open import Towers.Skew.Interpretability.UniqueSlack public
import Towers.Skew.Interpretability.Strong
import Towers.Skew.Interpretability.StrongComposition
open import Towers.Skew.Interpretability.WithSlack public

-- How much work may a switch require?
--
-- SpotTrip asks what can change even if we request no work.
-- In BoundedTrips.boundedTripsCompose each layer must accept its
-- neighbour's report together with the previous switch's slack.
-- Compare Examples.DisjointSafePoints and Counterexamples.ExactComposition.

open import Towers.Skew.SpotTrip public
open import Towers.Skew.BoundedExcursions public
open import Towers.Skew.BoundedTrips public
open import Towers.Skew.BoundedSpotTrips public

-- Slack.Implementation records the advance in both crossings.
-- Associativity asks what survives regrouping three layers.

open import Towers.Skew.Slack.Implementation public
open import Towers.Skew.Associativity public
