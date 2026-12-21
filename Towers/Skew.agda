{-
  Can we interrupt the concrete computation, find out what the
  abstract computation has done, then resume? Can we still do this
  when each layer knows only its immediate neighbours? The modules
  below give conditions under which switching works through a tower.

  Suppose the machine stops halfway through x := x + 1. We can
  reconstruct the bytecode state. The sum is on the stack, but
  x still holds its old value. The source debugger can only stop
  between statements. With the machine paused, we interpret the
  bytecode store and report the new value of x.

  To resume, we translate that source state back to bytecode.
  Suppose the machine can restart only after the first load of
  the next statement. We interpret that load, install the resulting
  state on the machine and resume there. The store is the slack
  on observation. The load is the slack on realization.

  Read the imports below in order, starting with the spans in
  Towers.Implementation. The two plain imports point to definitions
  shared with other parts of the theory.
-}
module Towers.Skew where

-- How do we switch computations?
--
-- Realization takes us from abstract to concrete. Observation brings
-- us back. Base gives each crossing its own span. Excursion asks
-- how translating a transition depends on when we switch.
-- Roundtrip is an extra law about translating back.

open import Towers.Skew.Base public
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

-- Can we get back, and what happened while we were away?
--
-- Towers.Trips defines a Trip and its Answer. Skew.Trips applies
-- them to our two spans. Returnability lets us choose a safe point
-- within budget and account for the whole trip. Returning by
-- observation gives Observability, by realization Realizability.

import Towers.Trips
open import Towers.Skew.Trips public

-- Interpretability fixes both crossings. Every concrete transition
-- between them must have exactly one abstract answer.
-- FaithfulInterpretability also determines the transition witness.

open import Towers.Skew.Interpretability public
open import Towers.Skew.Interpretability.Aligned public
open import Towers.Skew.Interpretability.Composition public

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
open import Towers.Skew.Interpretability.Strong public
open import Towers.Skew.Interpretability.StrongComposition public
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
