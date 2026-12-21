{-
  Can we interrupt the concrete computation, find out what the
  abstract computation has done, then resume? Can we still do this
  when each layer knows only its immediate neighbours? The modules
  below give conditions under which switching works through a tower.

  A debugger may read bytecode halfway through a source statement.
  An interpreter can finish it to report the source state. Resuming
  on the machine may require a different bytecode boundary. We keep
  both advances, even when the layers share no safe point.

  A reading guide

  1. How do we switch computations?

    Start with Towers.Implementation. A span records which states
    correspond and how they can change together. In Skew.Base,
    realization takes us from abstract to concrete and observation
    brings us back. An aligned implementation uses the same span
    in both directions. A skew implementation allows two independent
    spans, so we may resume and observe at different safe points.

  2. What happened, and can we get back?

    Suppose we have realized an input and the concrete computation
    has advanced. Towers.Trips defines what counts as an Answer
    and what a Trip must supply. Skew.Trips applies these definitions
    to our two spans.

    Interpretability asks what happened. Fix an observation of the
    result. There must be exactly one abstract transition accounting
    for the concrete work between those two crossings.
    FaithfulInterpretability also determines the evidence.

    Returnability asks whether we can reach a safe point and give
    an answer. We choose the return and account for any extra work
    needed to get there. Returning by observation gives Observability.
    Exchange the computations and we get Realizability.

    Excursion asks how the translation changes if we switch earlier
    or later. Roundtrip is an extra law about translating back.

  3. How do layers fit together?

    Towers.Comma records the middle transition between safe points.
    Composition includes that work in the translation. Slack names
    the extra work and Budget tests which transitions we allow.
    Associativity shows what survives regrouping the layers.

    Interpretability.Composition proves that interpretability
    survives stacking. For reflection we may also want the witnesses
    themselves. In the Interpretability directory, read UniqueSlack,
    Strong and StrongComposition to see when we can reconstruct them.
    Interpretability.WithSlack shows what we can save instead
    when the choice is ambiguous.

  4. How much work may a switch require?

    Totality asks where we can reach a safe point. Slack.Span and
    Slack.Implementation record the advance in the witness itself.
    Slack.Properties explains what we lose by forgetting that advance.
    SpotTrip asks what can change even if we request no work.

    BoundedExcursions, BoundedSpotTrips and BoundedTrips put limits
    on the work. In BoundedTrips.boundedTripsCompose each layer
    must accept what its neighbour reports together with the slack
    left by the previous switch. Compare Examples.DisjointSafePoints
    with Counterexamples.ExactComposition to see why that slack matters.
-}
module Towers.Skew where

open import Towers.Skew.Base public
open import Towers.Skew.Slack public
open import Towers.Skew.Totality public
open import Towers.Skew.Slack.Span public renaming (withSlack to spanWithSlack)
open import Towers.Skew.Slack.Properties public
open import Towers.Skew.Interpretability.UniqueSlack public
open import Towers.Skew.Interpretability.Strong public
open import Towers.Skew.Interpretability.StrongComposition public
open import Towers.Skew.Interpretability.WithSlack public
open import Towers.Skew.Excursion public
open import Towers.Skew.Excursion.Properties public
open import Towers.Skew.Composition public
open import Towers.Skew.Budget public
open import Towers.Skew.BoundedExcursions public
open import Towers.Skew.Trips public
open import Towers.Skew.Interpretability public
open import Towers.Skew.Interpretability.Composition public
open import Towers.Skew.Interpretability.Aligned public
open import Towers.Skew.Slack.Implementation public
open import Towers.Skew.BoundedTrips public
open import Towers.Skew.SpotTrip public
open import Towers.Skew.BoundedSpotTrips public
open import Towers.Skew.Associativity public
