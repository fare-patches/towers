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

    Start with BoundedTrips.boundedTripsCompose for the overall guarantee.
    Each layer must accept what its neighbour reports together
    with the lag left by the previous switch. See the two flags
    in Examples.DisjointSafePoints. Counterexamples.ExactComposition
    shows what goes wrong for the same layers if we forbid the lag.

    Base separates observation from realization. Towers.Comma and
    Composition connect adjacent layers through middle transitions.
    Budget restricts the allowed lags. BoundedExcursions counts
    both lags when translating a transition. Associativity
    shows why regrouping layers preserves the answer.

    Totality asks where we can switch. Lagging.Span records
    the advance to a safe point in the witness. Lagging.Properties
    explains what we lose when we forget the lag.
    Lagging.Implementation adds lags to both crossings. Each trip
    must account for the lag left by the previous trip.

    SpotTrip asks what a spot inspection can change.
    StrongSpotTrip requires the identity in the computation we
    visited. BoundedSpotTrips limits the work in both computations.

    Interpretability fixes how we realized the input and observed the
    result. Every concrete transition in between must have exactly
    one abstract answer. FaithfulInterpretability also determines
    the evidence. Both take the endpoint witnesses as inputs.
    See alignedInterpretability
    for the aligned case and interpretabilityCompose for stacking layers.
    Counterexamples.SkewInterpretability shows why neither concrete leg
    needs to embed states or even lift every transition.

    Interpretability.Strong asks when the concrete transition suffices
    to interpret it without separately recording the endpoint
    witnesses. Interpretability.StrongComposition tests when we can forget
    the lag. Interpretability.DeterministicLags proves that strong
    interpretability with deterministic lags composes.
    Interpretability.WithLag describes what we retain otherwise.

    Trips asks whether we can always reach a safe point and return.
    Observability and Realizability are the two directions of
    Returnability. A Trip answers one request.
    BoundedTrips also tests the input and output.

    Excursion compares different choices of when to switch.
    RoundtripRecovery asks what survives translation there and back.
    AlignedAdjunction gives sufficient conditions for an aligned
    implementation. InterpretationViaObservation shows how to interpret
    a transition that ends where we can resume but cannot yet observe.
    Functors relates exact round trips to ordinary adjunctions.
    AdjunctionComposition gives conditions for stacking these laws.
-}
module Towers.Skew where

open import Towers.Skew.Base public
open import Towers.Skew.Lag public
open import Towers.Skew.Totality public
open import Towers.Skew.Lagging.Span public
open import Towers.Skew.Lagging.Properties public
open import Towers.Skew.Interpretability.Strong public
open import Towers.Skew.Interpretability.StrongComposition public
open import Towers.Skew.Interpretability.DeterministicLags public
open import Towers.Skew.Interpretability.WithLag public
open import Towers.Skew.Excursion public
open import Towers.Skew.Excursion.Properties public
open import Towers.Skew.RoundtripRecovery public
open import Towers.Skew.AlignedAdjunction public
open import Towers.Skew.InterpretationViaObservation public
open import Towers.Skew.Functors public
open import Towers.Skew.Composition public
open import Towers.Skew.Budget public
open import Towers.Skew.BoundedExcursions public
open import Towers.Skew.AdjunctionComposition public
open import Towers.Skew.Trips public
open import Towers.Skew.Interpretability public
open import Towers.Skew.Interpretability.Composition public
open import Towers.Skew.Interpretability.Aligned public
open import Towers.Skew.Lagging.Implementation public
open import Towers.Skew.BoundedTrips public
open import Towers.Skew.SpotTrip public
open import Towers.Skew.BoundedSpotTrips public
open import Towers.Skew.Associativity public
