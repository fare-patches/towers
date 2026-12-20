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
    both lags when translating a transition. Composition.Associativity
    shows why regrouping layers preserves the answer.
    Composition.Unitors explains what removing an identity layer
    can lose.

    Totality asks where we can switch. Lagging.Span records
    the advance to a safe point in the witness. Lagging.Implementation
    does this in both directions. Each trip must account for the lag
    left by the previous trip.

    SpotTrip asks what a spot inspection can change.
    StrongSpotTrip requires the identity in the computation we
    visited. BoundedSpotTrips limits the work in both computations.
    Residual asks how much of the next request remains
    after an advance. In Examples.Residual it is already done.
    In Counterexamples.BranchChoice it has become impossible.

    Soundness asks whether a concrete state determines its meaning
    in each direction separately. Soundness.Composition tells us
    exactly when stacking a layer on a sound one preserves this.
    Soundness.WithLag shows what we regain by retaining the lag.
    Trip asks how to reach a safe point and translate the work
    done so far in either direction.
    BoundedTrips also tests the input and output.
    UniqueExplanation fixes the realization and observation
    witnesses before asking whether the explanation is unique.
    Counterexamples.SkewSoundness shows how this can hold even
    when soundness fails.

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
open import Towers.Skew.Soundness public
open import Towers.Skew.Soundness.Composition public
open import Towers.Skew.Soundness.WithLag public
open import Towers.Skew.Lag public
open import Towers.Skew.Totality public
open import Towers.Skew.Lagging.Span public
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
open import Towers.Skew.Trip public
open import Towers.Skew.UniqueExplanation public
open import Towers.Skew.Residual public
open import Towers.Skew.Lagging.Implementation public
open import Towers.Skew.BoundedTrips public
open import Towers.Skew.SpotTrip public
open import Towers.Skew.BoundedSpotTrips public
open import Towers.Skew.Composition.Associativity public
open import Towers.Skew.Composition.Unitors public
