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
    both lags when translating a transition. Associativity shows how
    to regroup three layers. Unitors explains the identity layer.

    Totality asks where we can switch. LagAbsorption shows how to
    include the advance to a safe point in the answer. ExactTrips
    does this in both directions. Switching is now exact because
    the next witness records the work needed to reach a safe point.

    Resumption is the return trip from observation to realization.
    How far can we advance while resuming? StrongResumption allows
    concrete work but requires it to implement the abstract identity.
    Residual asks how much of the next request remains
    after an advance. In Examples.Residual it is already done.
    In Counterexamples.BranchChoice it has become impossible.

    Soundness asks whether a concrete state determines its meaning
    in each direction separately. Trip asks how to reach a safe
    point and translate the work done so far in either direction.
    BoundedTrips also tests the input and output.
    UniqueExplanation fixes the realization and observation
    witnesses before asking whether the explanation is unique.
    Counterexamples.IdentityLayer shows how this can hold even
    when soundness fails. BoundedRoundtrips limits how far we can
    advance when we switch straight back.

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
open import Towers.Skew.Lag public
open import Towers.Skew.Totality public
open import Towers.Skew.LagAbsorption public
open import Towers.Skew.Resumption public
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
open import Towers.Skew.BoundedRoundtrips public
open import Towers.Skew.Residual public
open import Towers.Skew.ExactTrips public
open import Towers.Skew.BoundedTrips public
open import Towers.Skew.Associativity public
open import Towers.Skew.Unitors public
