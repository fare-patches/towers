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

    Start with Switch.twoWaySwitchCompose for the overall guarantee.
    Each layer must accept what its neighbour reports together
    with the lag left by the previous switch.

    Base separates observation from realization. Towers.Comma and
    Composition connect adjacent layers through middle transitions.
    Budget restricts the allowed lags. Associativity shows how
    to regroup three layers. Unitors explains the identity layer.

    Totality asks where we can switch. LagAbsorption shows how to
    include the advance to a safe point in the answer. Resumption
    asks whether we can continue at the meaning just observed.
    Residual asks what happens if we already took a different step.

    Alignment shows how storing the lag makes switching exact.
    Soundness asks whether a concrete checkpoint determines its
    meaning within each direction separately.

    Forward and EffectMeaning ask what transition we can report
    and whether that answer is unique. Discrepancy bounds how much
    can happen even on an immediate return.

    Excursion compares different choices of when to switch.
    Transposition asks what survives a translation there and back.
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
open import Towers.Skew.Transposition public
open import Towers.Skew.AlignedAdjunction public
open import Towers.Skew.Interpretation public
open import Towers.Skew.Functors public
open import Towers.Skew.Composition public
open import Towers.Skew.Budget public
open import Towers.Skew.AdjunctionComposition public
open import Towers.Skew.Forward public
open import Towers.Skew.EffectMeaning public
open import Towers.Skew.Discrepancy public
open import Towers.Skew.Residual public
open import Towers.Skew.Alignment public
open import Towers.Skew.Switch public
open import Towers.Skew.Associativity public
open import Towers.Skew.Unitors public
