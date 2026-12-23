{-
  Once a computation has halted, no continuation can make
  progress. Otherwise that continuation would itself constitute
  evidence that the computation was still Running.

  A halted concrete computation may nevertheless take further stuttering
  steps. Observability lets us use such steps to reach an
  observation point and account for the entire concrete run.

  Thus, to establish HaltedSoundness, it suffices to show
  that whenever the concrete computation has halted at an observation point,
  the corresponding abstract computation has halted too.
-}
module Towers.Skew.Progress where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Bridge
open import Towers.Test
import Towers.Skew.Base as Skew
open import Towers.Liveness.Progress

module SkewHalting {ℓ} {A C : Computation {ℓ}} (I : Skew.SkewImplementation A C)
  (DA : Progress A ℓ) (DC : Progress C ℓ) where
  open Skew.SkewImplementation I
  private
    module P = Progress DA
    module Q = Progress DC
    module OnBridge = ImplementationProgress bridgeSpan DA DC

  -- The concrete computation may halt between crossing points. Keep the roundtrip
  -- that explains the run, including any stuttering needed to observe.
  HaltedSoundness : Test C → Type ℓ
  HaltedSoundness S = (r : R.ob) {z : Category.ob C} (f : C [ R.concreteState r , z ]) →
    Q.Halted z → Σ[ trip ∈ Skew.Observe.Trip I S (realizeAt r) f ]
      Q.isStuttering (trip .snd .snd .fst) × P.Halted (O.abstractState (trip .fst))

  -- Once the concrete computation halts, it stays halted through the observing
  -- suffix. We only need agreement about halting at the endpoint.
  haltedSound : {S : Test C} → Skew.Observability I S →
    ((o : O.ob) → Q.Halted (O.concreteState o) → P.Halted (O.abstractState o)) →
    HaltedSoundness S
  haltedSound obs agree r f stop with obs r f
  ... | trip@(o , _ , k , _ , _) =
    trip , (λ p → stop (_ , k , p)) , agree o (haltedAfter C DC k stop)

  -- At the observation point, any remaining abstract work would
  -- give us a bridge run that advances the abstract computation and hence the
  -- concrete computation, contradicting its having halted.
  progressRealizability→haltedSoundness : {S : Test C} → Skew.Observability I S →
    OnBridge.ProgressPreservation → OnBridge.ProgressRealizability → HaltedSoundness S
  progressRealizability→haltedSoundness {S} obs preserve advance =
    haltedSound {S} obs λ o →
      ProgressLaws.haltedAt bridgeSpan DA DC preserve advance (observeAt o)
