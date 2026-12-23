{-
  Once a computation has halted, no continuation can make
  progress. Otherwise that continuation would itself constitute
  evidence that the computation was still Running.

  A halted machine may nevertheless take further stuttering
  steps. Observability lets us use such steps to reach an
  observation point and account for the entire machine run.

  Thus, to establish HaltedSoundness, it suffices to show
  that whenever the machine has halted at an observation point,
  the corresponding abstract computation has halted too.
-}
module Towers.Progress.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Bridge
open import Towers.Test
import Towers.Skew.Base as Skew
open import Towers.Progress.Base

module _ {ℓ} where

  module _ (X : Computation {ℓ}) (D : Progress X ℓ) where
    open Progress D
    -- If we can make progress after f, we could already make progress
    -- before it. Apply this and haltedAfter in both directions when
    -- the two states are mutually reachable.
    runningBefore : ∀ {x y} → X [ x , y ] → Running y → Running x
    runningBefore f (z , g , p) = z , f ⋆⟨ X ⟩ g , transˡ f g p

    -- Following a transition from a halted state still leaves us halted.
    haltedAfter : ∀ {x y} → X [ x , y ] → Halted x → Halted y
    haltedAfter f stop running = stop (runningBefore f running)

    -- Any progress made on the way to the observation point would
    -- still count after undoing the advance, even though we did nothing.
    undoableStutters : ∀ {x y} (f : X [ x , y ]) → undoable X f → isStuttering f
    undoableStutters f (g , eq) p =
      idIsNotProgress (subst isProgress eq (transʳ f g p))

  module ProgressLaws {A C : Computation {ℓ}} (I : Bridge A C)
    (DA : Progress A ℓ) where
    open Bridge I
    open LegProgress abstractLeg DA using (ProgressRealizability)
    open JourneyProgress I DA using (RunningPreservation)
    private module P = Progress DA

    -- Choose the empty prefix. The returned trip supplies the run.
    runningPreservation→progressRealizable : RunningPreservation → ProgressRealizability
    runningPreservation→progressRealizable keep x running with keep x running (Category.id C)
    ... | (y , u , _) , p = y , u , p

    module _ (DC : Progress C ℓ) where
      private module Q = Progress DC
      open ImplementationProgress I DA DC using (ProgressPreservation)

      -- A compiler may eliminate work. To infer a program halt here,
      -- we require that every program advance along the bridge also
      -- counts as machine progress.
      haltedAt : ProgressPreservation → ProgressRealizability →
        (x : B.ob) → Q.Halted (concreteState x) → P.Halted (abstractState x)
      haltedAt preserve advance x stop running with advance x running
      ... | y , u , p = stop (concreteState y , concreteTransition u , preserve x y u p)

  module SkewHalting {A C : Computation {ℓ}} (I : Skew.SkewImplementation A C)
    (DA : Progress A ℓ) (DC : Progress C ℓ) where
    open Skew.SkewImplementation I
    private
      module P = Progress DA
      module Q = Progress DC
      module OnBridge = ImplementationProgress bridgeSpan DA DC

    -- The machine may halt between crossing points. Keep the roundtrip
    -- that explains the run, including any stuttering needed to observe.
    HaltedSoundness : Test C → Type ℓ
    HaltedSoundness S = (r : R.ob) {z : Category.ob C} (f : C [ R.concreteState r , z ]) →
      Q.Halted z → Σ[ trip ∈ Skew.Observe.Trip I S (realizeAt r) f ]
        Q.isStuttering (trip .snd .snd .fst) × P.Halted (O.abstractState (trip .fst))

    -- Once the machine halts, it stays halted through the observing
    -- suffix. We only need agreement about halting at the endpoint.
    haltedSound : {S : Test C} → Skew.Observability I S →
      ((o : O.ob) → Q.Halted (O.concreteState o) → P.Halted (O.abstractState o)) →
      HaltedSoundness S
    haltedSound obs agree r f stop with obs r f
    ... | trip@(o , _ , k , _ , _) =
      trip , (λ p → stop (_ , k , p)) , agree o (haltedAfter C DC k stop)

    -- At the observation point, any remaining program work would
    -- give us a bridge run that advances the program and hence the
    -- machine. That contradicts the machine having halted.
    progressRealizability→haltedSoundness : {S : Test C} → Skew.Observability I S →
      OnBridge.ProgressPreservation → OnBridge.ProgressRealizability → HaltedSoundness S
    progressRealizability→haltedSoundness {S} obs preserve advance =
      haltedSound {S} obs λ o →
        ProgressLaws.haltedAt bridgeSpan DA DC preserve advance (observeAt o)
