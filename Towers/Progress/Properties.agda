{-
  Once a computation halts, every continuation leaves it halted.
  We can therefore let a halted machine run far enough to observe
  it. If machine halting implies program halting at observation
  points, the resulting roundtrip explains where the program stopped.

  Towers.Straight.Progress asks when we can dispense with that
  final continuation.
-}
module Towers.Progress.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test
import Towers.Skew.Base as Skew
open import Towers.Progress.Base

module _ {ℓ} where

  module _ (X : Computation {ℓ}) (D : Progress X ℓ) where
    open Progress D
    -- Following a transition from a halted state still leaves us halted.
    haltedAfter : ∀ {x y} → X [ x , y ] → Halted x → Halted y
    haltedAfter f stop (z , g , adv) =
      stop (z , (f ⋆⟨ X ⟩ g) , transˡ f g adv)

  module ProgressLaws {A C : Computation {ℓ}} (I : Implementation A C)
    (DA : Progress A ℓ) where
    open Implementation I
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
      module Bridge = ImplementationProgress bridgeSpan DA DC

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

    -- The ordinary bridge laws suffice even if the machine halted
    -- somewhere we could not cross.
    runningPreservation→haltedSoundness : {S : Test C} → Skew.Observability I S →
      Bridge.ProgressPreservation → Bridge.RunningPreservation → HaltedSoundness S
    runningPreservation→haltedSoundness {S} obs preserve keep =
      haltedSound {S} obs λ o → ProgressLaws.haltedAt bridgeSpan DA DC preserve
        (ProgressLaws.runningPreservation→progressRealizable bridgeSpan DA keep) (observeAt o)

  module _ (X : Computation {ℓ}) (D : Progress X ℓ) where
    open ImplementationProgress (idImpl X) D D

    -- RunningUntilProgress already supplies the choice the proof needs.
    runningPreservationId : RunningUntilProgress → RunningPreservation
    runningPreservationId keep x running f with keep x _ f running
    ... | inl pf = (_ , _ , Category.id X , tt* , refl) , Progress.transʳ D f _ pf
    ... | inr (y , g , pg) = (y , _ , g , tt* , refl) , Progress.transˡ D f g pg
