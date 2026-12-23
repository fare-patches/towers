{-
  RunningPreservation lets the concrete computation run as far as
  it likes from a realization point with abstract work left. We can
  still extend that run to account for abstract progress, possibly
  progress already made. If there is more abstract work, we can
  resume from the resulting bridge state.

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

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Functor.Base using (Functor)
open import Cubical.Categories.Span.Cospan using (module CospanMaps)
import Towers.Return as Return
open Skew using (SkewImplementation; Observability; Realizability)
open import Towers.Skew.Composition using (module Stack)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) (D : Progress A ℓ) where
  open SkewImplementation I
  private module P = Progress D

  -- The caller specifies when the endpoint must support another
  -- realization. Requiring it always gives the usual return to R.
  -- Requiring it never allows progress to end anywhere in B.
  RunningPreservationWhen : (Category.ob A → Type ℓ) → Type ℓ
  RunningPreservationWhen resume = (r : R.ob) → P.Running (R.abstractState r) →
    {z : Category.ob C} (f : C [ R.concreteState r , z ]) →
    Σ[ trip ∈ Return.To.Trip bridgeSpan (λ y → y) (anyTransition C) (realizeAt r) f ]
      P.isProgress (abstractTransition (trip .snd .fst)) ×
      (resume (abstractState (trip .fst)) → Σ[ r′ ∈ R.ob ] realizeAt r′ ≡ trip .fst)

  -- A final result need never be resumed. If the caller can exhibit
  -- further abstract work, we owe them a realization point right here.
  -- Neither party has to decide whether the computation has halted.
  RunningPreservation : Type ℓ
  RunningPreservation = RunningPreservationWhen P.Running

  -- Returning to R unconditionally meets every such requirement.
  returnToRealization : ∀ {resume} → JourneyProgress.RunningPreservation realize D →
    RunningPreservationWhen resume
  returnToRealization keep r running f with keep r running f
  ... | (r′ , g , k , ok , eq) , progress =
    (realizeAt r′ , g , k , ok , eq) , progress , λ _ → r′ , refl

module _ {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M)
         (L : SkewImplementation M C) (up down : Test M) (D : Progress A ℓ) where
  open Stack U L up down
  open CospanMaps M
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    open Category M using (_⋆_; ⋆Assoc)

    module K = SkewImplementation stack

    -- The lower realization may be ahead of the upper endpoint by t.
    endpoint : (w : U.B.ob) (l : L.R.ob) → M [ U.concreteState w , L.R.abstractState l ] → K.B.ob
    endpoint w l t = ((w , L.realizeAt l) , L.R.abstractState l) , companion t .snd

    -- Whenever the upper endpoint admits resumption, the very same
    -- overshoot t supplies the slack of a composite realization point.
    resumeStack : (l : L.R.ob) (r : U.R.ob) {w : U.B.ob} → U.realizeAt r ≡ w →
      (t : M [ U.concreteState w , L.R.abstractState l ]) → down t →
      Σ[ s ∈ K.R.ob ] K.realizeAt s ≡ endpoint w l t
    resumeStack l r = J (λ w _ → (t : M [ U.concreteState w , L.R.abstractState l ]) →
      down t → Σ[ s ∈ K.R.ob ] K.realizeAt s ≡ endpoint w l t)
      (λ t ok → (l , r , t , ok) , refl)

  -- Observe the lower layer. Ask the upper layer how to go on from
  -- there. Have the lower layer carry that out, perhaps overshooting.
  -- The overshoot becomes intermediate slack. The upper layer alone
  -- supplies abstract progress. The lower layer need only observe and
  -- realize, even when the abstract computation has just finished.
  runningPreservationCompose : {S : Test C} {resume : Category.ob A → Type ℓ} →
    RunningPreservationWhen U D resume → Observability L S → Realizability L down →
    RunningPreservationWhen stack D resume
  runningPreservationCompose keep obs run (rL , rU , ul , _) running f with obs rL f
  ... | oL , ll , k , _ , e with keep rU running (ul ⋆ L.abstractTransition ll)
  ... | (w , uu , m , _ , eq) , progress , again with run oL m
  ... | rL′ , ll′ , over , ok , real =
    (endpoint w rL′ over ,
    (((uu , ll L.B.⋆ ll′) , cell .fst) , cell .snd) ,
    (k ⋆⟨ C ⟩ L.concreteTransition ll′) , tt* ,
    (L.concreteLeg .Functor.F-seq ll ll′ ∙ cong (λ t → t ⋆⟨ C ⟩ L.concreteTransition ll′) e
      ∙ Category.⋆Assoc C f k _)) ,
    progress , λ work → let r , p = again work in resumeStack rL′ r p over ok
    where
    square : ul ⋆ L.abstractTransition (ll L.B.⋆ ll′) ≡ U.concreteTransition uu ⋆ over
    square = cong (ul ⋆_) (L.abstractLeg .Functor.F-seq ll ll′ ∙ cong (L.abstractTransition ll ⋆_) real)
      ∙ sym (cong (ul ⋆_) (⋆Assoc _ m over)) ∙ sym (⋆Assoc ul _ over)
      ∙ cong (_⋆ over) (sym (⋆Assoc ul _ m) ∙ sym eq)
    cell = Iso.inv (companionCompanion ul over (U.concreteTransition uu)
      (L.abstractTransition (ll L.B.⋆ ll′))) square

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
