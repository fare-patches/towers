{-
  A skew stack can preserve the ability to make abstract progress
  even when the two layers never synchronize. The lower layer
  must let us observe what it did and realize the continuation
  chosen by the upper layer.

  Halts compose in both directions. Once the intermediate computation
  has halted, the slack between the two crossings cannot bring it
  back to life.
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
open Skew using (SkewImplementation; Observability; Realizability)
open import Towers.Skew.Composition using (module Stack)

module SkewProgress {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C)
                    (D : Progress A ℓ) where
  open SkewImplementation I
  private
    module P = Progress D

    -- If the caller can exhibit further abstract work, we owe them
    -- a realization point here. A final result need never be resumed.
    -- Neither party has to decide whether the computation has halted.
    Endpoint : Type ℓ
    Endpoint = Σ[ w ∈ B.ob ] (P.Running (abstractState w) → Σ[ r ∈ R.ob ] realizeAt r ≡ w)

  -- Leave from a realization point and make abstract progress by
  -- the time we reach an endpoint that supports any further work.
  open JourneyProgress.Between bridge D realizeAt (λ (p : Endpoint) → fst p) public

  -- Returning to a realization point unconditionally suffices.
  returnToRealization : JourneyProgress.RunningPreservation realize D → RunningPreservation
  returnToRealization keep r running f with keep r running f
  ... | (r′ , g , k , ok , eq) , progress =
    ((realizeAt r′ , λ _ → r′ , refl) , g , k , ok , eq) , progress

  -- Only the choice of crossing points differs from the straight case.
  module _ (DC : Progress C ℓ) where
    open Halting bridge D DC realizeAt observeAt public

open SkewProgress public using (RunningPreservation; returnToRealization)

module _ {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M)
         (L : SkewImplementation M C) (toObservation toRealization : Test M) (D : Progress A ℓ) where
  open Stack U L toObservation toRealization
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
      (t : M [ U.concreteState w , L.R.abstractState l ]) → toRealization t →
      Σ[ s ∈ K.R.ob ] K.realizeAt s ≡ endpoint w l t
    -- Identify w with the realization of r. Then l, r and t already
    -- give the required endpoint, with ok certifying the budget.
    resumeStack l r = J (λ w _ → (t : M [ U.concreteState w , L.R.abstractState l ]) →
      toRealization t → Σ[ s ∈ K.R.ob ] K.realizeAt s ≡ endpoint w l t)
      (λ t ok → (l , r , t , ok) , refl)

  -- The stack can resume whenever abstract work remains.
  -- The upper layer alone supplies abstract progress. The lower
  -- layer need only observe and realize, even when the abstract
  -- computation has just finished.
  runningPreservationCompose : {S : Test C} →
    RunningPreservation U D → Observability L S → Realizability L toRealization →
    RunningPreservation stack D
  -- Observe the lower run ll. Include the initial slack ul when asking
  -- the upper layer for a continuation m. Realize m below and use
  -- the overshoot over as the new intermediate slack.
  runningPreservationCompose keep obs run (rL , rU , ul , _) running f with obs rL f
  ... | oL , ll , k , _ , e with keep rU running (ul ⋆ L.abstractTransition ll)
  ... | ((w , again) , uu , m , _ , eq) , progress with run oL m
  ... | rL′ , ll′ , over , ok , real =
    ((endpoint w rL′ over , λ work → let r , p = again work in resumeStack rL′ r p over ok) ,
    (((uu , ll L.B.⋆ ll′) , cell .fst) , cell .snd) ,
    (k ⋆⟨ C ⟩ L.concreteTransition ll′) , tt* ,
    (L.concreteLeg .Functor.F-seq ll ll′ ∙ cong (λ t → t ⋆⟨ C ⟩ L.concreteTransition ll′) e
      ∙ Category.⋆Assoc C f k _)) ,
    progress
    where
    -- Both routes through the intermediate computation agree.
    square : ul ⋆ L.abstractTransition (ll L.B.⋆ ll′) ≡ U.concreteTransition uu ⋆ over
    -- Expand ll′ as m followed by over, then use eq to recognize uu.
    square = cong (ul ⋆_) (L.abstractLeg .Functor.F-seq ll ll′ ∙ cong (L.abstractTransition ll ⋆_) real)
      ∙ sym (cong (ul ⋆_) (⋆Assoc _ m over)) ∙ sym (⋆Assoc ul _ over)
      ∙ cong (_⋆ over) (sym (⋆Assoc ul _ m) ∙ sym eq)
    -- Turn that agreement into a transition of the composite bridge.
    cell = Iso.inv (companionCompanion ul over (U.concreteTransition uu)
      (L.abstractTransition (ll L.B.⋆ ll′))) square

module _ {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M)
  (L : SkewImplementation M C) (toObservation toRealization : Test M)
  (DA : Progress A ℓ) (DM : Progress M ℓ) (DC : Progress C ℓ) where
  private
    module Upper = SkewProgress U DA
    module Lower = SkewProgress L DM
    module Composite = SkewProgress (Stack.stack U L toObservation toRealization) DA

  -- At observation the lower layer reports a halt in M. It remains
  -- halted after the advance to the upper observation point.
  haltedSoundnessCompose : Upper.HaltedSoundness DM → Lower.HaltedSoundness DC → Composite.HaltedSoundness DC
  haltedSoundnessCompose hi lo (l , u , lu , _) stop =
    Upper.haltedSound DM hi (lo l stop) u lu

  -- At realization the intermediate slack runs from upper to lower.
  haltedPreservationCompose :
    Upper.HaltedPreservation DM → Lower.HaltedPreservation DC → Composite.HaltedPreservation DC
  haltedPreservationCompose hi lo (l , u , ul , _) stop =
    Lower.haltedPreserved DC lo (hi u stop) l ul
