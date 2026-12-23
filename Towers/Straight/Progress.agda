{-
  In a straight implementation we can resume at the very bridge
  state where we observed the machine. If the run so far has yet
  to advance the program, we can use ProgressRealizability there
  whenever the program still has work to do.

  Halting poses a separate question. The machine may have no work
  left and still need a few stuttering steps to reach an observation
  point. Here we ask for a corresponding program state exactly where
  the machine halted. SkewHalting in Towers.Progress.Properties
  allows those extra steps.
-}
module Towers.Straight.Progress where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Straight.Base
open import Towers.Test
open import Towers.Straight.Observability using (Observability)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Progress.Base
open import Towers.Progress.Properties using (module ProgressLaws)

module LegHalting {ℓ} {B X : Computation {ℓ}} (leg : Functor B X) (D : Progress X ℓ) where
  open Progress D
  open Functor leg renaming (F-ob to state)

  -- A reachable halted state must itself be safe. Supply a bridge
  -- state over it, even if ordinary recovery could take more steps.
  HaltedIsSafe : Type ℓ
  HaltedIsSafe = (x : Category.ob B) {z : Category.ob X} →
    X [ state x , z ] → Halted z → fiber state z

  -- A sufficient condition for recovery from a halted state to
  -- imply safety there. Only safety travels back along the run.
  SafeBeforeStuttering : Type ℓ
  SafeBeforeStuttering = ∀ {x y} (f : X [ x , y ]) →
    isStuttering f → fiber state y → fiber state x

module JourneyHalting {ℓ} {Home Away : Computation {ℓ}} (J : Journey Home Away)
         (DH : Progress Home ℓ) (DK : Progress Away ℓ) where
  open Journey J
  private
    module H = Progress DH
    module K = Progress DK

  -- When Home halts at a reachable state, supply a bridge state
  -- over it where Away has also halted.
  HaltedPreservation : Type ℓ
  HaltedPreservation = (x : B.ob) {z : Category.ob Home} →
    Home [ homeState x , z ] → H.Halted z →
    Σ[ d ∈ Destinations z ] K.Halted (awayState (d .fst))

module StraightProgress {ℓ} {A C : Computation {ℓ}} (I : StraightImplementation A C)
                        (DA : Progress A ℓ) (DC : Progress C ℓ) where
  open StraightImplementation I
  open ImplementationProgress I DA DC public
  open ProgressLaws I DA using (runningPreservation→progressRealizable)
  private module Q = Progress DC

  open LegHalting concreteLeg DC public using (SafeBeforeStuttering)
    renaming (HaltedIsSafe to HaltedObservable)
  open JourneyHalting I DA DC public using (HaltedPreservation)
  open JourneyHalting (converseSpan I) DC DA public
    renaming (HaltedPreservation to HaltedSoundness)

  runningPreservation→haltedSoundness : HaltedObservable →
    ProgressPreservation → RunningPreservation → HaltedSoundness
  runningPreservation→haltedSoundness obs preserve keep x f stop with obs x f stop
  ... | y , e = (y , e) , ProgressLaws.haltedAt I DA DC preserve
    (runningPreservation→progressRealizable keep) y (subst Q.Halted (sym e) stop)

  -- The recovery suffix can only stutter once the machine has halted.
  haltedObservable : {isSimple : Test C} →
    Observability I isSimple → SafeBeforeStuttering → HaltedObservable
  haltedObservable recover back x f stop with recover x f
  ... | y , _ , g , _ , _ =
    back g (λ pg → stop (concreteState y , g , pg)) (y , refl)

module _ {ℓ} where
  module _ {A C : Computation {ℓ}} (I : StraightImplementation A C) (DA : Progress A ℓ) where
    open StraightImplementation I
    open LegProgress abstractLeg DA
    open JourneyProgress I DA
    private module P = Progress DA

    -- RunningPreservation gives ProgressRealizability on the empty
    -- prefix. For the converse, observe the given prefix. If it leaves
    -- work to do, append a bridge run that advances the program.
    observableProgressRealizable→runningPreservation : {isSimple : Test C} →
      Observability I isSimple → RunningUntilProgress →
      ProgressRealizability → RunningPreservation
    observableProgressRealizable→runningPreservation recov keep adv x pa f
      with recov x f
    ... | y , u , g , _ , e with keep x y u pa
    ... | inl done = (y , u , g , tt* , e) , done
    ... | inr running with adv y running
    ... | w , k , ak =
      (w , (u ⋆⟨ B ⟩ k) , (g ⋆⟨ C ⟩ concreteTransition k) , tt* ,
       (Functor.F-seq concreteLeg u k ∙ cong (λ b → b ⋆⟨ C ⟩ concreteTransition k) e ∙
        Category.⋆Assoc C f g (concreteTransition k))) ,
      subst P.isProgress (sym (Functor.F-seq abstractLeg u k)) (P.transˡ _ _ ak)

  module _ (X : Computation {ℓ}) (D : Progress X ℓ) where
    open StraightProgress (idImpl X) D D

    haltedSoundId : HaltedSoundness
    haltedSoundId x {z} f stop = (z , refl) , stop

    -- RunningUntilProgress already supplies the choice the proof needs.
    runningPreservationId : RunningUntilProgress → RunningPreservation
    runningPreservationId keep x running f with keep x _ f running
    ... | inl pf = (_ , _ , Category.id X , tt* , refl) , Progress.transʳ D f _ pf
    ... | inr (y , g , pg) = (y , _ , g , tt* , refl) , Progress.transˡ D f g pg

  -- RunningPreservation can fail to compose when the layers never
  -- meet again after departure. See Towers.Examples.Parity.
  module ProgressComposition {A M C : Computation {ℓ}}
    (U : StraightImplementation A M) (L : StraightImplementation M C)
    (DA : Progress A ℓ) (DM : Progress M ℓ) (DC : Progress C ℓ) where
    module Upper = ImplementationProgress U DA DM
    module Lower = ImplementationProgress L DM DC
    module Composite = ImplementationProgress (U I⋆ L) DA DC

    -- For a given composite run, the two layers already agree on
    -- the middle transition, including the paths at its endpoints.
    progressPreservationCompose : Upper.ProgressPreservation →
      Lower.ProgressPreservation → Composite.ProgressPreservation
    progressPreservationCompose hi lo ((x , y) , p) ((z , w) , q) ((f , g) , e) pf =
      lo y w g (transport (λ i → Progress.isProgress DM {p i} {q i} (e i)) (hi x z f pf))
