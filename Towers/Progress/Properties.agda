{-
  Suppose the program can make progress. Can the machine lose
  that opportunity? Observe after any machine run. If the program
  has already advanced, we are done. If it still has work to do,
  ProgressRealizability supplies a way to advance it.

  Conversely, apply RunningPreservation to the empty machine run
  to get ProgressRealizability.
-}
module Towers.Progress.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Observability using (Observability)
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
    open LegProgress abstractLeg DA using (ProgressRealizability; NoPrematureHalting)
    open JourneyProgress I DA using (RunningPreservation)
    private module P = Progress DA

    -- Choose the empty prefix. The returned trip supplies the run.
    runningPreservation→progressRealizable : RunningPreservation → ProgressRealizability
    runningPreservation→progressRealizable keep x running with keep x running (Category.id C)
    ... | (y , u , _) , p = y , u , p

    -- Observe the prefix first. If the observation still leaves
    -- work to do, append a bridge run that advances the program.
    observableProgressRealizable→runningPreservation : {isSimple : Test C} →
      Observability I isSimple → NoPrematureHalting →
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

    module _ (DC : Progress C ℓ) where
      private module Q = Progress DC
      open ImplementationProgress I DA DC hiding (ProgressRealizability; NoPrematureHalting; RunningPreservation)

      -- A compiler may eliminate work. To infer a program halt here,
      -- we require that every program advance along the bridge also
      -- counts as machine progress.
      runningPreservation→haltedSoundness : HaltedObservable →
        ProgressPreservation → RunningPreservation → HaltedSoundness
      runningPreservation→haltedSoundness obs preserve keep x {z} f stop = oz , noStep
        where
        oz = obs x f stop
        noStep : P.Halted (abstractState (oz .fst))
        noStep running with runningPreservation→progressRealizable keep (oz .fst) running
        ... | y , u , p = subst Q.Halted (sym (oz .snd)) stop
          (concreteState y , concreteTransition u , preserve (oz .fst) y u p)

      -- The recovery suffix can only stutter once the machine has halted.
      haltedObservable : {isSimple : Test C} →
        Observability I isSimple → SafeBeforeStuttering → HaltedObservable
      haltedObservable recover back x f stop with recover x f
      ... | y , _ , g , _ , _ =
        back g (λ pg → stop (concreteState y , g , pg)) (y , refl)

  module _ (X : Computation {ℓ}) (D : Progress X ℓ) where
    open ImplementationProgress (idImpl X) D D

    haltedSoundId : HaltedSoundness
    haltedSoundId x {z} f stop = (z , refl) , stop

    -- NoPrematureHalting already supplies the choice the proof needs.
    runningPreservationId : NoPrematureHalting → RunningPreservation
    runningPreservationId keep x running f with keep x _ f running
    ... | inl pf = (_ , _ , Category.id X , tt* , refl) , Progress.transʳ D f _ pf
    ... | inr (y , g , pg) = (y , _ , g , tt* , refl) , Progress.transˡ D f g pg

  module ProgressComposition {A M C : Computation {ℓ}}
    (U : Implementation A M) (L : Implementation M C)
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
