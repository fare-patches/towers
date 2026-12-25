{-
  At a straight safe point we can resume where we observed.
  If the abstract computation still has work to do there,
  ProgressRealizability lets us realize some of that progress
  from that very point.

  Both directions of crossing use the same safe points. A halt
  carries across a stack because the layers meet at the same
  intermediate state. They may never meet again, though, so
  RunningPreservation can fail to compose. See Examples.Progress.Parity.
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
open import Towers.Liveness.Progress

module StraightProgress {ℓ} {A C : Computation {ℓ}} (I : StraightImplementation A C)
                        (DA : Progress A ℓ) (DC : Progress C ℓ) where
  open ImplementationProgress I DA DC public
  open Halting I DA DC (λ x → x) (λ x → x) public

module _ {ℓ} where
  module _ {A C : Computation {ℓ}} (I : StraightImplementation A C) (DA : Progress A ℓ) where
    open StraightImplementation I
    open LegProgress abstractLeg DA
    open JourneyProgress I DA
    private module P = Progress DA

    -- With observability, the empty-prefix guarantee suffices if the
    -- abstract computation cannot lose the ability to run without progress.
    observabilityAndProgressRealizability→runningPreservation : {isSimple : Test C} →
      Observability I isSimple → RunningUntilProgress →
      ProgressRealizability → RunningPreservation
    -- Observe the prefix. Either the trip already made progress or
    -- we can append the advance supplied by adv.
    observabilityAndProgressRealizability→runningPreservation recov keep adv x pa f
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

    -- RunningUntilProgress already supplies the choice the proof needs.
    runningPreservationId : RunningUntilProgress → RunningPreservation
    -- If f already advanced, stop there. Otherwise append the move g.
    runningPreservationId keep x running f with keep x _ f running
    ... | inl pf = (_ , _ , Category.id X , tt* , refl) , Progress.transʳ D f _ pf
    ... | inr (y , g , pg) = (y , _ , g , tt* , refl) , Progress.transˡ D f g pg

  -- RunningPreservation can fail to compose when the layers never
  -- meet again after departure. See Towers.Examples.Progress.Parity.
  module ProgressComposition {A M C : Computation {ℓ}}
    (U : StraightImplementation A M) (L : StraightImplementation M C)
    (DA : Progress A ℓ) (DM : Progress M ℓ) (DC : Progress C ℓ) where
    module Upper = StraightProgress U DA DM
    module Lower = StraightProgress L DM DC
    module Composite = StraightProgress (U I⋆ L) DA DC

    -- A concrete halt passes up through the shared intermediate state.
    haltedSoundnessCompose : Upper.HaltedSoundness → Lower.HaltedSoundness → Composite.HaltedSoundness
    haltedSoundnessCompose hi lo ((u , l) , p) stop =
      hi u (subst (Progress.Halted DM) (sym p) (lo l stop))

    -- An abstract halt passes down through the same state.
    haltedPreservationCompose :
      Upper.HaltedPreservation → Lower.HaltedPreservation → Composite.HaltedPreservation
    haltedPreservationCompose hi lo ((u , l) , p) stop =
      lo l (subst (Progress.Halted DM) p (hi u stop))

    -- For a given composite run, the two layers already agree on
    -- the middle transition, including the paths at its endpoints.
    progressPreservationCompose : Upper.ProgressPreservation →
      Lower.ProgressPreservation → Composite.ProgressPreservation
    -- Transport the upper progress proof along e, following the endpoint
    -- identifications p and q, before applying the lower guarantee.
    progressPreservationCompose hi lo ((x , y) , p) ((z , w) , q) ((f , g) , e) pf =
      lo y w g (transport (λ i → Progress.isProgress DM {p i} {q i} (e i)) (hi x z f pf))
