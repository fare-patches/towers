{-
  Can a machine halt while its program still has work to do?
  RunningPreservation rules this out at an observation point.
  HaltedObservable supplies that point wherever the machine halts.

  Can a machine run into a dead end? For this question we only
  count progress in the program. Observe after the machine prefix.
  Either we have made progress already or we can still realize it.

  In jointProgressCompose the lower layer realizes the upper layer's chosen
  transition. In jointProgressComposeWithChoice it may choose a different
  transition between upper-observable states. The upper layer lifts
  that choice and uses ProgressSoundness. Counterexamples.Skipped shows
  why the endpoint matters, and Counterexamples.BranchChoice shows
  why the choice matters even when every state is observable.
-}
module Towers.Progress.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Realizability
open import Towers.Observability using (Observability)
open import Cubical.Categories.Functor.Modal using (SplitFull)
open import Towers.Progress.Base

module _ {ℓ} where

  module _ (X : Computation {ℓ}) (D : Progress X ℓ) where
    open Progress D
    -- Following a transition from a halted state still leaves us halted.
    haltedAfter : ∀ {x y} → X [ x , y ] → Halted x → Halted y
    haltedAfter f stop (z , g , adv) =
      stop (z , (f ⋆⟨ X ⟩ g) , transˡ f g adv)

  jointProgressId : (X : Computation {ℓ}) (P : Test X) →
    JointProgressFor (idImpl X) P P
  jointProgressId X P x h ph = _ , h , ph , ph

  module _ {A M C : Computation {ℓ}} (U : Implementation A M)
    (L : Implementation M C) (P : Test A) (Q : Test M) (R : Test C) where
    jointProgressCompose : JointProgressFor U P Q → StrongRealizability L Q R →
      JointProgressFor (U I⋆ L) P R
    jointProgressCompose hi lo ((x , y) , p) h ph with hi x h ph
    ... | m , u , qu , pu with liftAlong L {Q} {R} lo y (sym p)
      (Implementation.concreteTransition U u) qu
    ... | z , k , rk , q , e =
      ((m , z) , sym q) , ((u , k) , λ i → e (~ i)) , rk , pu

  module ProgressLaws {A C : Computation {ℓ}} (I : Implementation A C)
    (DA : Progress A ℓ) where
    open Implementation I
    open LegProgress abstractLeg DA using (ProgressRealizability; NoPrematureHalting)
    open JourneyProgress I DA using (DeadEndFreedom)
    private module P = Progress DA

    -- Choose the empty prefix. The returned trip supplies the run.
    deadEndFree→progressRealizable : DeadEndFreedom → ProgressRealizability
    deadEndFree→progressRealizable free x running with free x running (Category.id C)
    ... | (y , u , _) , p = y , u , p

    -- Observe the prefix first. If the observation still leaves
    -- work to do, append a bridge run that advances the program.
    observableProgressRealizable→deadEndFree : {isSimple : Test C} →
      Observability I isSimple → NoPrematureHalting →
      ProgressRealizability → DeadEndFreedom
    observableProgressRealizable→deadEndFree recov keep adv x pa f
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
      open ImplementationProgress I DA DC hiding (ProgressRealizability; NoPrematureHalting; DeadEndFreedom)

      -- Joint progress supplies both guarantees with the same run.
      jointProgress→runningPreservation : JointProgress → RunningPreservation
      jointProgress→runningPreservation both x (_ , h , p) with both x h p
      ... | y , u , q , _ = concreteState y , concreteTransition u , q

      jointProgress→progressRealizable : JointProgress → ProgressRealizability
      jointProgress→progressRealizable both x (_ , h , p) with both x h p
      ... | y , u , _ , r = y , u , r

      -- A halted machine cannot supply the advance promised by
      -- RunningPreservation for a running program.
      runningPreservation→haltedSoundness : HaltedObservable →
        RunningPreservation → HaltedSoundness
      runningPreservation→haltedSoundness obs adv x {z} f stop = oz , noStep
        where
        oz = obs x f stop
        noStep : P.Halted (abstractState (oz .fst))
        noStep running = subst Q.Halted (sym (oz .snd)) stop (adv (oz .fst) running)

      -- The recovery suffix can only stutter once the machine has halted.
      haltedObservable : {isSimple : Test C} →
        Observability I isSimple → SafeBeforeStuttering → HaltedObservable
      haltedObservable recover back x f stop with recover x f
      ... | y , _ , g , _ , _ =
        back g (λ pg → stop (concreteState y , g , pg)) (y , refl)

      -- Only this converse needs a choice between running and halted.
      -- A unique observation identifies the meaning at the starting point.
      haltedSoundness→runningPreservation :
        (∀ c → isProp (Observations c)) →
        (∀ c → Q.Running c ⊎ Q.Halted c) →
        HaltedSoundness → RunningPreservation
      haltedSoundness→runningPreservation uniq decide sound x running
        with decide (concreteState x)
      ... | inl advance = advance
      ... | inr stop = Cubical.Data.Empty.rec
        (subst (λ v → P.Halted (abstractState (v .fst)))
          (uniq (concreteState x) (blocked .fst) (x , refl))
          (blocked .snd) running)
        where blocked = sound x (Category.id C) stop

      -- This route needs the extra guarantee that each progressing
      -- machine run we observe also advances the program.
      haltedSoundness→deadEndFree : {isSimple : Test C} →
        Observability I isSimple → NoPrematureHalting →
        (∀ c → isProp (Observations c)) →
        (∀ c → Q.Running c ⊎ Q.Halted c) →
        ProgressSoundness → HaltedSoundness → DeadEndFreedom
      haltedSoundness→deadEndFree {isSimple} recov keep uniq decide sound halted =
        observableProgressRealizable→deadEndFree {isSimple} recov keep advance
        where
        advance : ProgressRealizability
        advance x running with haltedSoundness→runningPreservation uniq decide halted x running
        ... | z , f , pf with recov x f
        ... | y , u , g , _ , e = y , u , sound x y u
          (subst Q.isProgress (sym e) (Q.transʳ f g pf))

  module _ (X : Computation {ℓ}) (D : Progress X ℓ) where
    open ImplementationProgress (idImpl X) D D

    haltedSoundId : HaltedSoundness
    haltedSoundId x {z} f stop = (z , refl) , stop

    -- NoPrematureHalting already supplies the choice the proof needs.
    deadEndFreeId : NoPrematureHalting → DeadEndFreedom
    deadEndFreeId keep x running f with keep x _ f running
    ... | inl pf = (_ , _ , Category.id X , tt* , refl) , Progress.transʳ D f _ pf
    ... | inr (y , g , pg) = (y , _ , g , tt* , refl) , Progress.transˡ D f g pg

  module ProgressComposition {A M C : Computation {ℓ}}
    (U : Implementation A M) (L : Implementation M C)
    (DA : Progress A ℓ) (DM : Progress M ℓ) (DC : Progress C ℓ) where
    module Upper = ImplementationProgress U DA DM
    module Lower = ImplementationProgress L DM DC
    module Composite = ImplementationProgress (U I⋆ L) DA DC
    module VL = Implementation L

    private
      module VU = Implementation U

      MiddleStep : Category.ob M → Category.ob M → Type ℓ
      MiddleStep m n = Σ[ f ∈ M [ m , n ] ] Progress.isProgress DM f

    -- A running middle state is enough to invoke the lower guarantee.
    -- We need no agreement on which transition to take.
    runningPreservationCompose : Upper.RunningPreservation →
      Lower.RunningPreservation → Composite.RunningPreservation
    runningPreservationCompose hi lo ((x , y) , p) running =
      lo y (subst (Progress.Running DM) p (hi x running))

    -- For a given composite run, the two layers already agree on
    -- the middle transition, including the paths at its endpoints.
    progressPreservationCompose : Upper.ProgressPreservation →
      Lower.ProgressPreservation → Composite.ProgressPreservation
    progressPreservationCompose hi lo ((x , y) , p) ((z , w) , q) ((f , g) , e) pf =
      lo y w g (transport (λ i → Progress.isProgress DM {p i} {q i} (e i)) (hi x z f pf))

    -- The lower layer may choose another middle transition, provided
    -- it still makes progress between upper observations.
    ObservedProgress : Test M
    ObservedProgress {m} {n} f =
      VU.Observations m × VU.Observations n ×
      Progress.isProgress DM f

    jointProgressComposeWithChoice : SplitFull VU.concreteLeg → Upper.ProgressSoundness →
      Upper.JointProgress →
      JointProgressFor L ObservedProgress (Progress.isProgress DC) →
      Composite.JointProgress
    jointProgressComposeWithChoice full sound hi lo ((x , y) , p) h ph
      with hi x h ph
    ... | u , f , pf , _ with
      subst (λ m → MiddleStep m (VU.concreteState u)) p (VU.concreteTransition f , pf)
    ... | t , pt with lo y t ((x , p) , (u , refl) , pt)
    ... | v , g , pg , _ , (w , q) , pm =
      let back = transport-filler (λ i → MiddleStep (p (~ i)) (q (~ i)))
            (VL.abstractTransition {y} {v} g , pm)
          k , e = full x w (back i1 .fst)
          match = e ◁ (λ i → back (~ i) .fst)
      in ((w , v) , q) , ((k , g) , match) , pg ,
         sound x w k (subst (Progress.isProgress DM) (sym e) (back i1 .snd))

    -- The observation identifies the endpoint. We still need a
    -- transition in the lower bridge to interpret the concrete prefix.
    haltedSoundCompose : SplitFull VL.concreteLeg → Upper.HaltedSoundness →
      Lower.HaltedSoundness → Composite.HaltedSoundness
    haltedSoundCompose full hi lo ((x , y) , p) {z} f stop
      with lo y f stop
    ... | (w , q) , middle with full y w
      (subst (λ c → C [ VL.concreteState y , c ]) (sym q) f)
    ... | g , _ with hi x
      (subst (λ m → M [ m , VL.abstractState w ]) (sym p) (VL.abstractTransition g))
      middle
    ... | (v , r) , top = (((v , w) , r) , q) , top
