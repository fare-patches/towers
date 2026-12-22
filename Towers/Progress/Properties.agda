{-
  Progress preservation, terminal states and dead ends.

  In progressCompose the lower layer realizes the upper layer's chosen
  transition. In progressPreservingCompose it may choose a different
  transition between upper-observable states. The upper layer lifts
  that choice and reflects its progress. Counterexamples.Skipped shows
  why the endpoint matters, and Counterexamples.BranchChoice shows
  why the choice matters even when every state is observable.
-}
module Towers.Progress.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Realizability
open import Towers.Observation.Base using (Observability)
open import Cubical.Categories.Functor.Modal using (SplitFull)
open import Towers.Progress.Base

module _ {ℓ} where

  module _ (X : Computation {ℓ}) (D : Progress X ℓ) where
    open Progress D
    open ComputationDynamics X D
    -- Following a transition from a terminal state still leaves us terminal.
    terminalAfter : ∀ {x y} → X [ x , y ] → Terminal x → Terminal y
    terminalAfter f stop (z , g , adv) =
      stop (z , (f ⋆⟨ X ⟩ g) , transˡ f g adv)

  progressId : (X : Computation {ℓ}) (P : Test X) →
    ProgressPreservationFor (idImpl X) P P
  progressId X P x h ph = _ , h , ph , ph

  module _ {A M C : Computation {ℓ}} (U : Implementation A M)
    (L : Implementation M C) (P : Test A) (Q : Test M) (R : Test C) where
    progressCompose : ProgressPreservationFor U P Q → StrongRealizability L Q R →
      ProgressPreservationFor (U I⋆ L) P R
    progressCompose hi lo ((x , y) , p) h ph with hi x h ph
    ... | m , u , qu , pu with liftAlong L {Q} {R} lo y (sym p)
      (Implementation.concreteTransition U u) qu
    ... | z , k , rk , q , e =
      ((m , z) , sym q) , ((u , k) , λ i → e (~ i)) , rk , pu

  module DynamicsLaws {A C : Computation {ℓ}} (I : Implementation A C)
    (DA : Progress A ℓ) (DC : Progress C ℓ) where
    open Implementation I
    open Dynamics I DA DC

    deadEndFree→progressPreserving : DeadEndFreedom → ProgressPreservation
    deadEndFree→progressPreserving rel x {a} h ph
      with rel x (a , h , ph) (Category.id C)
    ... | y , g , u , _ , cg , ag = y , u , cg , ag

    progressPreserving→terminationSound : TerminalObservable →
      ProgressPreservation →
      TerminationSoundness
    progressPreserving→terminationSound obs adv x {z} f stop = oz , noStep
      where
      oz = obs x f stop
      noStep : P.Terminal (abstractLeg ⟅ oz .fst ⟆)
      noStep (_ , h , ph) with adv (oz .fst) h ph
      ... | y , g , cg , _ =
        subst Q.Terminal (sym (oz .snd)) stop (concreteState y , concreteTransition g , cg)

    deadEndFree→terminationSound : TerminalObservable → DeadEndFreedom →
      TerminationSoundness
    deadEndFree→terminationSound obs rel =
      progressPreserving→terminationSound obs
        (deadEndFree→progressPreserving rel)

    terminalObservable : {isSimple : Test C} →
      Observability I isSimple → ReflectsObservation → TerminalObservable
    terminalObservable recover back x f stop
      with recover x f
    ... | y , _ , g , _ , _ =
      back g (λ pg → stop (concreteState y , g , pg)) (y , refl)

    observableProgressPreserving→terminationSound : {isSimple : Test C} →
      Observability I isSimple →
      ReflectsObservation →
      ProgressPreservation → TerminationSoundness
    observableProgressPreserving→terminationSound {isSimple} recov back =
      progressPreserving→terminationSound
        (terminalObservable {isSimple} recov back)

    observableProgressPreserving→deadEndFree : {isSimple : Test C} →
      Observability I isSimple →
      ProgressOrEnabled → ProgressPreservation → DeadEndFreedom
    observableProgressPreserving→deadEndFree recov keep adv x pa f
      with recov x f
    ... | y , u , g , _ , e with keep x y u pa
    ... | inl both = y , g , u , e , both
    ... | inr (a , h , ph) with adv y h ph
    ... | w , k , ck , ak =
      w , (g ⋆⟨ C ⟩ concreteTransition k) , (u ⋆⟨ B ⟩ k) ,
      (Functor.F-seq concreteLeg u k ∙ cong (λ b → b ⋆⟨ C ⟩ concreteTransition k) e ∙
       Category.⋆Assoc C f g (concreteTransition k)) ,
      subst CC.isProgress (sym (Functor.F-seq concreteLeg u k)) (CC.transˡ _ _ ck) ,
      subst AA.isProgress (sym (Functor.F-seq abstractLeg u k)) (AA.transˡ _ _ ak)

    terminationSound→deadEndFree : {isSimple : Test C} →
      Observability I isSimple → ProgressOrEnabled →
      (∀ c → isProp (Interpretations c)) →
      (∀ c → Q.Enabled c ⊎ Q.Terminal c) →
      ReflectsProgress → TerminationSoundness → DeadEndFreedom
    terminationSound→deadEndFree {isSimple} recov keep uniq
      decide reflect stuck =
      observableProgressPreserving→deadEndFree {isSimple} recov keep preserve
      where
      preserve : ProgressPreservation
      preserve x {a} h ph with decide (concreteState x)
      ... | inr stop = Cubical.Data.Empty.rec
        (subst (λ v → P.Terminal (abstractLeg ⟅ v .fst ⟆))
          (uniq (concreteState x) (blocked .fst) (x , refl))
          (blocked .snd) (a , h , ph))
        where blocked = stuck x (Category.id C) stop
      ... | inl (z , f , pf) with recov x f
      ... | y , u , g , _ , e = y , u , pu , reflect x y u pu
        where pu = subst CC.isProgress (sym e) (CC.transʳ f g pf)

  module _ (X : Computation {ℓ}) (D : Progress X ℓ) where
    open Dynamics (idImpl X) D D

    terminationSoundId : TerminationSoundness
    terminationSoundId x {z} f stop = (z , refl) , stop

    deadEndFreeId : (∀ {x y} (f : X [ x , y ]) →
      (AA.isProgress f → ⊥) → P.Enabled x → P.Enabled y) →
      (∀ {x y} (f : X [ x , y ]) →
        AA.isProgress f ⊎ (AA.isProgress f → ⊥)) →
      DeadEndFreedom
    deadEndFreeId stable dec x pa f with dec f
    ... | inl pf =
      _ , Category.id X , _ , refl , AA.transʳ f _ pf , AA.transʳ f _ pf
    ... | inr np with stable f np pa
    ... | y , g , pg = y , g , _ , refl , AA.transˡ f g pg , AA.transˡ f g pg

  module ProgressComposition {A M C : Computation {ℓ}}
    (U : Implementation A M) (L : Implementation M C)
    (DA : Progress A ℓ) (DM : Progress M ℓ) (DC : Progress C ℓ) where
    module Upper = Dynamics U DA DM
    module Lower = Dynamics L DM DC
    module Composite = Dynamics (U I⋆ L) DA DC
    module VL = Implementation L

    private
      module VU = Implementation U

      MiddleStep : Category.ob M → Category.ob M → Type ℓ
      MiddleStep m n = Σ[ f ∈ M [ m , n ] ] Progress.isProgress DM f

    -- The lower layer may choose another middle transition, provided
    -- it still makes progress between upper observations.
    ObservedProgress : Test M
    ObservedProgress {m} {n} f =
      VU.Interpretations m × VU.Interpretations n ×
      Progress.isProgress DM f

    progressPreservingCompose : SplitFull VU.concreteLeg → Upper.ReflectsProgress →
      Upper.ProgressPreservation →
      ProgressPreservationFor L ObservedProgress (Progress.isProgress DC) →
      Composite.ProgressPreservation
    progressPreservingCompose full reflect hi lo ((x , y) , p) h ph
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
         reflect x w k (subst (Progress.isProgress DM) (sym e) (back i1 .snd))

    -- The terminal witness identifies the endpoint. We still need a
    -- transition in the lower apex to interpret the concrete prefix.
    terminationSoundCompose : SplitFull VL.concreteLeg → Upper.TerminationSoundness →
      Lower.TerminationSoundness → Composite.TerminationSoundness
    terminationSoundCompose full hi lo ((x , y) , p) {z} f stop
      with lo y f stop
    ... | (w , q) , middle with full y w
      (subst (λ c → C [ VL.concreteState y , c ]) (sym q) f)
    ... | g , _ with hi x
      (subst (λ m → M [ m , VL.abstractState w ]) (sym p) (VL.abstractTransition g))
      middle
    ... | (v , r) , top = (((v , w) , r) , q) , top
