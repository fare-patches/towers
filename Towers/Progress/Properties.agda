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
open import Cubical.Foundations.Path using (compPathP-diagonal)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Observability using (Observability)
open import Towers.Realizability using (StrongRealizabilityForAllTransitions)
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
    open LegProgress abstractLeg DA using (ProgressRealizability; RunningUntilProgress)
    open JourneyProgress I DA using (RunningPreservation)
    private module P = Progress DA

    -- Choose the empty prefix. The returned trip supplies the run.
    runningPreservation→progressRealizable : RunningPreservation → ProgressRealizability
    runningPreservation→progressRealizable keep x running with keep x running (Category.id C)
    ... | (y , u , _) , p = y , u , p

    -- Observe the prefix first. If the observation still leaves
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

    module _ (DC : Progress C ℓ) where
      private module Q = Progress DC
      open ImplementationProgress I DA DC hiding (ProgressRealizability; RunningUntilProgress; RunningPreservation)

      -- A compiler may eliminate work. To infer a program halt here,
      -- we require that every program advance along the bridge also
      -- counts as machine progress.
      haltedAt : ProgressPreservation → ProgressRealizability →
        (x : B.ob) → Q.Halted (concreteState x) → P.Halted (abstractState x)
      haltedAt preserve advance x stop running with advance x running
      ... | y , u , p = stop (concreteState y , concreteTransition u , preserve x y u p)

      runningPreservation→haltedSoundness : HaltedObservable →
        ProgressPreservation → RunningPreservation → HaltedSoundness
      runningPreservation→haltedSoundness obs preserve keep x f stop with obs x f stop
      ... | y , e = (y , e) , haltedAt preserve (runningPreservation→progressRealizable keep)
        y (subst Q.Halted (sym e) stop)

      -- The recovery suffix can only stutter once the machine has halted.
      haltedObservable : {isSimple : Test C} →
        Observability I isSimple → SafeBeforeStuttering → HaltedObservable
      haltedObservable recover back x f stop with recover x f
      ... | y , _ , g , _ , _ =
        back g (λ pg → stop (concreteState y , g , pg)) (y , refl)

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

    haltedSoundId : HaltedSoundness
    haltedSoundId x {z} f stop = (z , refl) , stop

    -- RunningUntilProgress already supplies the choice the proof needs.
    runningPreservationId : RunningUntilProgress → RunningPreservation
    runningPreservationId keep x running f with keep x _ f running
    ... | inl pf = (_ , _ , Category.id X , tt* , refl) , Progress.transʳ D f _ pf
    ... | inr (y , g , pg) = (y , _ , g , tt* , refl) , Progress.transˡ D f g pg

  -- The upper layer can advance the program after any middle
  -- prefix. Observe the machine to obtain that prefix, then ask the
  -- lower layer to execute the chosen continuation exactly. Merely
  -- making some middle progress could take a different branch.
  runningPreservationCompose : {A M C : Computation {ℓ}}
    (U : Implementation A M) (L : Implementation M C) (DA : Progress A ℓ)
    {S : Test C} → JourneyProgress.RunningPreservation U DA →
    Observability L S → StrongRealizabilityForAllTransitions L →
    JourneyProgress.RunningPreservation (U I⋆ L) DA
  runningPreservationCompose {M = M} {C} U L DA keep obs liftExact ((x , y) , p) running f
    with obs y f
  ... | z , g , s , _ , e with keep x running
    (transport (λ i → M [ p (~ i) , Implementation.abstractState L z ])
      (Implementation.abstractTransition L {y} {z} g))
  ... | (u , h , t , _ , a) , progress with liftExact z t tt*
  ... | v , k , _ , q , b =
    (((u , v) , sym q) , ((h , g ⋆⟨ D.B ⟩ k) , match) ,
     (s ⋆⟨ C ⟩ D.concreteTransition k) , tt* ,
     (Functor.F-seq D.concreteLeg g k ∙ cong (λ r → r ⋆⟨ C ⟩ D.concreteTransition k) e ∙
      Category.⋆Assoc C f s (D.concreteTransition k))) , progress
    where
    module H = Implementation U
    module D = Implementation L
    prefix = transport-filler (λ i → M [ p (~ i) , D.abstractState z ])
      (D.abstractTransition {y} {z} g)
    match : PathP (λ i → M [ p i , q (~ i) ]) (H.concreteTransition h)
      (D.abstractTransition {y} {v} (g ⋆⟨ D.B ⟩ k))
    match = compPathP-diagonal (λ i j → M [ p i , q (~ j) ])
      (a ◁ (λ i → prefix (~ i) ⋆⟨ M ⟩ t))
      ((λ i → D.abstractTransition {y} {z} g ⋆⟨ M ⟩ b (~ i)) ▷
        sym (Functor.F-seq D.abstractLeg {y} {z} {v} g k))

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
