{-
  Progress is a property of a system's transitions. A composite makes
  progress whenever either factor does. Dynamics relates the progress
  criteria of two systems connected by an implementation.
-}
module Towers.Progress where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Completeness
open import Towers.Observation using (Observability)
open import Towers.Structural using (SplitFull)

private variable
  ℓ ℓ' : Level

record Progress (A : Category ℓ ℓ') ℓa :
  Type (ℓ-max (ℓ-suc ℓa) (ℓ-max ℓ ℓ')) where
  no-eta-equality
  field
    isProgress : ∀ {a a'} → A [ a , a' ] → Type ℓa
    idIsNotProgress : ∀ {a} → isProgress (Category.id A {a}) → ⊥
    transˡ : ∀ {a a' a''} → (f : A [ a , a' ]) (g : A [ a' , a'' ])
               → isProgress g → isProgress (f ⋆⟨ A ⟩ g)
    transʳ : ∀ {a a' a''} → (f : A [ a , a' ]) (g : A [ a' , a'' ])
               → isProgress f → isProgress (f ⋆⟨ A ⟩ g)

  isStuttering : ∀ {a b} → A [ a , b ] → Type ℓa
  isStuttering f = isProgress f → ⊥

module _ {ℓ} where

  -- The lifting argument works for arbitrary tests. Dynamics specializes
  -- it to progress predicates closed under extension on either side.
  module _ {A C : System {ℓ}} (I : Implementation A C) where
    open View I

    ProgressPreservationFor : Test A → Test C → Type ℓ
    ProgressPreservationFor isProgressA isProgressC =
      ∀ (x : O.ob) {a} (h : A [ Φ ⟅ x ⟆ , a ]) → isProgressA h →
      Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ]
        isProgressC (effect f) × isProgressA (Functor.F-hom Φ f)

  progressId : (X : System {ℓ}) (P : Test X) →
    ProgressPreservationFor (idImpl X) P P
  progressId X P x h ph = _ , h , ph , ph

  module _ {A M C : System {ℓ}} (U : Implementation A M)
    (L : Implementation M C) (P : Test A) (Q : Test M) (R : Test C) where
    progressCompose : ProgressPreservationFor U P Q → Completeness L Q R →
      ProgressPreservationFor (U I⋆ L) P R
    progressCompose hi lo ((x , y) , p) h ph with hi x h ph
    ... | m , u , qu , pu with liftAlong L {Q} {R} lo y (sym p)
      (View.effect U u) qu
    ... | z , k , rk , q , e =
      ((m , z) , sym q) , ((u , k) , λ i → e (~ i)) , rk , pu

  module Motion (X : System {ℓ}) (D : Progress X ℓ) where
    open Progress D
    Enabled : Category.ob X → Type ℓ
    Enabled x = Σ[ y ∈ Category.ob X ] Σ[ f ∈ X [ x , y ] ] isProgress f
    Terminal : Category.ob X → Type ℓ
    Terminal x = Enabled x → ⊥

    -- Following a transition from a terminal state still leaves us terminal.
    terminalAfter : ∀ {x y} → X [ x , y ] → Terminal x → Terminal y
    terminalAfter f
      stop (z , g , adv) = stop (z , (f ⋆⟨ X ⟩ g) , transˡ f g adv)

  module Dynamics {A C : System {ℓ}} (I : Implementation A C)
    (DA : Progress A ℓ) (DC : Progress C ℓ) where
    open View I
    module P = Motion A DA
    module Q = Motion C DC
    module AA = Progress DA
    module CC = Progress DC

    PreservesObservation : Type ℓ
    PreservesObservation = ∀ {x y} (f : C [ x , y ]) →
      CC.isStuttering f → ObservationWitness x → ObservationWitness y

    -- A reachable terminal state must itself be observable.
    TerminationSoundness : Type ℓ
    TerminationSoundness = (x : O.ob) {z : Category.ob C} →
      C [ concrete x , z ] → Q.Terminal z →
      Σ[ oz ∈ ObservationWitness z ] P.Terminal (Φ ⟅ oz .fst ⟆)

    DeadEndFreedom : Type ℓ
    DeadEndFreedom = (x : O.ob) → P.Enabled (Φ ⟅ x ⟆) →
      {z : Category.ob C} (f : C [ concrete x , z ]) →
      Σ[ y ∈ O.ob ] Σ[ g ∈ C [ z , concrete y ] ]
        Σ[ u ∈ O.Hom[ x , y ] ] (effect u ≡ (f ⋆⟨ C ⟩ g)) ×
          CC.isProgress (effect u) × AA.isProgress (Functor.F-hom Φ u)

    ProgressPreservation =
      ProgressPreservationFor I AA.isProgress CC.isProgress

    deadEndFree→progressPreserving : DeadEndFreedom → ProgressPreservation
    deadEndFree→progressPreserving rel x {a} h ph
      with rel x (a , h , ph) (Category.id C)
    ... | y , g , u , _ , cg , ag = y , u , cg , ag

    -- Terminality alone supplies no observation witness for the endpoint.
    TerminalObservable : Type ℓ
    TerminalObservable = (x : O.ob) {z : Category.ob C} →
      C [ concrete x , z ] → Q.Terminal z → ObservationWitness z

    progressPreserving→terminationSound : TerminalObservable →
      ProgressPreservation →
      TerminationSoundness
    progressPreserving→terminationSound obs adv x {z} f stop = oz , noStep
      where
      oz = obs x f stop
      noStep : P.Terminal (Φ ⟅ oz .fst ⟆)
      noStep (_ , h , ph) with adv (oz .fst) h ph
      ... | y , g , cg , _ =
        subst Q.Terminal (sym (oz .snd)) stop (concrete y , effect g , cg)

    deadEndFree→terminationSound : TerminalObservable → DeadEndFreedom →
      TerminationSoundness
    deadEndFree→terminationSound obs rel =
      progressPreserving→terminationSound obs
        (deadEndFree→progressPreserving rel)

    -- A recovery suffix out of a terminal state cannot make progress.
    -- Reflection, in the reverse direction to PreservesObservation, suffices.
    ReflectsObservation : Type ℓ
    ReflectsObservation = ∀ {x y} (f : C [ x , y ]) →
      CC.isStuttering f → ObservationWitness y → ObservationWitness x

    terminalObservable : {isSimple : Test C} →
      Observability I isSimple → ReflectsObservation → TerminalObservable
    terminalObservable recover back x f stop
      with recover x f
    ... | y , _ , g , _ , _ =
      back g (λ pg → stop (concrete y , g , pg)) (y , refl)

    observableProgressPreserving→terminationSound : {isSimple : Test C} →
      Observability I isSimple →
      ReflectsObservation →
      ProgressPreservation → TerminationSoundness
    observableProgressPreserving→terminationSound {isSimple} recov back =
      progressPreserving→terminationSound
        (terminalObservable {isSimple} recov back)

    -- The recovered meaning must still admit progress, or the prefix
    -- must already have achieved progress at both levels.
    ProgressOrEnabled : Type ℓ
    ProgressOrEnabled = (x y : O.ob) (u : O.Hom[ x , y ]) →
      P.Enabled (Φ ⟅ x ⟆) →
      (CC.isProgress (effect u)
        × AA.isProgress (Functor.F-hom Φ {x} {y} u)) ⊎ P.Enabled (Φ ⟅ y ⟆)

    observableProgressPreserving→deadEndFree : {isSimple : Test C} →
      Observability I isSimple →
      ProgressOrEnabled → ProgressPreservation → DeadEndFreedom
    observableProgressPreserving→deadEndFree recov keep adv x pa f
      with recov x f
    ... | y , u , g , _ , e with keep x y u pa
    ... | inl both = y , g , u , e , both
    ... | inr (a , h , ph) with adv y h ph
    ... | w , k , ck , ak =
      w , (g ⋆⟨ C ⟩ effect k) , (u ⋆⟨ O ⟩ k) ,
      (Functor.F-seq j u k ∙ cong (λ b → b ⋆⟨ C ⟩ effect k) e ∙
       Category.⋆Assoc C f g (effect k)) ,
      subst CC.isProgress (sym (Functor.F-seq j u k)) (CC.transˡ _ _ ck) ,
      subst AA.isProgress (sym (Functor.F-seq Φ u k)) (AA.transˡ _ _ ak)

    -- A concrete loop can make progress forever with constant meaning.
    -- Reflection rules this out. Deciding enabledness supplies an actual
    -- transition when the stuck-state alternative is impossible.
    ReflectsProgress : Type ℓ
    ReflectsProgress = (x y : O.ob) (f : O.Hom[ x , y ]) →
      CC.isProgress (effect f) → AA.isProgress (Functor.F-hom Φ {x} {y} f)

    terminationSound→deadEndFree : {isSimple : Test C} →
      Observability I isSimple → ProgressOrEnabled →
      (∀ c → isProp (ObservationWitness c)) →
      (∀ c → Q.Enabled c ⊎ Q.Terminal c) →
      ReflectsProgress → TerminationSoundness → DeadEndFreedom
    terminationSound→deadEndFree {isSimple} recov keep uniq
      decide reflect stuck =
      observableProgressPreserving→deadEndFree {isSimple} recov keep preserve
      where
      preserve : ProgressPreservation
      preserve x {a} h ph with decide (concrete x)
      ... | inr stop = Cubical.Data.Empty.rec
        (subst (λ v → P.Terminal (Φ ⟅ v .fst ⟆))
          (uniq (concrete x) (blocked .fst) (x , refl))
          (blocked .snd) (a , h , ph))
        where blocked = stuck x (Category.id C) stop
      ... | inl (z , f , pf) with recov x f
      ... | y , u , g , _ , e = y , u , pu , reflect x y u pu
        where pu = subst CC.isProgress (sym e) (CC.transʳ f g pf)

  module _ (X : System {ℓ}) (D : Progress X ℓ) where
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

  module ProgressComposition {A M C : System {ℓ}}
    (U : Implementation A M) (L : Implementation M C)
    (DA : Progress A ℓ) (DM : Progress M ℓ) (DC : Progress C ℓ) where
    module Upper = Dynamics U DA DM
    module Lower = Dynamics L DM DC
    module Composite = Dynamics (U I⋆ L) DA DC
    module VL = View L

    -- The terminal witness identifies the endpoint. We still need a
    -- transition in the lower apex to interpret the concrete prefix.
    terminationSoundCompose : SplitFull L → Upper.TerminationSoundness →
      Lower.TerminationSoundness → Composite.TerminationSoundness
    terminationSoundCompose full hi lo ((x , y) , p) {z} f stop
      with lo y f stop
    ... | (w , q) , middle with full y w
      (subst (λ c → C [ VL.concrete y , c ]) (sym q) f)
    ... | g , _ with hi x
      (subst (λ m → M [ m , VL.Φ ⟅ w ⟆ ]) (sym p) (Functor.F-hom VL.Φ g))
      middle
    ... | (v , r) , top = (((v , w) , r) , q) , top
