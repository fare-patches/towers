module Towers.Progress where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Climbing
open import Cubical.Data.Sum using (_⊎_; inl; inr)

module _ {ℓ} where
 open Impl {ℓ} {ℓ} {ℓ} {ℓ} {ℓ}

 module Motion (X : Category ℓ ℓ) (D : Progress X ℓ) where
  open Progress D
  Enabled : Category.ob X → Type ℓ
  Enabled x = Σ[ y ∈ Category.ob X ] Σ[ f ∈ X [ x , y ] ] isProgress f
  Terminal : Category.ob X → Type ℓ
  Terminal x = Enabled x → ⊥

  -- Following an arrow from a terminal state still leaves us terminal.
  terminal-after : ∀ {x y} → X [ x , y ] → Terminal x → Terminal y
  terminal-after f stop (z , g , adv) = stop (z , (f ⋆⟨ X ⟩ g) , transˡ f g adv)

 module Dynamics {A C : Category ℓ ℓ} (I : Implementation A C)
   (DA : Progress A ℓ) (DC : Progress C ℓ) where
  open Implementation _ _ I
  module P = Motion A DA
  module Q = Motion C DC
  module AA = Progress DA
  module CC = Progress DC

  PreservesObservation = ∀ {x y} (f : C [ x , y ]) →
    CC.isStuttering f → isObservable x → isObservable y

  -- A reachable terminal state must itself be observable.
  IsTerminationSound = (x : O.ob) {z : Category.ob C} →
    C [ x .fst , z ] → Q.Terminal z →
    Σ[ oz ∈ isObservable z ] P.Terminal (Φ ⟅ z , oz ⟆)

  IsDeadEndFree = (x : O.ob) → P.Enabled (Φ ⟅ x ⟆) →
    {z : Category.ob C} (f : C [ x .fst , z ]) →
    Σ[ y ∈ O.ob ] Σ[ g ∈ C [ z , y .fst ] ]
      CC.isProgress (f ⋆⟨ C ⟩ g)
        × AA.isProgress (Functor.F-hom Φ {x} {y} (f ⋆⟨ C ⟩ g))

  IsProgressPreserving =
    Properties.ProgressPreserving I AA.isProgress CC.isProgress

  deadEndFree→progressPreserving : IsDeadEndFree → IsProgressPreserving
  deadEndFree→progressPreserving rel x {a} h ph
    with rel x (a , h , ph) (Category.id C)
  ... | y , g , cg , ag = y , (Category.id C ⋆⟨ C ⟩ g) , cg , ag

  -- Terminality alone supplies no observation witness for the endpoint.
  TerminalObservable = (x : O.ob) {z : Category.ob C} →
    C [ x .fst , z ] → Q.Terminal z → isObservable z

  progressPreserving→terminationSound : TerminalObservable →
    IsProgressPreserving →
    IsTerminationSound
  progressPreserving→terminationSound obs adv x {z} f stop = oz , noStep
    where
    oz = obs x f stop
    noStep : P.Terminal (Φ ⟅ z , oz ⟆)
    noStep (_ , h , ph) with adv (z , oz) h ph
    ... | y , g , cg , _ = stop (y .fst , g , cg)

  deadEndFree→terminationSound : TerminalObservable → IsDeadEndFree →
    IsTerminationSound
  deadEndFree→terminationSound obs rel =
    progressPreserving→terminationSound obs (deadEndFree→progressPreserving rel)

  -- A recovery suffix out of a terminal state cannot make progress.
  -- Reflection, in the reverse direction to PreservesObservation, suffices.
  ReflectsObservation = ∀ {x y} (f : C [ x , y ]) →
    CC.isStuttering f → isObservable y → isObservable x

  terminal-observable : {safe : Test C} →
    IsObservable safe → ReflectsObservation → TerminalObservable
  terminal-observable recover back x f stop
    with IsObservable.proof recover f (x .snd)
  ... | y , g , oy , _ = back g (λ pg → stop (y , g , pg)) oy

  observable-progressPreserving→terminationSound : {safe : Test C} →
    IsObservable safe →
    ReflectsObservation →
    IsProgressPreserving → IsTerminationSound
  observable-progressPreserving→terminationSound recov back =
    progressPreserving→terminationSound (terminal-observable recov back)

  -- The recovered meaning must still admit progress, or the prefix
  -- must already have achieved progress at both levels.
  ProgressOrEnabled = (x y : O.ob) (u : O.Hom[ x , y ]) →
    P.Enabled (Φ ⟅ x ⟆) →
    (CC.isProgress u
      × AA.isProgress (Functor.F-hom Φ {x} {y} u)) ⊎ P.Enabled (Φ ⟅ y ⟆)

  observable-progressPreserving→deadEndFree : {safe : Test C} →
    IsObservable safe →
    ProgressOrEnabled → IsProgressPreserving → IsDeadEndFree
  observable-progressPreserving→deadEndFree recov keep adv x pa f
    with IsObservable.proof recov f (x .snd)
  ... | y , g , oy , _ with keep x (y , oy) (f ⋆⟨ C ⟩ g) pa
  ... | inl both = (y , oy) , g , both
  ... | inr (a , h , ph) with adv (y , oy) h ph
  ... | w , k , ck , ak = w , (g ⋆⟨ C ⟩ k) , CC.transˡ f _ (CC.transˡ g k ck) ,
    subst AA.isProgress
      (sym (Functor.F-seq Φ {x} {y , oy} {w} (f ⋆⟨ C ⟩ g) k) ∙
       cong (Functor.F-hom Φ {x} {w}) (Category.⋆Assoc C f g k))
      (AA.transˡ _ _ ak)

  -- A concrete loop can make progress forever with constant meaning.
  -- Reflection rules this out. Deciding enabledness supplies an actual
  -- transition when the stuck-state alternative is impossible.
  ReflectsProgress = (x y : O.ob) (f : O.Hom[ x , y ]) →
    CC.isProgress f → AA.isProgress (Functor.F-hom Φ {x} {y} f)

  terminationSound→deadEndFree : {safe : Test C} →
    IsObservable safe → ProgressOrEnabled →
    (∀ c → isProp (isObservable c)) →
    (∀ c → Q.Enabled c ⊎ Q.Terminal c) →
    ReflectsProgress → IsTerminationSound → IsDeadEndFree
  terminationSound→deadEndFree recov keep uniq decide reflect stuck =
    observable-progressPreserving→deadEndFree recov keep preserve
    where
    preserve : IsProgressPreserving
    preserve (c , u) {a} h ph with decide c
    ... | inr stop = Cubical.Data.Empty.rec
      (subst (λ v → P.Terminal (Φ ⟅ c , v ⟆))
        (uniq c (blocked .fst) u) (blocked .snd) (a , h , ph))
      where blocked = stuck (c , u) (Category.id C) stop
    ... | inl (z , f , pf) with IsObservable.proof recov f u
    ... | y , g , oy , _ = (y , oy) , (f ⋆⟨ C ⟩ g) , CC.transʳ f g pf ,
      reflect (c , u) (y , oy) (f ⋆⟨ C ⟩ g) (CC.transʳ f g pf)

 module ProgressComposition {A M C : Category ℓ ℓ}
   (U : Implementation A M) (L : Implementation M C)
   (DA : Progress A ℓ) (DM : Progress M ℓ) (DC : Progress C ℓ) where
  module High = Dynamics U DA DM
  module Low = Dynamics L DM DC
  module Both = Dynamics (U I⋆ L) DA DC
  module H = Implementation _ _ U
  module B = Implementation _ _ L

  termination-sound-compose : High.IsTerminationSound →
    Low.IsTerminationSound → Both.IsTerminationSound
  termination-sound-compose hi lo (x , lx , ux) {z} f stop
    with lo (x , lx) f stop
  ... | lz , middle
    with hi (_ , ux) (Functor.F-hom B.Φ {x , lx} {z , lz} f) middle
  ... | uz , top = (lz , uz) , top
