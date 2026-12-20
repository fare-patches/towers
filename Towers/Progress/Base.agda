{-
  Progress is a property of a computation's transitions. A composite makes
  progress whenever either factor does. Dynamics relates the progress
  criteria of two computations connected by an implementation.
-}
module Towers.Progress.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum using (_⊎_)
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test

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
  module _ {A C : Computation {ℓ}} (I : Implementation A C) where
    open View I

    -- The abstract transition witnesses enabledness. We may make
    -- progress in a different direction.
    ProgressPreservationFor : Test A → Test C → Type ℓ
    ProgressPreservationFor isProgressA isProgressC =
      ∀ (x : W.ob) {a} (h : A [ homeState x , a ]) → isProgressA h →
      Σ[ y ∈ W.ob ] Σ[ f ∈ W.Hom[ x , y ] ]
        isProgressC (awayTransition f) × isProgressA (homeTransition f)

  module ComputationDynamics (X : Computation {ℓ}) (D : Progress X ℓ) where
    open Progress D
    Enabled : Category.ob X → Type ℓ
    Enabled x = Σ[ y ∈ Category.ob X ] Σ[ f ∈ X [ x , y ] ] isProgress f
    Terminal : Category.ob X → Type ℓ
    Terminal x = Enabled x → ⊥

  module Dynamics {A C : Computation {ℓ}} (I : Implementation A C)
    (DA : Progress A ℓ) (DC : Progress C ℓ) where
    open View I
    module P = ComputationDynamics A DA
    module Q = ComputationDynamics C DC
    module AA = Progress DA
    module CC = Progress DC

    -- A reachable terminal state must itself be observable.
    TerminationSoundness : Type ℓ
    TerminationSoundness = (x : W.ob) {z : Category.ob C} →
      C [ awayState x , z ] → Q.Terminal z →
      Σ[ oz ∈ AwayWitness z ] P.Terminal (homeLeg ⟅ oz .fst ⟆)

    -- Once the source is enabled, every machine prefix must extend
    -- to a transition that makes observable progress at both levels.
    DeadEndFreedom : Type ℓ
    DeadEndFreedom = (x : W.ob) → P.Enabled (homeState x) →
      {z : Category.ob C} (f : C [ awayState x , z ]) →
      Σ[ y ∈ W.ob ] Σ[ g ∈ C [ z , awayState y ] ]
        Σ[ u ∈ W.Hom[ x , y ] ] (awayTransition u ≡ (f ⋆⟨ C ⟩ g)) ×
          CC.isProgress (awayTransition u) × AA.isProgress (homeTransition u)

    -- Here one such transition suffices. The implementation chooses it.
    ProgressPreservation : Type ℓ
    ProgressPreservation =
      ProgressPreservationFor I AA.isProgress CC.isProgress

    -- Terminality alone supplies no observation witness for the endpoint.
    TerminalObservable : Type ℓ
    TerminalObservable = (x : W.ob) {z : Category.ob C} →
      C [ awayState x , z ] → Q.Terminal z → AwayWitness z

    -- A recovery suffix out of a terminal state cannot make progress.
    -- Reflect observation from its endpoint back to the terminal state.
    ReflectsObservation : Type ℓ
    ReflectsObservation = ∀ {x y} (f : C [ x , y ]) →
      CC.isStuttering f → AwayWitness y → AwayWitness x

    -- The recovered meaning must still admit progress, or the prefix
    -- must already have achieved progress at both levels.
    ProgressOrEnabled : Type ℓ
    ProgressOrEnabled = (x y : W.ob) (u : W.Hom[ x , y ]) →
      P.Enabled (homeState x) →
      (CC.isProgress (awayTransition u)
        × AA.isProgress (homeTransition {x} {y} u)) ⊎ P.Enabled (homeState y)

    -- A concrete loop can make progress forever with constant meaning.
    -- Reflection rules this out. Deciding enabledness supplies an actual
    -- transition when the stuck-state alternative is impossible.
    ReflectsProgress : Type ℓ
    ReflectsProgress = (x y : W.ob) (f : W.Hom[ x , y ]) →
      CC.isProgress (awayTransition f) → AA.isProgress (homeTransition {x} {y} f)
