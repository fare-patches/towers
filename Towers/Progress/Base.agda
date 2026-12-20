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
      ∀ (x : O.ob) {a} (h : A [ φ ⟅ x ⟆ , a ]) → isProgressA h →
      Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ]
        isProgressC (effect f) × isProgressA (Functor.F-hom φ f)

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
    TerminationSoundness = (x : O.ob) {z : Category.ob C} →
      C [ concrete x , z ] → Q.Terminal z →
      Σ[ oz ∈ ObservationWitness z ] P.Terminal (φ ⟅ oz .fst ⟆)

    -- Once the source is enabled, every machine prefix must extend
    -- to a transition that makes observable progress at both levels.
    DeadEndFreedom : Type ℓ
    DeadEndFreedom = (x : O.ob) → P.Enabled (φ ⟅ x ⟆) →
      {z : Category.ob C} (f : C [ concrete x , z ]) →
      Σ[ y ∈ O.ob ] Σ[ g ∈ C [ z , concrete y ] ]
        Σ[ u ∈ O.Hom[ x , y ] ] (effect u ≡ (f ⋆⟨ C ⟩ g)) ×
          CC.isProgress (effect u) × AA.isProgress (Functor.F-hom φ u)

    -- Here one such transition suffices. The implementation chooses it.
    ProgressPreservation : Type ℓ
    ProgressPreservation =
      ProgressPreservationFor I AA.isProgress CC.isProgress

    -- Terminality alone supplies no observation witness for the endpoint.
    TerminalObservable : Type ℓ
    TerminalObservable = (x : O.ob) {z : Category.ob C} →
      C [ concrete x , z ] → Q.Terminal z → ObservationWitness z

    -- A recovery suffix out of a terminal state cannot make progress.
    -- Reflect observation from its endpoint back to the terminal state.
    ReflectsObservation : Type ℓ
    ReflectsObservation = ∀ {x y} (f : C [ x , y ]) →
      CC.isStuttering f → ObservationWitness y → ObservationWitness x

    -- The recovered meaning must still admit progress, or the prefix
    -- must already have achieved progress at both levels.
    ProgressOrEnabled : Type ℓ
    ProgressOrEnabled = (x y : O.ob) (u : O.Hom[ x , y ]) →
      P.Enabled (φ ⟅ x ⟆) →
      (CC.isProgress (effect u)
        × AA.isProgress (Functor.F-hom φ {x} {y} u)) ⊎ P.Enabled (φ ⟅ y ⟆)

    -- A concrete loop can make progress forever with constant meaning.
    -- Reflection rules this out. Deciding enabledness supplies an actual
    -- transition when the stuck-state alternative is impossible.
    ReflectsProgress : Type ℓ
    ReflectsProgress = (x y : O.ob) (f : O.Hom[ x , y ]) →
      CC.isProgress (effect f) → AA.isProgress (Functor.F-hom φ {x} {y} f)
