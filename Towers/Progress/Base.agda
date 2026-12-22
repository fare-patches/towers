{-
  How can we tell that a computation has made progress?

  The evidence may be in the states, in the transition, or in both.
  A file transfer may increase a cumulative byte count, emit a
  packet and return to the same state, or record both. If sending a
  packet leaves the state unchanged and the computation identifies
  the send with doing nothing, no progress test can tell them apart.

  We choose what counts as progress at each level. Doing nothing
  never counts. Once a run has made progress, adding more steps
  before or after it must preserve that fact.

  Suppose the source program can make progress. Can the machine
  make progress that also advances the source program? Can it still
  do so after any machine prefix, counting work already done?
  ProgressPreservation and DeadEndFreedom ask these two questions.
  Neither guarantees that the machine will ever take the opportunity.
  See Towers.Liveness for that question.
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
    open Implementation I

    -- The abstract transition witnesses enabledness. We may make
    -- progress in a different direction.
    ProgressPreservationFor : Test A → Test C → Type ℓ
    ProgressPreservationFor isProgressA isProgressC =
      ∀ (x : B.ob) {a} (h : A [ abstractState x , a ]) → isProgressA h →
      Σ[ y ∈ B.ob ] Σ[ f ∈ B.Hom[ x , y ] ]
        isProgressC (concreteTransition f) × isProgressA (abstractTransition f)

  module ComputationDynamics (X : Computation {ℓ}) (D : Progress X ℓ) where
    open Progress D
    Enabled : Category.ob X → Type ℓ
    Enabled x = Σ[ y ∈ Category.ob X ] Σ[ f ∈ X [ x , y ] ] isProgress f
    Terminal : Category.ob X → Type ℓ
    Terminal x = Enabled x → ⊥

  module Dynamics {A C : Computation {ℓ}} (I : Implementation A C)
    (DA : Progress A ℓ) (DC : Progress C ℓ) where
    open Implementation I
    module P = ComputationDynamics A DA
    module Q = ComputationDynamics C DC
    module AA = Progress DA
    module CC = Progress DC

    -- A reachable terminal state must itself be observable.
    TerminationSoundness : Type ℓ
    TerminationSoundness = (x : B.ob) {z : Category.ob C} →
      C [ concreteState x , z ] → Q.Terminal z →
      Σ[ oz ∈ Interpretations z ] P.Terminal (abstractLeg ⟅ oz .fst ⟆)

    -- Once the source is enabled, every machine prefix must extend
    -- to a transition that makes observable progress at both levels.
    DeadEndFreedom : Type ℓ
    DeadEndFreedom = (x : B.ob) → P.Enabled (abstractState x) →
      {z : Category.ob C} (f : C [ concreteState x , z ]) →
      Σ[ y ∈ B.ob ] Σ[ g ∈ C [ z , concreteState y ] ]
        Σ[ u ∈ B.Hom[ x , y ] ] (concreteTransition u ≡ (f ⋆⟨ C ⟩ g)) ×
          CC.isProgress (concreteTransition u) × AA.isProgress (abstractTransition u)

    -- Here one such transition suffices. The implementation chooses it.
    ProgressPreservation : Type ℓ
    ProgressPreservation =
      ProgressPreservationFor I AA.isProgress CC.isProgress

    -- Terminality alone supplies no observation witness for the endpoint.
    TerminalObservable : Type ℓ
    TerminalObservable = (x : B.ob) {z : Category.ob C} →
      C [ concreteState x , z ] → Q.Terminal z → Interpretations z

    -- A recovery suffix out of a terminal state cannot make progress.
    -- Reflect observation from its endpoint back to the terminal state.
    ReflectsObservation : Type ℓ
    ReflectsObservation = ∀ {x y} (f : C [ x , y ]) →
      CC.isStuttering f → Interpretations y → Interpretations x

    -- The recovered meaning must still admit progress, or the prefix
    -- must already have achieved progress at both levels.
    ProgressOrEnabled : Type ℓ
    ProgressOrEnabled = (x y : B.ob) (u : B.Hom[ x , y ]) →
      P.Enabled (abstractState x) →
      (CC.isProgress (concreteTransition u)
        × AA.isProgress (abstractTransition {x} {y} u)) ⊎ P.Enabled (abstractState y)

    -- A concrete loop can make progress forever with constant meaning.
    -- Reflection rules this out. Deciding enabledness supplies an actual
    -- transition when the stuck-state alternative is impossible.
    ReflectsProgress : Type ℓ
    ReflectsProgress = (x y : B.ob) (f : B.Hom[ x , y ]) →
      CC.isProgress (concreteTransition f) → AA.isProgress (abstractTransition {x} {y} f)
