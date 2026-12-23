{-
  How can we tell that a computation has made progress?

  The evidence may be in the states, in the transition, or in both.
  A file transfer may increase a cumulative byte count, emit a
  packet and return to the same state, or record both. If sending a
  packet leaves the state unchanged and the computation identifies
  the send with doing nothing, no progress test can tell them apart.

  We choose what counts as progress at each level. Doing nothing
  never counts. Suppose sending a packet counts as progress.
  We may have no control over how much work the machine does
  before sending it, or how far it runs afterwards before we
  regain control. The whole run must still count as progress.
  This is why we allow arbitrary transitions before (transˡ)
  and after (transʳ) a transition that makes progress.

  If a program has work to do, can its implementation advance it?
  Can we extend any machine run to one that advances the program,
  counting whatever the run has already accomplished?
  ProgressRealizability and RunningPreservation ask these two questions.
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
open import Towers.Return using (Trip)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.Foundations.Equiv using (fiber)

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

  -- Running supplies a possible next transition and the evidence
  -- that it makes progress. The computation may take another path.
  Running : Category.ob A → Type (ℓ-max ℓ (ℓ-max ℓ' ℓa))
  Running x = Σ[ y ∈ Category.ob A ] Σ[ f ∈ A [ x , y ] ] isProgress f

  -- A halted computation can still stutter. We need no decision
  -- procedure to tell whether a given state is running or halted.
  Halted : Category.ob A → Type (ℓ-max ℓ (ℓ-max ℓ' ℓa))
  Halted x = Running x → ⊥

-- These questions concern just one leg. For example, can the
-- bridge advance the source program? Counting machine steps would
-- add an unrelated requirement when the compiler eliminates work.
module LegProgress {ℓ} {B X : Computation {ℓ}} (leg : Functor B X)
                   (D : Progress X ℓ) where
  open Progress D
  open Functor leg renaming (F-ob to state; F-hom to transition)

  -- We choose which progress to realize. The caller's transition
  -- only demonstrates that some progress is possible.
  ProgressRealizability : Type ℓ
  ProgressRealizability = (x : Category.ob B) → Running (state x) →
    Σ[ y ∈ Category.ob B ] Σ[ u ∈ B [ x , y ] ] isProgress (transition u)

  -- Starting with work to do, a bridge run must accomplish some
  -- of it or leave us able to make progress. We get evidence either way.
  -- A computation may still stutter forever.
  RunningUntilProgress : Type ℓ
  RunningUntilProgress = (x y : Category.ob B) (u : B [ x , y ]) →
    Running (state x) → isProgress (transition u) ⊎ Running (state y)

  -- A reachable halted state must itself be safe. Supply a bridge
  -- state over it, even if ordinary recovery could take more steps.
  HaltedIsSafe : Type ℓ
  HaltedIsSafe = (x : Category.ob B) {z : Category.ob X} →
    X [ state x , z ] → Halted z → fiber state z

  -- A sufficient condition for recovery from a halted state to
  -- imply safety there. Only safety travels back along the run.
  SafeBeforeStuttering : Type ℓ
  SafeBeforeStuttering = ∀ {x y} (f : X [ x , y ]) →
    isStuttering f → fiber state y → fiber state x

module JourneyProgress {ℓ} {Home Away : Computation {ℓ}} (J : Journey Home Away)
                       (DH : Progress Home ℓ) where
  open Journey J
  private module H = Progress DH

  -- Whatever prefix we take Away, we can return with progress at
  -- Home. Count the whole trip, including work in the prefix.
  -- A machine can tick forever without advancing the program.
  -- Conversely, a compiler can eliminate all the machine work.
  RunningPreservation : Type ℓ
  RunningPreservation = (x : B.ob) → H.Running (homeState x) →
    {z : Category.ob Away} (f : Away [ awayState x , z ]) →
    Σ[ trip ∈ Trip J (anyTransition Away) x f ]
      H.isProgress (homeTransition (trip .snd .fst))

  module _ (DK : Progress Away ℓ) where
    private module K = Progress DK

    -- Here the caller supplies a particular bridge run.
    ProgressPreservation : Type ℓ
    ProgressPreservation = (x y : B.ob) (u : B [ x , y ]) →
      H.isProgress (homeTransition u) → K.isProgress (awayTransition u)

    -- When Home halts at a reachable state, supply a bridge state
    -- over it where Away has also halted.
    HaltedPreservation : Type ℓ
    HaltedPreservation = (x : B.ob) {z : Category.ob Home} →
      Home [ homeState x , z ] → H.Halted z →
      Σ[ d ∈ Destinations z ] K.Halted (awayState (d .fst))

-- For individual transitions and halted states, reversing the
-- journey exchanges preservation and soundness.
module ImplementationProgress {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
                              (DA : Progress A ℓ) (DC : Progress C ℓ) where
  open Implementation I
  open LegProgress abstractLeg DA public using (ProgressRealizability; RunningUntilProgress)
  open LegProgress concreteLeg DC public using (SafeBeforeStuttering)
    renaming (HaltedIsSafe to HaltedObservable)

  module Down = JourneyProgress I DA
  module Up = JourneyProgress (converseSpan I) DC
  open Down public using (RunningPreservation)

  -- Once the program has halted, the machine must have no more
  -- progress available. In the positive direction we ask for
  -- evidence of work the program can do whenever the machine can.
  RunningSoundness : Type ℓ
  RunningSoundness = (x : B.ob) →
    Progress.Running DC (concreteState x) → Progress.Running DA (abstractState x)

  ProgressPreservation = Down.ProgressPreservation DC
  HaltedPreservation = Down.HaltedPreservation DC
  HaltedSoundness = Up.HaltedPreservation DA
