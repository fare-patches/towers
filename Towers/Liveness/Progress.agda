{-
  Progress specifies what accomplishments we care about
  in a computation. Evidence of progress may reside in the
  states, the transition between them, or both.

  For instance, transmitting a packet may advance a cumulative
  byte count, leave a record in the transition, or both.

  Doing nothing never counts as progress. Conversely, once
  progress has been made, it counts towards the entire run,
  whatever computation preceded or followed it. We may have
  no control over how far the computation proceeds before
  we get to observe it.

  This rules out counting as progress a reversible change
  that can be undone without leaving a trace.

  A computation is Running if it can make progress,
  and Halted if it cannot. Whether it eventually makes
  progress is a separate question of Liveness.
-}
module Towers.Liveness.Progress where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum using (_⊎_)
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Bridge
open import Towers.Test
import Towers.Return as Return

private variable
  ℓ ℓ' : Level

record Progress (A : Category ℓ ℓ') ℓa :
  Type (ℓ-max (ℓ-suc ℓa) (ℓ-max ℓ ℓ')) where
  no-eta-equality
  field
    -- What counts as an accomplishment in this computation.
    isProgress : ∀ {a a'} → A [ a , a' ] → Type ℓa
    -- Doing nothing cannot count.
    idIsNotProgress : ∀ {a} → isProgress (Category.id A {a}) → ⊥
    -- Earlier work f cannot mask progress in g.
    transˡ : ∀ {a a' a''} → (f : A [ a , a' ]) (g : A [ a' , a'' ])
               → isProgress g → isProgress (f ⋆⟨ A ⟩ g)
    -- Later work g cannot erase progress in f.
    transʳ : ∀ {a a' a''} → (f : A [ a , a' ]) (g : A [ a' , a'' ])
               → isProgress f → isProgress (f ⋆⟨ A ⟩ g)

  -- The state may change without the transition counting as progress.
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
-- bridge advance the abstract computation? Counting concrete steps would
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

module JourneyProgress {ℓ} {Home Away : Computation {ℓ}} (J : Journey Home Away)
                       (DH : Progress Home ℓ) where
  open Journey J
  private module H = Progress DH

  -- The two maps say where we can leave and where we can return.
  module Between {R E : Type ℓ} (depart : R → B.ob) (arrive : E → B.ob) where

    -- If we can make progress at Home when we leave, then after any
    -- run Away we can still complete a roundtrip that makes progress
    -- at Home. The work already done may suffice.
    --
    -- Only progress at Home counts here. Concrete steps may continue
    -- forever without abstract progress. Conversely, a compiler can
    -- eliminate all the concrete work needed to advance the abstract computation.
    RunningPreservation : Type ℓ
    RunningPreservation = (r : R) → H.Running (homeState (depart r)) →
      {z : Category.ob Away} (f : Away [ awayState (depart r) , z ]) →
      Σ[ trip ∈ Return.To.Trip J arrive (anyTransition Away) (depart r) f ]
        H.isProgress (homeTransition (trip .snd .fst))

  -- In a straight implementation we can resume wherever we return.
  open Between (λ x → x) (λ y → y) public

  module _ (DK : Progress Away ℓ) where
    private module K = Progress DK

    -- Here the caller supplies a particular bridge run.
    -- If that run advances Home, it must also advance Away.
    ProgressPreservation : Type ℓ
    ProgressPreservation = (x y : B.ob) (u : B [ x , y ]) →
      H.isProgress (homeTransition u) → K.isProgress (awayTransition u)

module ImplementationProgress {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
                              (DA : Progress A ℓ) (DC : Progress C ℓ) where
  open Bridge I
  open LegProgress abstractLeg DA public using (ProgressRealizability; RunningUntilProgress)

  module Down = JourneyProgress I DA
  open Down public using (RunningPreservation)

  -- At a given bridge state, if the concrete computation can make progress,
  -- the abstract computation must also be able to make progress. In particular,
  -- after an abstract halt only concrete stuttering is possible.
  -- At a realization point, given possible concrete progress,
  -- HaltedPreservation only tells us that the abstract computation
  -- cannot have halted. It gives us no abstract transition to take.
  --
  -- Unlike RunningPreservation, this compares the two states at
  -- a single point. We needn't extend an arbitrary concrete run
  -- or even show that the two possible moves correspond.
  RunningSoundness : Type ℓ
  RunningSoundness = (x : B.ob) →
    Progress.Running DC (concreteState x) → Progress.Running DA (abstractState x)

  -- Every bridge run making abstract progress makes concrete progress.
  ProgressPreservation = Down.ProgressPreservation DC

module _ {ℓ} where

  module _ (X : Computation {ℓ}) (D : Progress X ℓ) where
    open Progress D
    -- If we can make progress after f, we could already make progress
    -- before it. Apply this and haltedAfter in both directions when
    -- the two states are mutually reachable.
    runningBefore : ∀ {x y} → X [ x , y ] → Running y → Running x
    -- Prepend f to the available advance g.
    runningBefore f (z , g , p) = z , f ⋆⟨ X ⟩ g , transˡ f g p

    -- Following a transition from a halted state still leaves us halted.
    haltedAfter : ∀ {x y} → X [ x , y ] → Halted x → Halted y
    -- Otherwise runningBefore would give us a move before f.
    haltedAfter f stop running = stop (runningBefore f running)

    -- An advance we can undo without a trace can only stutter.
    undoableStutters : ∀ {x y} (f : X [ x , y ]) → undoable X f → isStuttering f
    -- Append the undoing g. Any progress would survive in the identity.
    undoableStutters f (g , eq) p =
      idIsNotProgress (subst isProgress eq (transʳ f g p))

  module ProgressLaws {A C : Computation {ℓ}} (I : Bridge A C)
    (DA : Progress A ℓ) where
    open Bridge I
    open LegProgress abstractLeg DA using (ProgressRealizability)
    open JourneyProgress I DA using (RunningPreservation)

    -- If we can still make abstract progress after any concrete prefix,
    -- we can exhibit a bridge run making that progress from the start.
    runningPreservation→progressRealizability : RunningPreservation → ProgressRealizability
    -- Choose the empty prefix. The returned trip supplies the run.
    runningPreservation→progressRealizability keep x running with keep x running (Category.id C)
    ... | (y , u , _) , p = y , u , p

-- Halting is local to a crossing. A halted computation can still
-- take steps that do not count as progress. Finding a crossing after
-- those steps is a separate question of reachability.
module JourneyHalting {ℓ} {Home Away : Computation {ℓ}} (J : Journey Home Away)
  (DH : Progress Home ℓ) (DK : Progress Away ℓ)
  {R : Type ℓ} (arrive : R → Journey.B.ob J) where
  open Journey J
  private
    module H = Progress DH
    module K = Progress DK

  -- If no progress is possible Away at the crossing, none is possible
  -- at the corresponding state back Home.
  HaltedOnReturn : Type ℓ
  HaltedOnReturn = (r : R) → K.Halted (awayState (arrive r)) → H.Halted (homeState (arrive r))

  -- A halt before the crossing suffices. Observation or realization
  -- supplies the point r and the remaining advance k. For halting
  -- alone, even reachability supplies all the evidence we need.
  haltedReturn : HaltedOnReturn → ∀ {z} → K.Halted z →
    (r : R) → Away [ z , awayState (arrive r) ] → H.Halted (homeState (arrive r))
  -- The remaining work k cannot restore the ability to make progress.
  haltedReturn agree stop r k = agree r (haltedAfter Away DK k stop)

module Halting {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
  (DA : Progress A ℓ) (DC : Progress C ℓ) {R O : Type ℓ}
  (realizeAt : R → Bridge.B.ob I) (observeAt : O → Bridge.B.ob I) where
  open Bridge I

  -- When we observe a concrete halt, the abstract computation is done.
  -- A JIT-compiled fragment or a coprocessor may finish its work
  -- while the abstract program still has work to do. We could
  -- parameterize HaltedSoundness by a predicate on abstract states
  -- where the caller can take over, defaulting to abstract halting.
  -- For skew composition we'd also need to account for the slack
  -- between the two layers' crossing points.
  open JourneyHalting I DA DC observeAt public
    renaming (HaltedOnReturn to HaltedSoundness; haltedReturn to haltedSound)

  -- At realization, an abstract halt rules out concrete progress.
  open JourneyHalting (converseSpan I) DC DA realizeAt public
    renaming (HaltedOnReturn to HaltedPreservation; haltedReturn to haltedPreserved)

  private module OnBridge = ImplementationProgress I DA DC

  -- If possible concrete progress implies possible abstract progress,
  -- then realizing a halted program can leave only stuttering steps.
  runningSoundness→haltedPreservation : OnBridge.RunningSoundness → HaltedPreservation
  runningSoundness→haltedPreservation sound r stop running =
    stop (sound (realizeAt r) running)

  -- A concrete halt cannot be premature if we can realize some
  -- abstract progress whenever possible and every such realization
  -- makes concrete progress too.
  progressRealizability→haltedSoundness :
    OnBridge.ProgressPreservation → OnBridge.ProgressRealizability → HaltedSoundness
  -- Realize the alleged remaining work at this observation point.
  progressRealizability→haltedSoundness preserve advance o stop running
    with advance (observeAt o) running
  ... | y , u , p = stop (concreteState y , concreteTransition u , preserve (observeAt o) y u p)
