{-
  Can the concrete computation still do the work that remains?
  Parity tests preservation of running under composition. The
  remaining examples ask what a concrete halt tells us.
-}
module Towers.Examples.Progress where

-- Both layers let a running computation resume after any prefix.
-- Straight composition loses this guarantee as soon as the clocks
-- need to advance. The skew stack can round up to an even tick.
module Parity where
  open import Cubical.Foundations.Prelude hiding (lower)
  open import Cubical.Data.Sigma
  open import Cubical.Data.Unit using (tt; tt*)
  open import Cubical.Data.Empty using (⊥)
  open import Cubical.Data.Nat using (suc)
  open import Cubical.Data.Nat.Order
  open import Cubical.Categories.Category
  open import Towers.Straight.Base
  open import Towers.Examples.Fixtures.Parity
  open import Towers.Liveness.Progress using (module JourneyProgress)
  open import Towers.Test using (Test; anyTransition)
  open import Towers.Straight.AsSkew using (fromStraight)
  open import Towers.Skew.Composition using (module Stack)
  import Towers.Skew.Progress as SP
  import Towers.Skew.Base as SB

  -- The upper layer preserves the ability to make abstract progress
  -- however far the intermediate computation has advanced.
  upperPreservesRunning : JourneyProgress.RunningPreservation upper P
  -- Choose an even tick at or beyond n and take its successor.
  upperPreservesRunning x _ {n} f with evenAtLeast n
  ... | k , e , p =
    ((suc k , e) , ≤-suc (≤-trans f p) , ≤-suc p , tt* , isProp≤ _ _) ,
    suc-≤-suc (≤-trans f p)

  -- The lower layer can still accomplish intermediate progress after any concrete prefix.
  lowerPreservesRunning : JourneyProgress.RunningPreservation lower Q
  -- Advance two more ticks from the end of the prefix.
  lowerPreservesRunning x _ {n , e} f =
    ((suc (suc n) , e) , ≤-suc (≤-suc f) , ≤-suc ≤-sucℕ , tt* , isProp≤ _ _) ,
    suc-≤-suc (suc-≤-suc f)

  -- Both layers preserve Running, yet their straight composite fails to do so.
  runningPreservationFails : JourneyProgress.RunningPreservation (upper I⋆ lower) P → ⊥
  -- Ask at zero, before any concrete step. Returning at zero makes
  -- no progress, and a later return would require an odd tick to be even.
  runningPreservationFails keep with keep start
    ((1 , tt) , zero-≤ , ≤-refl) (Category.id C)
  ... | (y , _) , p = onlyZero y p

  -- Allow the lower layer to round an intermediate request up to an
  -- even tick. The two layers then need never synchronize again.
  module _ (up : Test M) where
    private
      module K = Stack (fromStraight upper) (fromStraight lower) up (anyTransition M)

      -- Every concrete run ends at an even tick and can be observed immediately.
      observeEven : SB.Observability (fromStraight lower) (λ {x} {y} → anyTransition C {x} {y})
      -- The endpoint already carries evidence of evenness.
      observeEven x {z} f = z , f , ≤-refl , tt* , isProp≤ _ _

      -- Every intermediate request can be realized with unrestricted slack.
      roundUp : SB.Realizability (fromStraight lower) (anyTransition M)
      -- Continue from the requested tick to an even tick.
      roundUp x {n} f with evenAtLeast n
      ... | k , e , p = (k , e) , ≤-trans f p , p , tt* , isProp≤ _ _

    -- After any concrete prefix from a realization point, the stack
    -- can still account for abstract progress and support resumption.
    skewPreservesRunning : SP.RunningPreservation K.stack P
    -- The upper layer returns to a realization point. The lower layer
    -- observes its current tick and realizes the requested continuation.
    skewPreservesRunning = SP.runningPreservationCompose (fromStraight upper)
      (fromStraight lower) up (anyTransition M) P
      (SP.returnToRealization (fromStraight upper) P upperPreservesRunning)
      observeEven roundUp

{-
  A computation that never halts satisfies halted soundness even
  if it spins forever without accomplishing any abstract work.
  A halt may also occur where we cannot observe it. Even when
  every observation reports halting correctly, we still need a
  way to reach an observation point.

  A compiler may eliminate all the work. EliminatedWork shows how
  changing only the crossing points lets us report the completed
  result even when the concrete computation never takes a step.

  Even a unique translation of runs in both directions can miss
  a premature halt. If we represent only the clear flag, every
  run between represented states translates perfectly. Setting
  the flag requires a destination we never supplied.
-}
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Categories.Category using (Category; _[_,_])
open import Cubical.Data.Empty using (⊥; rec)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma
open import Towers.Examples.Fixtures.Return
open import Towers.Straight.Base
import Cubical.Categories.Span as S
open import Towers.Liveness
open import Towers.Test using (undoable; anyTransition)
open import Towers.Straight.Return using (Recovery)
open import Towers.Straight.Observability using (Observability)
open import Towers.Straight.Progress using (module StraightProgress)

private
  -- The abstract computation never makes progress. The only concrete
  -- step reaches an invisible halted state. RunningPreservation is vacuous.
  abstractMotion : Progress Middle ℓ-zero
  abstractMotion .Progress.isProgress _ = ⊥
  abstractMotion .Progress.idIsNotProgress x = x
  abstractMotion .Progress.transˡ _ _ x = x
  abstractMotion .Progress.transʳ _ _ x = x

  -- Only setting a previously clear flag counts as progress.
  strict : Progress Bottom ℓ-zero
  strict .Progress.isProgress {a} {b} _ = (Label a → ⊥) × Label b
  strict .Progress.idIsNotProgress (n , p) = n p
  strict .Progress.transˡ f g (n , p) = (λ x → n (f x)) , p
  strict .Progress.transʳ f g (n , p) = n , g p

  module Composite = StraightProgress (upper I⋆ lower) abstractMotion strict

-- The premise asks for abstract progress. abstractMotion makes
-- that premise impossible, regardless of what happens below.
preservesRunning : Composite.RunningPreservation
-- There is no possible first abstract advance.
preservesRunning _ (_ , _ , ())

-- Every represented abstract state has already halted.
soundAtEveryPoint : Composite.HaltedSoundness
soundAtEveryPoint _ _ (_ , _ , ())

-- Setting the flag from start reaches true. It cannot be set again.
stoppedAtTrue : Bottom [ Bridge.concreteState (upper I⋆ lower) start , true ] ×
  Progress.Halted strict true
stoppedAtTrue = (λ _ → tt) , λ { (_ , _ , n , _) → n tt }

-- Even unlimited slack cannot get us to an observation point.
unobservableStop : Recovery (upper I⋆ lower) (anyTransition Bottom) true → ⊥
unobservableStop (((_ , false) , _) , k , _) = k tt
unobservableStop (x@((_ , true) , _) , _) = invisible (x , refl)

-- The upper layer alone can clear the flag to observe and then
-- restore it. Neither change counts as progress in Middle.
observeAndUndo : Observability upper (λ {x} {y} → undoable Middle {x} {y})
-- Return to false and keep the reverse move as the undo.
observeAndUndo x f =
  (false , tt) , (λ _ → tt) , (λ _ → tt) , ((λ _ → tt) , refl) , refl

-- In the upper layer true is still outside the interface.
haltedOutsideSafePoints : Bridge.Observations upper true → ⊥
haltedOutsideSafePoints ((y , v) , q) = subst Visible q v

private module Upper = StraightProgress upper abstractMotion abstractMotion

-- Here the flag can be cleared. The trip returned by the observer
-- reports an abstract halt even when we interrupted between safe points.
observeHalt : (x : Bridge.B.ob upper) {z : Bool}
  (f : Middle [ Bridge.concreteState upper x , z ]) → Progress.Halted abstractMotion z →
  Progress.Halted abstractMotion (Bridge.abstractState upper (fst (observeAndUndo x {z} f)))
observeHalt x {z} f stop with observeAndUndo x {z} f
... | o , _ , k , _ = Upper.haltedSound (λ { _ _ (_ , _ , ()) }) {z} stop o k

-- The concrete event is always enabled, so halted soundness holds
-- vacuously. Its abstract effect is always the identity.
open import Towers.Examples.Fixtures.Events using (Events)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Bool using (true≢false)
open import Cubical.Categories.Functor.Base using (Functor; 𝟙⟨_⟩)

private
  -- No factorization of the identity contains the idempotent event.
  event : Progress Events ℓ-zero
  event = eventProgress Events (λ f → f ≡ false) exclude 0
    where
    -- No factorization of the empty run contains an event.
    exclude : ∀ {x} →
      ContainsAtLeast Events (λ f → f ≡ false) 1
        (Category.id Events {x}) → ⊥
    -- An event in either the prefix or the selected position forces
    -- the composite to record an event.
    exclude (_ , _ , false , _ , _ , _ , _ , p) = true≢false (sym p)
    exclude (_ , _ , true , false , _ , _ , _ , p) = true≢false (sym p)
    exclude (_ , _ , true , true , _ , _ , p , _) = true≢false p

  -- One occurrence already counts as concrete progress.
  tick : Progress.isProgress event {tt} {tt} false
  -- Count the event with an empty prefix and suffix.
  tick = containsStep Events (λ f → f ≡ false) {tt} {tt} false refl

  -- Every tick leaves the abstract flag clear.
  spin : StraightImplementation Bottom Events
  spin .S.Span.apex = Events
  spin .S.Span.right = 𝟙⟨ Events ⟩
  spin .S.Span.left .Functor.F-ob _ = false
  spin .S.Span.left .Functor.F-hom _ x = x
  spin .S.Span.left .Functor.F-id = refl
  spin .S.Span.left .Functor.F-seq _ _ = refl

  module Spin = StraightProgress spin strict event

-- Another concrete tick is always possible. The abstract flag can
-- always be set, but no concrete run ever sets it.
spinRunningSound : Spin.RunningSoundness
-- The abstract flag could be set, regardless of which tick we saw.
spinRunningSound x _ = true , (λ ()) , (λ x → x) , tt

-- That possible abstract advance has no bridge run.
spinCannotAdvance : Spin.ProgressRealizability → ⊥
-- Every bridge endpoint still denotes false.
spinCannotAdvance advance with advance tt (true , (λ ()) , (λ x → x) , tt)
... | _ , _ , _ , impossible = impossible

-- Every concrete halt would imply an abstract halt.
haltedSound : Spin.HaltedSoundness
-- A further tick contradicts the premise.
haltedSound x stop = Cubical.Data.Empty.rec (stop (tt , false , tick))

-- The ability to keep ticking does not preserve the ability to set the flag.
spinViolatesRunningPreservation : Spin.RunningPreservation → ⊥
-- Even the empty prefix would require the missing advance.
spinViolatesRunningPreservation keep =
  spinCannotAdvance (ProgressLaws.runningPreservation→progressRealizability spin strict keep)

open import Towers.Straight.Liveness using (Liveness)

-- The family containing every transition can always take another event.
spinIsNotLive : Liveness spin strict event → ⊥
-- Ask for progress on this family. No prefix ends with the flag set.
spinIsNotLive live with live tt (λ _ → Unit) tt
                     (λ _ _ → tt , false , tick , tt)
... | _ , _ , _ , (_ , progress) = progress

open import Cubical.Categories.Instances.FullSubcategory
  using (FullSubcategory; FullInclusion)
open import Cubical.Foundations.Equiv using (idEquiv)

-- Only false is represented. All transitions between represented states
-- translate exactly, but the abstract step to true has nowhere to go.
module StoppedMachine where
  stopped = FullSubcategory Bottom Visible

  -- Restrict the concrete computation to the clear flag.
  stuck : StraightImplementation Bottom stopped
  stuck = S.span stopped (FullInclusion _ _) (𝟙⟨ stopped ⟩)

open StoppedMachine

-- Every concrete run has a unique lift between its given endpoints.
stuckFullyFaithful : Functor.isFullyFaithful (StraightImplementation.concreteLeg stuck)
-- The concrete projection is the identity.
stuckFullyFaithful _ _ = idEquiv _ .snd

-- At false the concrete computation has nowhere to go. The
-- abstract computation can still set the flag, so its only
-- possible interpretation cannot be halted.
stuckStopsTooSoon : (D : Progress stopped ℓ-zero) →
  StraightProgress.HaltedSoundness stuck strict D → ⊥
-- At the shared point the concrete halt contradicts the possible set.
stuckStopsTooSoon D sound =
  sound (false , tt) halted (true , (λ ()) , (λ x → x) , tt)
  where
  -- The concrete computation has halted under any progress test.
  halted : Progress.Halted D (false , tt)
  -- The only possible destination is false and every run there is idle.
  halted ((true , ()) , f , p)
  halted ((false , tt) , f , p) = Progress.idIsNotProgress D
    {false , tt} (subst (Progress.isProgress D {false , tt} {false , tt})
      (funExt (λ ())) p)

-- Both legs are fully faithful. Even ignoring every visible effect,
-- there is no matching move for setting the flag.
open import Towers.Appendix.Simulation
open import Towers.Straight.Interpretability using (FaithfulInterpretability)
open import Cubical.Data.Empty using (isProp⊥)
import Cubical.HITs.PropositionalTruncation as PT

-- A unique lift in each direction still presupposes two represented endpoints.
stuckFaithfulBothWays : FaithfulInterpretability stuck × FaithfulInterpretability (S.converseSpan stuck)
-- The full inclusion retains every transition between visible states.
stuckFaithfulBothWays = stuckFullyFaithful , λ _ _ → idEquiv _ .snd

-- Matching visible effects alone cannot repair a missing destination.
stuckNotBisimilar : Bisimulation stuck (λ _ → tt) (λ _ → tt) → ⊥
-- Challenge the concrete side to match the transition to true.
stuckNotBisimilar (forth , _) = PT.rec isProp⊥
  (λ { ((b , visible) , p , _) → subst Visible p visible })
  (forth (false , tt) {true} (λ ()))

-- One event can be factored into any positive number of events.
-- Consequently no natural number assigned to that transition can
-- bound all its factorizations.
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; <-irrefl)

-- The same event can be factored into any positive number of ticks.
repeated : ∀ n → ContainsAtLeast Events (λ f → f ≡ false) (suc n) {tt} {tt} false
-- Append another tick. Idempotence leaves the composite unchanged.
repeated zero = tick
repeated (suc n) = addStep Events (λ f → f ≡ false) {f = false} false (repeated n) refl

-- No finite upper bound on the number of occurrences fits this run.
noFiniteCount : (m : ℕ) →
  (∀ n → ContainsAtLeast Events (λ f → f ≡ false) (suc n) {tt} {tt} false → suc n ≤ m) → ⊥
-- For a proposed bound m, exhibit m + 1 occurrences.
noFiniteCount m bound = <-irrefl (bound m (repeated m))

-- Resume with a clear flag, set it once, then observe the result.
-- Insisting on a second realization would reject this implementation
-- precisely because it has finished its only job.
module SetOnce where
  open import Cubical.Data.Unit using (tt*)
  open import Towers.Skew.Base using (SkewImplementation)
  import Towers.Skew.Progress as SP
  open import Towers.Liveness.Progress using (module JourneyProgress)

  -- Realize at false and observe at true on the identity bridge.
  flag : SkewImplementation Bottom Bottom
  flag .SkewImplementation.bridge = S.idSpan Bottom
  flag .SkewImplementation.RealizationPoint = Unit
  flag .SkewImplementation.ObservationPoint = Unit
  flag .SkewImplementation.realizeAt _ = false
  flag .SkewImplementation.observeAt _ = true

  -- Every prefix can complete the one pending task.
  completes : SP.RunningPreservation flag strict
  -- Continue to true. There is then no work left to trigger resumption.
  completes _ _ f =
    ((true , λ { (_ , _ , n , _) → rec (n tt) }) ,
     (λ ()) , (λ _ → tt) , tt* , funExt (λ ())) , ((λ x → x) , tt)

  -- Requiring a realization point after progress would fail.
  cannotResume : JourneyProgress.RunningPreservation (SkewImplementation.realize flag) strict → ⊥
  -- From the empty prefix we would have to advance and return to false.
  cannotResume keep with keep tt (true , (λ ()) , (λ x → x) , tt) (Category.id Bottom)
  ... | _ , _ , impossible = impossible

-- A compiler eliminates the only instruction, setting a flag whose
-- final value is known in advance. The concrete computation has halted
-- from the outset. Which abstract state may we report to the caller?
module EliminatedWork where
  open import Cubical.Data.Unit using (tt*; isSetUnit*)
  import Towers.Examples.Fixtures.Erasure as T
  open import Towers.Straight.Realizability using (Realizability)
  import Towers.Skew.Base as K
  open K using (SkewImplementation)
  open import Towers.Skew.Progress using (module SkewProgress)

  -- The bridge remembers the flag. Both states and every transition
  -- have the same concrete representation.
  erased : StraightImplementation Bottom T.Unit
  erased = S.converseSpan (T.implementsUnit Bottom)

  -- There is no concrete work left to do.
  idle : Progress (T.Unit {ℓ-zero}) ℓ-zero
  idle .Progress.isProgress _ = ⊥
  idle .Progress.idIsNotProgress p = p
  idle .Progress.transˡ _ _ p = p
  idle .Progress.transʳ _ _ p = p

  module E = StraightProgress erased strict idle

  -- Every abstract request is implemented by doing nothing.
  realize : Realizability erased (anyTransition Bottom)
  realize _ {y} f = y , f , Category.id Bottom , tt* , refl

  -- We can always report the starting state unchanged.
  observe : Observability erased (anyTransition T.Unit)
  observe x f = x , Category.id Bottom , refl , tt* , isSetUnit* _ _ _ _

  -- Even after any concrete prefix we can still account for the
  -- requested progress by taking the abstract transition itself.
  keepRunning : E.RunningPreservation
  keepRunning _ (y , g , p) f = (y , g , refl , tt* , isSetUnit* _ _ _ _) , p

  -- No concrete execution can supply even the first progressing step.
  live : Liveness erased strict idle
  live _ _ root more with more refl root
  ... | _ , _ , () , _

  -- Setting the flag makes abstract progress at zero concrete cost.
  losesProgress : E.ProgressPreservation → ⊥
  losesProgress keep = keep false true (λ ()) ((λ x → x) , tt)

  -- No straight implementation by Unit can both represent the initial
  -- abstract state and satisfy HaltedSoundness. The very safe point
  -- from which we start would let us observe a premature halt.
  noStraightImplementation : (I : StraightImplementation Bottom T.Unit)
    (D : Progress T.Unit ℓ-zero) → Bridge.Realizations I false →
    StraightProgress.HaltedSoundness I strict D → ⊥
  -- Every concrete transition is the identity, whatever counts as
  -- progress. Yet the abstract computation can still set the flag.
  noStraightImplementation I D (x , clear) sound =
    subst (Progress.Halted strict) clear (sound x stoppedHere)
      (true , (λ ()) , (λ x → x) , tt)
    where
    stoppedHere : Progress.Halted D (Bridge.concreteState I x)
    stoppedHere (tt* , f , p) =
      Progress.idIsNotProgress D (subst (Progress.isProgress D) (isSetUnit* _ _ f refl) p)

  -- In particular, the straight interface to our bridge fails.
  premature : E.HaltedSoundness → ⊥
  premature = noStraightImplementation erased idle (false , refl)

  -- Keep the very same bridge. Start with the flag clear and report
  -- only the completed result.
  compiled : SkewImplementation Bottom T.Unit
  compiled .SkewImplementation.bridge = erased
  compiled .SkewImplementation.RealizationPoint = Unit
  compiled .SkewImplementation.ObservationPoint = Unit
  compiled .SkewImplementation.realizeAt _ = false
  compiled .SkewImplementation.observeAt _ = true

  -- We can still observe every concrete run, now accounting for the
  -- eliminated instruction without executing any concrete work.
  result : K.Observability compiled (anyTransition T.Unit)
  result _ f = tt , (λ ()) , refl , tt* , isSetUnit* _ _ _ _

  -- Every observation now reports the completed abstract computation.
  soundResult : SkewProgress.HaltedSoundness compiled strict idle
  soundResult _ _ (_ , _ , n , _) = n tt
