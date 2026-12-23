{-
  A computation that never halts satisfies halted soundness even
  if it spins forever without accomplishing any abstract work.
  Conversely, preserving the ability to make abstract progress
  need not give us a way to report a concrete halt.

  Even a unique translation of runs in both directions can miss
  a premature halt. If we represent only the clear flag, every
  run between represented states translates perfectly. Setting
  the flag requires a destination we never supplied.
-}
module Towers.Examples.HaltedSoundness where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Empty using (⊥; rec)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Sigma
open import Towers.Examples.Fixtures.Return
open import Towers.Straight.Base
import Cubical.Categories.Span as S
open import Towers.Liveness
open import Towers.Test using (undoable)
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

-- Halted soundness would have to supply an observation of
-- the final concrete state true, which the composite lacks.
unobservableStop : Composite.HaltedSoundness → ⊥
-- Set the flag. It cannot be set again, and invisible rules out
-- the representative we would need to report the halt.
unobservableStop sound = invisible (sound start {true} (λ _ → tt)
  (λ { (_ , _ , (n , _)) → n tt }) .fst)

-- The upper layer alone can clear the flag to observe and then
-- restore it. Neither change counts as progress in Middle.
observeAndUndo : Observability upper (λ {x} {y} → undoable Middle {x} {y})
-- Return to false and keep the reverse move as the undo.
observeAndUndo x f =
  (false , tt) , (λ _ → tt) , (λ _ → tt) , ((λ _ → tt) , refl) , refl

-- The set flag is reachable and halted, yet only a clear flag is safe.
haltedOutsideSafePoints :
  StraightProgress.HaltedObservable upper abstractMotion abstractMotion → ⊥
-- Transport visibility to true along the claimed state equality.
haltedOutsideSafePoints safe with safe (false , tt) {true} (λ _ → tt) (λ { (_ , _ , p) → p })
... | (y , v) , q = subst Visible q v

-- The concrete event is always enabled, so halted soundness holds
-- vacuously. Its abstract effect is always the identity.
open import Towers.Examples.Fixtures.Events using (Events)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Bool using (true≢false)
open import Cubical.Categories.Functor.Base using (Functor; 𝟙⟨_⟩)
open import Cubical.Categories.Category using (Category)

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
haltedSound x f stop = Cubical.Data.Empty.rec (stop (tt , false , tick))

-- The ability to keep ticking does not preserve the ability to set the flag.
spinViolatesRunningPreservation : Spin.RunningPreservation → ⊥
-- Even the empty prefix would require the missing advance.
spinViolatesRunningPreservation keep =
  spinCannotAdvance (ProgressLaws.runningPreservation→progressRealizable spin strict keep)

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
-- Apply soundness to the empty run and then offer to set the flag.
stuckStopsTooSoon D sound
  with sound (false , tt) (Category.id stopped) halted
  where
  -- The concrete computation has halted under any progress test.
  halted : Progress.Halted D (false , tt)
  -- The only possible destination is false and every run there is idle.
  halted ((true , ()) , f , p)
  halted ((false , tt) , f , p) = Progress.idIsNotProgress D
    {false , tt} (subst (Progress.isProgress D {false , tt} {false , tt})
      (funExt (λ ())) p)
... | ((false , tt) , _) , stop = stop (true , (λ ()) , (λ x → x) , tt)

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
  flag .SkewImplementation.bridgeSpan = S.idSpan Bottom
  flag .SkewImplementation.RealizationPoint = Unit
  flag .SkewImplementation.ObservationPoint = Unit
  flag .SkewImplementation.realizeAt _ = false
  flag .SkewImplementation.observeAt _ = true

  -- Every prefix can complete the one pending task.
  completes : SP.RunningPreservation flag strict
  -- Continue to true. There is then no work left to trigger resumption.
  completes _ _ f =
    (true , (λ ()) , (λ _ → tt) , tt* , funExt (λ ())) ,
    ((λ x → x) , tt) , λ { (_ , _ , n , _) → rec (n tt) }

  -- Requiring a realization point after progress would fail.
  cannotResume : JourneyProgress.RunningPreservation (SkewImplementation.realize flag) strict → ⊥
  -- From the empty prefix we would have to advance and return to false.
  cannotResume keep with keep tt (true , (λ ()) , (λ x → x) , tt) (Category.id Bottom)
  ... | _ , _ , impossible = impossible
