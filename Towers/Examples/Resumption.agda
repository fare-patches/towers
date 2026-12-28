{-
  Resuming at the meaning we just observed can require concrete
  work. The first example shows how. The second shows why taking
  an abstract step before choosing a representation is different.

  A concrete computation can set an initialization flag but cannot clear it.
  Observation accepts either value, while the loader always sets
  the flag. If the abstract computation ignores the flag, we can
  resume by setting it without changing the abstract state.

  Now make the flag visible at both levels. Setting it before we
  choose a representation means that an immediate observation
  already reports true. To start at false, resume there first and
  ask for the transition to true afterwards.

  FreshStart shows why being able to resume after every observation
  can still leave us unable to start a program from scratch.
  It also shows why a loader may start a program that a JIT
  cannot take over later.

  Finally, a one-state computation can emit an event. Every
  transition preserves the state, but only one does nothing.
-}
module Towers.Examples.Resumption where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (false; true; true≢false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span.Base as S
import Towers.Skew.Base as K
open import Towers.Appendix.ReturnCosts
open import Towers.Straight.AsSkew using (fromStraight)
open import Towers.Straight.Base
open import Towers.Straight.Realizability using (NextRealization; weakRealizabilityId)
open import Towers.Straight.Return using (returnabilityId)
open import Towers.Test using (Test; undoable; noSlack)
open import Towers.Appendix.Totality using (TotalObservationReachability)
open import Towers.Examples.Fixtures.Return using (Bottom; Label)
open import Towers.Examples.Fixtures.Events using (Silent; Events)

private
  -- The bridge records the flag itself. We can observe either value,
  -- but may only resume with the flag set.
  open K.SkewImplementation
  -- Both flag values denote the same abstract state.
  machine : K.SkewImplementation Silent Bottom
  machine .bridge .S.Span.apex = Bottom
  machine .bridge .S.Span.left .Functor.F-ob _ = tt
  machine .bridge .S.Span.left .Functor.F-hom _ = tt
  machine .bridge .S.Span.left .Functor.F-id = refl
  machine .bridge .S.Span.left .Functor.F-seq _ _ = refl
  machine .bridge .S.Span.right = 𝟙⟨ Bottom ⟩
  machine .RealizationPoint = Unit
  machine .ObservationPoint = Category.ob Bottom
  machine .realizeAt _ = true
  machine .observeAt c = c


-- Either concrete state can be inspected immediately.
observeNow : TotalObservationReachability machine (λ _ → Unit)
-- Use the current bit and an empty continuation.
observeNow {z = c} _ _ = c , (λ x → x) , tt

-- Setting the flag is a bridge transition with no abstract effect.
resume : Resume.StrongSpotTrip machine (λ _ → Unit)
-- Advance to true while keeping the sole abstract state fixed.
resume c = tt , (λ _ → tt) , tt , refl , refl

-- Reading the initialized flag uses the identity of the bridge.
readBack : Report.StrongSpotTrip machine (λ _ → Unit)
-- Use true at both ends of the bridge run.
readBack _ = true , (λ x → x) , tt , refl , refl

-- An irreversible abstract prefix. The realization sets the flag
-- before reporting it. There is no suffix back to false.
private
  flags = idImpl Bottom
  -- Allow even an irreversible step before crossing.
  anyStep : Test Bottom
  anyStep _ = Unit

  -- Start at false but choose the representative at true.
  setFlag : NextRealization flags anyStep false
  setFlag = true , (λ _ → tt) , tt

  report = returnabilityId Bottom anyStep tt

-- After the irreversible prefix the next report already says true.
reportsSetFlag : (report (setFlag .fst) (Category.id Bottom)) .fst ≡ true
-- The identity observer reports its starting point.
reportsSetFlag = refl

-- Alternatively resume at false, then carry out the pending request.
resumeSetsFlag : (weakRealizabilityId Bottom false {true} (λ _ → tt)) .fst ≡ true
-- The identity layer executes that request exactly.
resumeSetsFlag = refl

-- A loader accepts initialized programs. The interpreter can start
-- earlier, before the program has set its initialization flag.
module FreshStart where
  private
    -- The machine can only be entered or inspected with the flag set.
    initialized : K.SkewImplementation Bottom Bottom
    initialized .bridge = flags
    initialized .RealizationPoint = Unit
    initialized .ObservationPoint = Unit
    initialized .realizeAt _ = true
    initialized .observeAt _ = true

    -- A fresh program starts with the flag clear.
    initial : Category.ob Bottom → Type₀
    initial a = a ≡ false

    -- Select runs that have already completed initialization.
    ready : Test Bottom
    ready {_} {z} _ = Label z

  -- After initialization we can cross immediately, even if the
  -- program started before the first possible observation.
  startWhenReady : K.RealizationReachability initialized ready (noSlack Bottom)
  startWhenReady {z = true} _ _ = tt , Category.id Bottom , refl , refl
  startWhenReady {z = false} _ ()

  -- The flag stays set after any observation, so we can resume at once.
  resumeNow : K.RealizationReachability initialized (K.fromObservation initialized) (noSlack Bottom)
  resumeNow {z = z} f (_ , p) = startWhenReady f (f (subst Label p tt))

  -- With a fresh start even the empty run must be covered. Its end
  -- still has the flag clear, so the same guarantee is impossible.
  cannotStartNow : K.RealizationReachabilityFrom initialized initial (noSlack Bottom) → ⊥
  cannotStartNow reach with reach {false} (Category.id Bottom) refl
  ... | _ , _ , p , _ = true≢false p

  -- Allow initialization as slack and we may ask to cross at any time.
  startWithSlack : K.RealizationReachabilityFrom initialized initial anyStep
  startWithSlack _ _ = tt , (λ _ → tt) , tt

  private
    -- Now allow entry only before initialization.
    entryOnly : K.SkewImplementation Bottom Bottom
    entryOnly = record initialized { realizeAt = λ _ → false }

    -- The loader is called only on the empty run at a fresh start.
    atEntry : Test Bottom
    atEntry {a} f = initial a × noSlack Bottom f

  -- The flag is still clear, so we can load immediately.
  loadNow : K.RealizationReachability entryOnly atEntry (noSlack Bottom)
  loadNow {z = false} _ _ = tt , Category.id Bottom , refl , refl
  loadNow {z = true} _ (p , q , _) = Cubical.Data.Empty.rec (true≢false (q ∙ p))

  -- Let the interpreter set the flag. No amount of slack can clear it.
  cannotTakeOver : K.RealizationReachabilityFrom entryOnly initial anyStep → ⊥
  cannotTakeOver jit with jit {false} {true} (λ _ → tt) refl
  ... | _ , clear , _ = clear tt

-- Suppose resuming must emit a notification. In Events, false
-- denotes the event and true the identity. Both end at tt.
private
  notifications = idImpl Events
  layer = fromStraight notifications

  -- Require a notification even though the endpoint remains unchanged.
  notify : Test Events
  notify f = f ≡ false

-- We are already back at the original state. No subsequent
-- transition can erase the notification from the run.
notificationNotUndoable : undoable Events {tt} {tt} false → ⊥
-- The event absorbs every suffix.
notificationNotUndoable (g , eq) = true≢false (sym eq)

-- The state is unchanged. An ordinary return can faithfully report
-- the notification if both budgets permit it.
notifyAtSameState : Resume.SameStateSpotTrip layer notify
-- Use the event itself as the loop at the sole state.
notifyAtSameState o = o , refl , false , refl

-- A return that may report the event can satisfy both tests.
notifyOnReturn : Resume.SpotTrip layer notify notify
-- Take the event in the bridge and on both sides.
notifyOnReturn o = o , false , refl , refl

-- To resume strongly the same witness transition g would have to
-- be both the abstract identity and the concrete notification.
noSilentNotification : Resume.StrongSpotTrip layer notify → ⊥
-- The two projections of g coincide, forcing true to equal false.
noSilentNotification resume with resume tt
... | r , g , emitted , p , q = true≢false (sym q ∙ emitted)
