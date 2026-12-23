{-
  Omission violates fullness. The only state is observable and the
  concrete leg is faithful, but the event has no lift.
-}
module Towers.Examples.Omission where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Data.Unit using (Unit; tt; tt*)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Sigma using (fst; snd; _,_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Towers.Bridge using (Bridge)
open import Cubical.Categories.Functor.Properties using (isFullyFaithful→Full)
open import Towers.Straight.Return using (CrossingPointReachability)
open import Towers.Straight.Observability using (Observability)
open import Towers.Examples.Fixtures.Events

private
  -- Include only the empty transition of Events.
  includeId : Functor Silent Events
  includeId .Functor.F-ob x = x
  includeId .Functor.F-hom _ = true
  includeId .Functor.F-id = refl
  includeId .Functor.F-seq _ _ = refl

  -- The bridge represents the sole state but records no event.
  silentOnly : Bridge Silent Events
  silentOnly = S.span Silent 𝟙⟨ Silent ⟩ includeId

-- Two lifts of the same run agree whenever they exist.
faithful : Functor.isFaithful includeId
-- There is only one bridge transition.
faithful _ _ _ _ _ = refl

-- The event itself has no lift.
missing : Functor.isFull includeId → ⊥
-- Its image would have to be both true and false.
missing all = PT.rec isProp⊥ (λ w → true≢false (w .snd)) (all tt tt false)

-- Faithfulness alone therefore falls short of full faithfulness.
notFullyFaithful : Functor.isFullyFaithful includeId → ⊥
-- Extract fullness and ask for the missing event.
notFullyFaithful h = missing (isFullyFaithful→Full {F = includeId} h)

-- No continuation can undo the missing event.
crossingPointReachable : CrossingPointReachability silentOnly (λ _ → Unit)
-- Stay at the only point, regardless of the run just taken.
crossingPointReachable x f = tt , true , tt

-- Reachability alone does not explain the observed run.
noObservability : Observability silentOnly (λ _ → Unit) → ⊥
-- Once emitted, the event survives every continuation.
noObservability recover with recover tt {tt} false
... | _ , _ , _ , _ , eq = true≢false eq

-- Give both computations the same visible event. Each can match
-- the other's event exactly. The bridge still records only the
-- identity, so its concrete leg still fails fullness.
open import Towers.Appendix.Simulation using (Bisimulation; SplitSimulation; splitSimulation→simulation)
open import Towers.Straight.Interpretability using (WeakInterpretability)

-- Use the same incomplete bridge between two copies of Events.
silentBridge : Bridge Events Events
silentBridge = S.span Silent includeId includeId

-- Matching needs no record of the move in this bridge.
chooseMatch : SplitSimulation silentBridge (λ f → f) (λ f → f)
-- Answer each event with itself.
chooseMatch x f = tt , refl , f , refl

-- Both directions of simulation hold.
matchingEvents : Bisimulation silentBridge (λ f → f) (λ f → f)
-- The legs coincide, so the same strategy works in either direction.
matchingEvents = both , both
  where both = splitSimulation→simulation silentBridge (λ f → f) (λ f → f) chooseMatch

-- Even weak interpretation would require the omitted run.
noInterpretation : WeakInterpretability silentBridge → ⊥
-- Apply missing to the concrete leg.
noInterpretation = missing

open import Towers.Straight.Realizability using (isStronglyRealizableForAllTransitions)

-- The same omission blocks exact realization on the abstract leg.
noRealization : isStronglyRealizableForAllTransitions silentBridge → ⊥
-- Request the event and inspect the projection of the proposed lift.
noRealization liftRun = PT.rec isProp⊥
  (λ { (_ , _ , _ , _ , q) → true≢false (λ i → q i) }) (liftRun tt {tt} false tt*)
