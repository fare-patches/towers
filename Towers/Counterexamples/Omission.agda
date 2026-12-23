{-
  Omission violates fullness. The only state is observable and the
  concrete leg is faithful, but the event has no lift.
-}
module Towers.Counterexamples.Omission where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Data.Unit using (Unit; tt; tt*)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Sigma using (fst; snd; _,_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Towers.Implementation using (Implementation)
open import Cubical.Categories.Functor.Properties using (isFullyFaithful→Full)
open import Towers.Return using (CrossingPointReachability)
open import Towers.Straight.Observability using (Observability)
open import Towers.Counterexamples.Fixtures.Events

private
  includeId : Functor Silent Events
  includeId .Functor.F-ob x = x
  includeId .Functor.F-hom _ = true
  includeId .Functor.F-id = refl
  includeId .Functor.F-seq _ _ = refl

  silentOnly : Implementation Silent Events
  silentOnly = S.span Silent 𝟙⟨ Silent ⟩ includeId

faithful : Functor.isFaithful includeId
faithful _ _ _ _ _ = refl

missing : Functor.isFull includeId → ⊥
missing all = PT.rec isProp⊥ (λ w → true≢false (w .snd)) (all tt tt false)

notFullyFaithful : Functor.isFullyFaithful includeId → ⊥
notFullyFaithful h = missing (isFullyFaithful→Full {F = includeId} h)

-- No continuation can undo the missing event.
crossingPointReachable : CrossingPointReachability silentOnly (λ _ → Unit)
crossingPointReachable x f = tt , true , tt

noObservability : Observability silentOnly (λ _ → Unit) → ⊥
noObservability recover with recover tt {tt} false
... | _ , _ , _ , _ , eq = true≢false eq

-- Give both computations the same visible event. Each can match
-- the other's event exactly. The bridge still records only the
-- identity, so its concrete leg still fails fullness.
open import Towers.Appendix.Simulation using (Bisimulation; SplitSimulation; splitSimulation→simulation)
open import Towers.Interpretability using (WeakInterpretability)

silentBridge : Implementation Events Events
silentBridge = S.span Silent includeId includeId

chooseMatch : SplitSimulation silentBridge (λ f → f) (λ f → f)
chooseMatch x f = tt , refl , f , refl

matchingEvents : Bisimulation silentBridge (λ f → f) (λ f → f)
matchingEvents = both , both
  where both = splitSimulation→simulation silentBridge (λ f → f) (λ f → f) chooseMatch

noInterpretation : WeakInterpretability silentBridge → ⊥
noInterpretation = missing

open import Towers.Straight.Realizability using (isStronglyRealizableForAllTransitions)

noRealization : isStronglyRealizableForAllTransitions silentBridge → ⊥
noRealization liftRun = PT.rec isProp⊥
  (λ { (_ , _ , _ , _ , q) → true≢false (λ i → q i) }) (liftRun tt {tt} false tt*)
