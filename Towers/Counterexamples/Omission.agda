{-
  Omission violates fullness. The only state is observable and the
  concrete leg is faithful, but the event has no lift.
-}
module Towers.Counterexamples.Omission where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Sigma using (snd; _,_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Towers.Implementation using (Implementation)
open import Towers.Interpretability using (isFullyFaithful)
open import Towers.Structural
open import Towers.Observation using (module RecoveryConditions; Observability)
open import Towers.Counterexamples.Fixtures.Events

private
  includeId : Functor Silent Events
  includeId .Functor.F-ob x = x
  includeId .Functor.F-hom _ = true
  includeId .Functor.F-id = refl
  includeId .Functor.F-seq _ _ = refl

  silentOnly : Implementation Silent Events
  silentOnly = S.span Silent 𝟙⟨ Silent ⟩ includeId

faithful : isFaithful silentOnly
faithful _ _ _ _ _ = refl

missing : isFull silentOnly → ⊥
missing all = PT.rec isProp⊥ (λ w → true≢false (w .snd)) (all tt tt false)

notFullyFaithful : isFullyFaithful silentOnly → ⊥
notFullyFaithful h = missing (forgetChoice silentOnly
  (fullyFaithful→splitFull silentOnly h))

-- No continuation can undo the missing event.
endpointRecovery : RecoveryConditions.EndpointRecovery silentOnly (λ _ → Unit)
endpointRecovery x f = tt , true , tt

noRecovery : Observability silentOnly (λ _ → Unit) → ⊥
noRecovery recover with recover tt {tt} false
... | _ , _ , _ , _ , eq = true≢false eq
