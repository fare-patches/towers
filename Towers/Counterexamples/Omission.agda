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
open import Towers.Soundness using (IsSound)
open import Towers.Structural
open import Towers.Observation using (module Observation; IsObservable)
open import Towers.Counterexamples.Effects

include-id : Functor Silent Effects
include-id .Functor.F-ob x = x
include-id .Functor.F-hom _ = true
include-id .Functor.F-id = refl
include-id .Functor.F-seq _ _ = refl

silentOnly : Implementation Silent Effects
silentOnly = S.span Silent 𝟙⟨ Silent ⟩ include-id

faithful : IsFaithful silentOnly
faithful _ _ _ _ _ = refl

missing : IsFull silentOnly → ⊥
missing all = PT.rec isProp⊥ (λ w → true≢false (w .snd)) (all tt tt false)

notSound : IsSound silentOnly → ⊥
notSound h = missing (forget-choice silentOnly
  (fullyFaithful→splitFull silentOnly (h .snd)))

-- No continuation can undo the missing event.
endpointRecovery : Observation.EndpointRecovery silentOnly (λ _ → Unit)
endpointRecovery x f = tt , true , tt

noRecovery : IsObservable silentOnly (λ _ → Unit) → ⊥
noRecovery recover with recover tt {tt} false
... | _ , _ , _ , _ , eq = true≢false eq
