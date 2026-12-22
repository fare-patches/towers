{-
  Even exact recovery in both directions permits the premature
  stop proved in Counterexamples.TerminationSoundness.stuckStopsTooSoon.

  Experimental. The computational motivation remains insufficient.
  Open question. Can a bisimulation relating the initial states survive
  the missing destination in this example? Compare matching every
  outgoing transition with recovery at fixed endpoints.
-}
module Towers.Experiments.Adjunction.TerminationSoundness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Sigma
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base using (idTrans)
open import Towers.Counterexamples.Fixtures.Return using (Bottom)
open import Towers.Counterexamples.TerminationSoundness using (module StoppedMachine; stuckFullyFaithful)
open StoppedMachine
open import Towers.Experiments.Independent.Pair using (aligned)
open import Towers.Skew.Slack using (identitySlack)
open import Towers.Experiments.Adjunction.Base using (AdjunctionUpToSimple)
open import Towers.Experiments.Adjunction.AlignedAdjunction using (alignedAdjunction)

stuckAdjunction : AdjunctionUpToSimple (aligned stuck)
  (identitySlack Bottom) (λ {x} {y} → identitySlack stopped {x} {y})
  (𝟙⟨ stopped ⟩) (idTrans (𝟙⟨ stopped ⟩))
stuckAdjunction = alignedAdjunction stuck stuckFullyFaithful
  (𝟙⟨ stopped ⟩) (idTrans (𝟙⟨ stopped ⟩))
  (λ _ _ → idEquiv _ .snd) _ _ (λ _ → refl , refl) (λ _ → refl , refl)
