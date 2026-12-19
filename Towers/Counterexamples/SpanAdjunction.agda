{-
  One abstract state has two isolated concrete representations.
  Observing and resuming the same representation is always possible.
  A span counit would identify the two representations.
-}
module Towers.Counterexamples.SpanAdjunction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.HLevels using (isSet→isGroupoid)
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; true≢false; isSetBool)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Discrete using (DiscreteCategory)
import Cubical.Categories.Span.Base as S
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.Adjunction
open import Towers.Skew.Resumption
open import Towers.Skew.Realization using (TransitionRealization)
open import Towers.Soundness.Base
open import Towers.Test
open import Towers.Counterexamples.Fixtures.Effects using (Silent)

private
  C = DiscreteCategory (Bool , isSet→isGroupoid isSetBool)

  encoding : Implementation Silent C
  encoding .S.Span.apex = C
  encoding .S.Span.right = 𝟙⟨ C ⟩
  encoding .S.Span.left .Functor.F-ob _ = tt
  encoding .S.Span.left .Functor.F-hom _ = tt
  encoding .S.Span.left .Functor.F-id = refl
  encoding .S.Span.left .Functor.F-seq _ _ = refl

  paired = aligned encoding

sound : isSound encoding
sound .fst _ _ = idEquiv _ .snd
sound .snd _ _ = idEquiv _ .snd

observable : (c : Bool) → View.ObservationWitness encoding c
observable c = c , refl

noCounit : CounitCell paired → ⊥
noCounit ε = true≢false (returns paired ε false true refl)

resume : (S : Test C) → (∀ {x} → S {x} {x} refl) → Resumption paired S
resume = alignedResumption encoding

-- Even in the forward direction, specifying the destination forces
-- a conversion between the two isolated representations.
noTransitionRealization : TransitionRealization paired → ⊥
noTransitionRealization E =
  true≢false (TransitionRealization.realizeTransition E true false tt)

open import Cubical.Categories.Category using (Category)
open import Towers.Observation.Base using (ObservabilityAndRealizability)
open import Towers.Progress.Base using (Progress; module Dynamics)
open import Towers.Skew.Alignment using (commaAligned)

-- Both switches can keep the current representation. Neither gives
-- permission to change it to a specified destination.
switches : (P : Test Silent) (S : Test C) →
  P {tt} {tt} tt → (∀ {x} → S {x} {x} refl) →
  ObservabilityAndRealizability encoding P S
switches P S p s .fst x {z} f =
  z , f , refl , s , sym (Category.⋆IdR C f)
switches P S p s .snd x {tt} tt = x , refl , tt , p , refl

terminationSound : (DA : Progress Silent ℓ-zero) (DC : Progress C ℓ-zero) →
  Dynamics.TerminationSoundness encoding DA DC
terminationSound DA DC x {z} f terminal =
  (z , refl) , λ { (tt , tt , p) → Progress.idIsNotProgress DA {tt} p }

-- Allowing simple prefixes still includes the two zero-lag endpoints.
noCommaRealization : (P : Test Silent) (S : Test C) →
  P {tt} {tt} tt → S {true} {true} refl →
  TransitionRealization (commaAligned encoding P S) → ⊥
noCommaRealization P S p s E = true≢false
  (TransitionRealization.realizeTransition E
    (((true , true) , refl) , s) (((tt , false) , tt) , p) tt)
