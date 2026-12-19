{-
  One abstract state has two isolated concrete representations.
  Observing and resuming the same representation is always possible.
  A counit must also get back from the other representation.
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
open import Towers.Skew.RoundTrip using (RequestExecution)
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

unitLag : (S : Test Silent) → S {tt} {tt} tt → UnitLag paired S
unitLag S small = alignedUnitLag encoding S small (λ _ → true , refl)

noCounit : CounitCell paired → ⊥
noCounit ε = true≢false (returns paired ε false true refl)

noCounitLag : (S : Test C) → CounitLag paired S → ⊥
noCounitLag S back = true≢false (back false true refl .fst)

resume : (S : Test C) → (∀ {x} → S {x} {x} refl) → Resumption paired S
resume = alignedResumption encoding

-- Even in the forward direction, specifying the destination forces
-- a conversion between the two isolated representations.
noExecution : RequestExecution paired → ⊥
noExecution E = true≢false (RequestExecution.run E true false tt)
