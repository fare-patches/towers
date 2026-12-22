{-
  A system may resume using its current representation even when
  it cannot convert to another representation of the very same
  abstract state. Requiring an ordinary adjunction of spans would
  rule out this freedom of representation.

  Experimental. The computational motivation remains insufficient.
  Open question. Which changes of representation would a bisimulation
  have to match? Compare that requirement with the adjunction of spans
  tested here.

  Let a single abstract state have two encodings, false and true,
  with no transition between them. We can observe either and resume
  in place. Asking to start in false and finish in true fails even
  when the requested abstract transition does nothing.

  The unit chooses a representation for every abstract state.
  The counit forces every realization of an observed meaning back
  to the observed concrete state. Together they force functionality
  on states before we even ask for the triangle laws. These are
  maps of spans under pullback composition, a different requirement
  from translating transitions as in Experiments.Adjunction.Base.
-}
module Towers.Experiments.Adjunction.SpanAdjunction where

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
open import Cubical.Categories.Span.Map using (SpanMap; SpanIso→SpanMap)
open import Cubical.Categories.Span.Properties using (composeSpanIdL)
open import Cubical.Categories.Span.Inverse using (module Inverse)
open import Cubical.Categories.Category using (Category)
open import Towers.Implementation
open import Towers.Experiments.Independent.Pair
open import Towers.Experiments.Independent.SpotTrip
open import Towers.Experiments.Independent.BoundedSpotTrips using (alignedStrongSpotTrip)
open import Towers.Experiments.Independent.Trips using (alignedCorrespondence)
open import Towers.Experiments.Adjunction.Excursion using (module Excursion; ExcursionThroughAbstract)
open import Towers.Test
open import Towers.Counterexamples.Fixtures.Events using (Silent)

open import Cubical.Categories.Span.Relation using (RightUnique)
open import Cubical.Categories.Functor.Modal using (SplitSurjectiveOb)

open JourneyPair
open SpanMap

module _ {ℓ} {A C : Computation {ℓ}} (I : JourneyPair A C) where
  open DirectionalSkewView I

  -- For each a, realize a and observe it back as a. The map out of
  -- the identity span supplies both witnesses.
  UnitCell : Type ℓ
  UnitCell = SpanMap (idImpl A) (realize I I⋆ observe I)

  -- Here the caller supplies the observation and the realization.
  -- Mapping their pair to the identity span identifies its endpoints.
  CounitCell : Type ℓ
  CounitCell = SpanMap (observe I I⋆ realize I) (idImpl C)

  unit→total : UnitCell → SplitSurjectiveOb (Implementation.abstractLeg (realize I))
  unit→total η a = (η .map ⟅ a ⟆) .fst .fst , λ i → η .leg₁ i ⟅ a ⟆

  -- Every realization of the observed meaning has the same state.
  counitForcesSameState : CounitCell → (o : O.ob) (r : R.ob) →
    O.abstractState o ≡ R.abstractState r → R.concreteState r ≡ O.concreteState o
  counitForcesSameState ε o r p =
    let z = (o , r) , p
    in sym (λ i → ε .leg₂ i ⟅ z ⟆) ∙ (λ i → ε .leg₁ i ⟅ z ⟆)

  cells→functional : UnitCell → CounitCell → RightUnique (realize I)
  cells→functional η ε x y p =
    let a = R.abstractState x
        o = (η .map ⟅ a ⟆) .fst .snd
        q = λ i → η .leg₂ i ⟅ a ⟆
    in counitForcesSameState ε o x q ∙ sym (counitForcesSameState ε o y (q ∙ p))

module _ {ℓ} (C : Computation {ℓ}) where
  private
    η = Inverse.inverse (composeSpanIdL (idImpl C))
    ε = SpanIso→SpanMap (composeSpanIdL (idImpl C))

  unitId : UnitCell (aligned (idImpl C))
  unitId .map = η .map
  unitId .leg₁ = η .leg₁
  unitId .leg₂ = η .leg₂

  counitId : CounitCell (aligned (idImpl C))
  counitId .map = ε .map
  counitId .leg₁ = ε .leg₁
  counitId .leg₂ = ε .leg₂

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

fullyFaithful : Functor.isFullyFaithful (Implementation.concreteLeg encoding)
fullyFaithful _ _ = idEquiv _ .snd

observable : (c : Bool) → Implementation.Observations encoding c
observable c = c , refl

-- Observe false and choose true to realize the very same meaning.
noCounit : CounitCell paired → ⊥
noCounit ε = true≢false (counitForcesSameState paired ε false true refl)

resume : (S : Test C) → (∀ {x} → S {x} {x} refl) →
  StrongSpotTrip (reverseSkew paired) (alignedCorrespondence (S.converseSpan encoding)) S
resume = alignedStrongSpotTrip (S.converseSpan encoding)

-- Even in the forward direction, specifying the destination forces
-- a conversion between the two isolated representations.
noExcursionThroughAbstract : ExcursionThroughAbstract paired → ⊥
noExcursionThroughAbstract E =
  true≢false (Excursion.takeHome E true false tt)

open import Towers.Return using (ObservabilityAndRealizability)
open import Towers.Progress.Base using (Progress; module ImplementationProgress)
open import Towers.Experiments.Independent.SlackImplementation using (withSlack)

-- Both switches can keep the current representation. Neither gives
-- permission to change it to a specified destination.
switches : (P : Test Silent) (S : Test C) →
  P {tt} {tt} tt → (∀ {x} → S {x} {x} refl) →
  ObservabilityAndRealizability encoding P S
switches P S p s .fst x {z} f =
  z , f , refl , s , sym (Category.⋆IdR C f)
switches P S p s .snd x {tt} tt = x , refl , tt , p , refl

haltedSound : (DA : Progress Silent ℓ-zero) (DC : Progress C ℓ-zero) →
  ImplementationProgress.HaltedSoundness encoding DA DC
haltedSound DA DC x {z} f terminal =
  (z , refl) , λ { (tt , tt , p) → Progress.idIsNotProgress DA {tt} p }

-- Allowing simple prefixes still includes the two zero-slack endpoints.
noExcursionWithSlack : (P : Test Silent) (S : Test C) →
  P {tt} {tt} tt → S {true} {true} refl →
  ExcursionThroughAbstract (withSlack paired P S) → ⊥
noExcursionWithSlack P S p s E = true≢false
  (Excursion.takeHome E
    (((true , true) , refl) , s) (((tt , false) , tt) , p) tt)
