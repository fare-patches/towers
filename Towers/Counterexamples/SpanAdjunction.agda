{-
  One abstract state has two isolated concrete representations.
  Observing and resuming the same representation is always possible.
  An ordinary span counit would identify the two representations.
  In fact the unit and counit alone force realization to be total
  and functional on states, even before imposing the triangle laws.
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
open import Cubical.Categories.Span.Map using (SpanMap; SpanIso→SpanMap)
open import Cubical.Categories.Span.Properties using (composeSpanIdL)
open import Cubical.Categories.Span.Inverse using (module Inverse)
open import Cubical.Categories.Category using (Category)
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.Resumption
open import Towers.Skew.Excursion using (ExcursionThroughAbstract)
open import Towers.Soundness.Base
open import Towers.Test
open import Towers.Counterexamples.Fixtures.Effects using (Silent)

open import Towers.Structural using (Functionality; SplitTotal)

open SkewImplementation
open SpanMap

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module R = View (realize I)
    module O = View (observe I)

  UnitCell : Type ℓ
  UnitCell = SpanMap (idImpl A) (realize I I⋆ observe I)

  CounitCell : Type ℓ
  CounitCell = SpanMap (observe I I⋆ realize I) (idImpl C)

  unit→total : UnitCell → SplitTotal (realize I)
  unit→total η a = (η .map ⟅ a ⟆) .fst .fst , λ i → η .leg₁ i ⟅ a ⟆

  -- Every realization of the observed meaning has the same state.
  returns : CounitCell → (o : O.O.ob) (r : R.O.ob) →
    O.concrete o ≡ R.φ ⟅ r ⟆ → R.concrete r ≡ O.φ ⟅ o ⟆
  returns ε o r p =
    let z = (o , r) , p
    in sym (λ i → ε .leg₂ i ⟅ z ⟆) ∙ (λ i → ε .leg₁ i ⟅ z ⟆)

  cells→functional : UnitCell → CounitCell → Functionality (realize I)
  cells→functional η ε x y p =
    let a = R.φ ⟅ x ⟆
        o = (η .map ⟅ a ⟆) .fst .snd
        q = λ i → η .leg₂ i ⟅ a ⟆
    in returns ε o x q ∙ sym (returns ε o y (q ∙ p))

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
noExcursionThroughAbstract : ExcursionThroughAbstract paired → ⊥
noExcursionThroughAbstract E =
  true≢false (ExcursionThroughAbstract.realizeTransition E true false tt)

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
  ExcursionThroughAbstract (commaAligned encoding P S) → ⊥
noCommaRealization P S p s E = true≢false
  (ExcursionThroughAbstract.realizeTransition E
    (((true , true) , refl) , s) (((tt , false) , tt) , p) tt)
