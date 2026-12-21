{-
  Start at home in the abstract computation. Returning after a
  realization means observing. Exchange the computations and
  returning after an observation means realizing.

  For example, we may finish a machine store before observing or
  finish a source statement before resuming on the machine.
  Towers.Trips supplies the same return rules in either direction.
  Here we specify what counts as a translation for excursions,
  aligned implementations and stacks of skew implementations.
-}
module Towers.Skew.Trips where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
import Towers.Trips as Trips
import Towers.Observation.Base as Aligned
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Skew.Base
open import Towers.Skew.Excursion
open import Towers.Skew.Budget using (module Budgeted)

open SkewImplementation
open Excursion using (takeHome)

module _ {ℓ} {Home Away : Computation {ℓ}} (I : SkewImplementation Home Away) where
  -- TODO What witness should relate TransitionCorrespondence to O and R?
  -- Suppose both spans preserve the parity of an observable event.
  -- A mixed translation could still flip the parity on every switch,
  -- announcing “I know you took a trip” even when nothing happened.
  -- Two flips cancel, so even associative stitching can miss the lie.
  -- We want to rule out such extra events while allowing the work
  -- recorded by explicit slack. Check the proposed witness on aligned
  -- layers and show how to compose it when safe points differ.
  open Trips.Along (going I) (coming I) public

  -- An excursion supplies its own test for a correct answer.
  excursionCorrespondence : Excursion I → TransitionCorrespondence
  excursionCorrespondence E x y h f = E .takeHome x y f ≡ h

  -- Q says how short the chosen transition h at home must be.
  -- It applies to the translation of the entire transition d away,
  -- including recovery. Other translations of d may exceed the budget.
  withShortTranslation : TransitionCorrespondence → Test Home → TransitionCorrespondence
  withShortTranslation rel Q x y h d = Q h × rel x y h d

-- After a realization, observation brings us home to the abstract
-- computation. After an observation, realization brings us home
-- to the concrete computation. Only the choice of Home changes.
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  observedCorrespondence : ExcursionThroughConcrete I → TransitionCorrespondence I
  observedCorrespondence = excursionCorrespondence I

  realizedCorrespondence : ExcursionThroughAbstract I → TransitionCorrespondence (reverseSkew I)
  realizedCorrespondence = excursionCorrespondence (reverseSkew I)

  Observability : TransitionCorrespondence I → Test C → Type ℓ
  Observability = Returnability I

  Realizability : TransitionCorrespondence (reverseSkew I) → Test A → Type ℓ
  Realizability = Returnability (reverseSkew I)

open Aligned public using (alignedCorrespondence)
    renaming (toShared to alignedReturnability; fromShared to returnabilityFromAligned)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  alignedObservability : {S : Test C} → Aligned.Observability I S →
    Observability (aligned I) (alignedCorrespondence I) S
  alignedObservability {S} = alignedReturnability I {S}

  observabilityFromAligned : {S : Test C} →
    Observability (aligned I) (alignedCorrespondence I) S → Aligned.Observability I S
  observabilityFromAligned {S} = returnabilityFromAligned I {S}

  alignedRealizability : {P : Test A} → Aligned.Realizability I P →
    Realizability (aligned I) (alignedCorrespondence (converseSpan I)) P
  alignedRealizability {P} = alignedReturnability (converseSpan I) {P}

  realizabilityFromAligned : {P : Test A} →
    Realizability (aligned I) (alignedCorrespondence (converseSpan I)) P →
    Aligned.Realizability I P
  realizabilityFromAligned {P} = returnabilityFromAligned (converseSpan I) {P}

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M)
         (hi : TransitionCorrespondence U)
         (lo : TransitionCorrespondence L)
         where
  private
    module B = Budgeted U L up down
    open SkewView L

  -- At realization the upper layer leaves us at r. The slack d
  -- advances the middle computation to the state realized by s.
  -- Below, lo accounts for f by a middle transition m from s to v.
  -- The slack u takes us from what v reports to what o can observe.
  -- Above, hi must account for all three parts together by h.
  compositeCorrespondence : TransitionCorrespondence B.composite
  compositeCorrespondence (((r , s) , d) , _) (((v , o) , u) , _) h f =
    Σ[ m ∈ M [ Going.homeState s , Coming.homeState v ] ]
      lo s v m f × hi r o h ((d ⋆⟨ M ⟩ m) ⋆⟨ M ⟩ u)
