{-
  Requiring the layers to agree on an intermediate state can
  eliminate every crossing. Allowing forward slack restores both
  directions, even when one layer cannot cover every input alone.

  Two flags can be set independently and never cleared. The upper
  layer uses 10. The lower layer observes at 00 and realizes at 11.
  Going up sets the first flag. Coming down sets the second.
  Compare Examples.ExactComposition.

  These first two spans for the lower layer are independent.
  They illustrate the danger of checking only the crossings.
  Even an idle concrete run from realization to observation would
  require an impossible abstract run from 11 to 00.

  We then stack two identity layers. Their shared bridge can
  account for both changes, even when one layer has reached 10
  and the other 01. Both can still reach 11.
-}
module Towers.Examples.DisjointCrossingPoints where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Categories.Category
open import Towers.Examples.Fixtures.Events using (Silent)
open import Towers.Examples.Fixtures.TwoFlags
open import Towers.Straight.Base
open import Towers.Test
open import Towers.Experiments.Independent.Pair
open import Towers.Appendix.Totality using (TotalCrossability)
open import Towers.Experiments.Independent.Trips
open import Towers.Experiments.Independent.BoundedTrips using (returnabilityCompose; BoundsTranslations; boundsTranslationsCompose)
import Towers.Experiments.Independent.WithSlack as E
open import Towers.Straight.Return using (returnableId)
open import Towers.Straight.Interpretability using (interpretabilityId)
import Towers.Skew.Base as K
import Towers.Straight.AsSkew as AsSkew
import Towers.Skew.Interpretability as I
open import Towers.Skew.Composition using (module Stack)

open JourneyPair

private
  -- The upper layer does no work in M. The lower one can represent
  -- both flag changes by the sole transition of Silent.
  realizeUpper : TransitionCorrespondence (reverseSkew upper)
  realizeUpper _ _ h _ = Category.id M {mid} ≡ h

  -- The lower relation accepts any intermediate run between its endpoints.
  realizeLower : TransitionCorrespondence (reverseSkew lower)
  realizeLower _ _ _ _ = Unit

-- Observation can set only the first flag, realization only the second.
-- The upper layer changes neither flag. The lower layer must
-- accept the combined effect of setting both flags.
private
  up down idle : Test M
  up {x} {y} _ = x .snd ≡ y .snd
  down {x} {y} _ = x .fst ≡ y .fst
  idle {x} {y} _ = x ≡ y

  module B = BudgetedPair upper lower up down

  -- Permit work that splits into an up phase followed by a down phase.
  twoFlags : Test M
  twoFlags {x} {y} h =
    Σ[ m ∈ Category.ob M ] Σ[ s ∈ M [ x , m ] ] Σ[ t ∈ M [ m , y ] ]
      up s × down t × (s ⋆⟨ M ⟩ t ≡ h)

  -- An idle suffix preserves the second flag.
  addIdle : ComposableTests {C = M} up idle up
  -- Project the endpoint equality to the second bit.
  addIdle _ _ p q = p ∙ cong snd q

  -- Both allowances together cover the composite.
  allowBoth : ComposableTests {C = M} up down twoFlags
  -- Use the actual intermediate state as the splitting point.
  allowBoth s t p q = _ , s , t , p , q , refl

  -- The outside computation has only one run.
  silent : Test Silent
  silent _ = Unit

  -- Set the first flag, going from 00 to 10.
  first : M [ (false , false) , mid ]
  first = (λ _ → tt) , (λ ())

  -- Set the second flag, going from 10 to 11.
  second : M [ mid , (true , true) ]
  second = (λ x → x) , (λ _ → tt)

-- The outside request has a realization even though neither flag
-- changes in the upper layer.
compositeRealization : ∀ o r f → Answer (reverseSkew B.composite)
  (compositeCorrespondence (reverseSkew lower) (reverseSkew upper) down up
    realizeLower realizeUpper) o r f
-- Use the identity at 10 between the two advances.
compositeRealization o r f = tt , Category.id M {mid} , refl , tt

-- The upper work is idle. Combining its allowance with up and
-- then down permits the lower layer to set both flags.
compositeRealizationIsSimple :
  BoundsTranslations (reverseSkew B.composite)
    (compositeCorrespondence (reverseSkew lower) (reverseSkew upper) down up
      realizeLower realizeUpper) silent silent
-- Combine the allowances in execution order, inserting the idle upper run.
compositeRealizationIsSimple =
  boundsTranslationsCompose (reverseSkew lower) (reverseSkew upper) down up
    realizeLower realizeUpper {silent} {idle} {up} {twoFlags} {silent}
    addIdle allowBoth (λ _ _ _ _ _ _ → tt) (λ _ _ _ _ _ _ → refl)

-- Neither individual allowance admits the entire change from 00 to 11.
neitherAllowanceAlone :
  (up (first ⋆⟨ M ⟩ second) ⊎ down (first ⋆⟨ M ⟩ second)) → ⊥
-- Each alternative would keep one changed bit fixed.
neitherAllowanceAlone (inl p) = true≢false (sym p)
neitherAllowanceAlone (inr p) = true≢false (sym p)

-- Even an unlimited prefix cannot get from 11 back to 10. Going up
-- we only encounter 00, which can reach 10 by setting the first flag.
noUpperCoverage : (S : Test M) → TotalCrossability (observe upper) S → ⊥
-- Ask for coverage at 11 and inspect the second bit.
noUpperCoverage S cover with cover (true , true)
... | _ , f , _ = f .snd tt

-- The lower layer reports only 00. It suffices to get from there
-- to 10. The impossible request to observe 11 never arises.
observeAll : TotalCrossability (observe B.composite) silent
-- Supply first as the intermediate advance.
observeAll = totalCrossabilityCompose (observe lower) (observe upper) {silent} {up}
  (λ _ → tt , tt , tt)
  (λ _ → tt , first , refl)

-- Going down we only encounter 10. It can reach 11 by setting the
-- second flag. Requiring this from 00 would exceed the allowance.
realizeAll : TotalCrossability (realize B.composite) silent
-- Supply second as the intermediate advance.
realizeAll = totalCrossabilityCompose (realize upper) (realize lower) {silent} {down}
  (λ _ → tt , tt , tt)
  (λ _ → tt , second , refl)

-- Each side sees the entire concrete computation faithfully.
-- They nevertheless disagree on the meaning of its sole state.
lowerEmbedded : E.BothLegsFullEmbeddings lower
-- Both concrete projections are identities on Silent.
lowerEmbedded = ((λ _ _ → idEquiv _ .snd) , (λ _ _ → idEquiv _ .snd)) ,
  (λ _ _ → idEquiv _ .snd) , (λ _ _ → idEquiv _ .snd)

-- Even with no work requested, reporting 00 after realizing 11
-- would have to clear both flags.
noInterpretation : (rel : TransitionCorrespondence lower) → (∀ r o f → PT.∥ Answer lower rel r o f ∥₁) → ⊥
-- Extract the forbidden change of the first bit from any answer.
noInterpretation rel exists = PT.rec isProp⊥ (λ (h , _) → h .fst tt) (exists tt tt tt)

-- Even arbitrary concrete slack cannot restore observability below.
noObservability :
  (rel : TransitionCorrespondence lower) (S : Test Silent) →
  Observability lower rel S → ⊥
-- Observe the only concrete run. Its explanation would still go from 11 to 00.
noObservability rel S report with report tt {tt} tt
... | _ , _ , _ , h , _ = h .fst tt

-- Two identity layers on M. The realization slack sets the first
-- flag. After no concrete work, observation sets the second flag.
-- The abstract effect must include both changes.
private
  flags = idImpl M
  layer = aligned flags
  module F = BudgetedPair layer layer down up

  reports = alignedCorrespondence flags

  -- Both projections of the identity bridge give the same transition.
  preserves : (P : Test M) → BoundsTranslations layer reports P P
  -- Transport the test along the equality of the two projections.
  preserves P r o h f (g , p , q) pf = subst P (sym p ∙ q) pf

  -- Allow the returning run to set the second bit.
  setSecond : Observability layer reports down
  -- Return immediately through the identity bridge.
  setSecond = returnAtSafePoint layer {reports} {down}
    (λ _ _ → idEquiv _ .snd)
    (λ r o f → f , f , refl , refl)
    (λ r {z} f → (z .fst , true) , ((λ x → x) , (λ _ → tt)) , refl ,
      ∣ (z .fst , true) , refl ∣₁)

  -- The two returns together can change both bits.
  bothFlags : Observability F.composite
    (compositeCorrespondence layer layer down up
      reports reports) idle
  bothFlags = returnabilityCompose layer layer down up
    reports reports {idle}
    setSecond
    (alignedReturnability flags {idle} (returnableId M idle refl))

  -- Begin with the first change already recorded as slack.
  initial : DirectionalSkewView.R.ob F.composite
  initial = ((((false , false) , mid) , first) , refl)

-- The composite report includes the work at both ends.
bothFlagsReported :
  let _ , _ , _ , h , _ = bothFlags initial {mid} (Category.id M)
  in h ≡ (first ⋆⟨ M ⟩ second)
-- Evaluate the chosen returns on the empty request.
bothFlagsReported = refl

private
  flagImpl = AsSkew.fromStraight flags
  bridge = Stack.stack flagImpl flagImpl down up
  -- The identity layer interprets a run by that same run.
  readLayer : I.Interpretability flagImpl
  readLayer = interpretabilityId {A = M}

-- Suppose each flag records completion of one independent task.
-- Only the first is done above (10), only the second below (01).
-- Neither state can serve as the common future. Both can reach 11.
module ParallelTasks where
  -- The other one-bit state is 01.
  other : Category.ob M
  other = false , true

  -- From 10 we cannot reach 01 without clearing the first bit.
  noResume : M [ mid , other ] → ⊥
  -- The first projection would carry evidence of true to false.
  noResume f = f .fst tt

  -- Going the other way would clear the second bit.
  noObservation : M [ other , mid ] → ⊥
  -- Apply the same argument to the second projection.
  noObservation f = f .snd tt

  open K.SkewImplementation bridge using (B; realizeAt; observeAt)

  -- Set the missing first bit at 01.
  finishFirst : M [ other , (true , true) ]
  finishFirst = (λ _ → tt) , (λ x → x)

  -- Both states can reach 11, although neither can reach the other.
  inFlight : Category.ob B
  inFlight = ((mid , other) , (true , true)) , second , finishFirst

  -- Start together at 00. While the upper layer sets the first
  -- flag and the lower sets the second, the common future advances
  -- from 00 to 11.
  start : B [ realizeAt
    ((false , false) , (false , false) , Category.id M , refl) , inFlight ]
  -- Pair the two paths to 11.
  start = ((first , ((λ ()) , (λ _ → tt))) , (first ⋆⟨ M ⟩ second)) , refl

  -- Both layers can finish. The common future already has both
  -- flags set, so it stays put as we reach the observation point.
  finish : B [ inFlight , observeAt
    ((true , true) , (true , true) , Category.id M , refl) ]
  -- The common future is already 11, so leave it fixed.
  finish = ((second , finishFirst) , Category.id M) , refl

-- Compute the answer on the composite bridge. Both lower points
-- are 10. The concrete run is idle. The abstract run goes from 00 to 11.
bothSlackTransitionsObserved :
  I.interpret bridge (I.stackInterpretability flagImpl flagImpl down up readLayer readLayer)
    (mid , (false , false) , first , refl) (mid , (true , true) , second , refl)
    (Category.id M) ≡ (first ⋆⟨ M ⟩ second)
-- Evaluate the two projections of the composite run.
bothSlackTransitionsObserved = refl

-- In F the realization slack sets the first flag and the observation
-- slack the second. The same allowance covers every idle transition.
bothSlackTransitionsBounded :
  BoundsTranslations F.composite
    (compositeCorrespondence layer layer down up reports reports) idle twoFlags
-- Compose the translation bounds, allowing both changes.
bothSlackTransitionsBounded = boundsTranslationsCompose layer layer down up
  reports reports {idle} {idle} {up} {twoFlags} {twoFlags}
  addIdle allowBoth (preserves twoFlags) (preserves idle)
