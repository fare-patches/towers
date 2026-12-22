{-
  Two layers with no common safe point can still observe and
  realize through separate forward transitions. The composite
  can even cover all its inputs when one layer cannot cover all
  the intermediate states in isolation.

  Two flags can be set independently and never cleared. The upper
  layer uses 10 in both directions. The lower layer observes at 00
  and realizes at 11. Going up sets the first flag (00 → 10).
  Coming down sets the second (10 → 11). Even if the abstract
  computation does nothing, both changes must be accounted for.

  Both concrete legs of the lower layer are full embeddings. Yet
  even doing nothing would require an abstract transition from 11
  to 00. Even weak interpretability fails for every correspondence.

  The composite bridge stores these two slack transitions separately. Compare
  Counterexamples.ExactComposition, where equality loses both.
  Two identity layers also let us check what happens when each
  reports a different flag as set. Both can advance to 11, though
  neither can advance to the state reported by the other.
-}
module Towers.Examples.DisjointSafePoints where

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
open import Towers.Counterexamples.Fixtures.Events using (Silent)
open import Towers.Counterexamples.Fixtures.TwoFlags
open import Towers.Implementation
open import Towers.Test
open import Towers.Experiments.Independent.Pair
open import Towers.Skew.Totality
open import Towers.Experiments.Independent.Trips
open import Towers.Experiments.Independent.BoundedTrips using (returnabilityCompose; BoundsTranslations; boundsTranslationsCompose)
import Towers.Experiments.Independent.WithSlack as E
open import Towers.Return using (returnableId)
open import Towers.Interpretability using (interpretabilityId)
import Towers.Skew.Crossings as K
import Towers.Skew.Interpretability as I
open import Towers.Skew.Composition using (module Stack)

open JourneyPair

private
  -- The upper layer does no work in M. The lower one can represent
  -- both flag changes by the sole transition of Silent.
  realizeUpper : TransitionCorrespondence (reverseSkew upper)
  realizeUpper _ _ h _ = Category.id M {mid} ≡ h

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

  twoFlags : Test M
  twoFlags {x} {y} h =
    Σ[ m ∈ Category.ob M ] Σ[ s ∈ M [ x , m ] ] Σ[ t ∈ M [ m , y ] ]
      up s × down t × (s ⋆⟨ M ⟩ t ≡ h)

  addIdle : ComposableTests {C = M} up idle up
  addIdle _ _ p q = p ∙ cong snd q

  allowBoth : ComposableTests {C = M} up down twoFlags
  allowBoth s t p q = _ , s , t , p , q , refl

  silent : Test Silent
  silent _ = Unit

  first : M [ (false , false) , mid ]
  first = (λ _ → tt) , (λ ())

  second : M [ mid , (true , true) ]
  second = (λ x → x) , (λ _ → tt)

compositeRealization : ∀ o r f → Answer (reverseSkew B.composite)
  (compositeCorrespondence (reverseSkew lower) (reverseSkew upper) down up
    realizeLower realizeUpper) o r f
compositeRealization o r f = tt , Category.id M {mid} , refl , tt

-- The upper work is idle. Combining its allowance with up and
-- then down permits the lower layer to set both flags.
compositeRealizationIsSimple :
  BoundsTranslations (reverseSkew B.composite)
    (compositeCorrespondence (reverseSkew lower) (reverseSkew upper) down up
      realizeLower realizeUpper) silent silent
compositeRealizationIsSimple =
  boundsTranslationsCompose (reverseSkew lower) (reverseSkew upper) down up
    realizeLower realizeUpper {silent} {idle} {up} {twoFlags} {silent}
    addIdle allowBoth (λ _ _ _ _ _ _ → tt) (λ _ _ _ _ _ _ → refl)

neitherAllowanceAlone :
  (up (first ⋆⟨ M ⟩ second) ⊎ down (first ⋆⟨ M ⟩ second)) → ⊥
neitherAllowanceAlone (inl p) = true≢false (sym p)
neitherAllowanceAlone (inr p) = true≢false (sym p)

-- Even an unlimited prefix cannot get from 11 back to 10. Going up
-- we only encounter 00, which can reach 10 by setting the first flag.
noUpperCoverage : (S : Test M) → TotalAfter (observe upper) S → ⊥
noUpperCoverage S cover with cover (true , true)
... | z , f , _ , _ , p =
  subst (λ m → M [ (true , true) , m ]) (sym p) f .snd tt

-- The lower layer reports only 00. It suffices to get from there
-- to 10. The impossible request to observe 11 never arises.
observeAll : TotalAfter (observe B.composite) silent
observeAll = totalAfterCompose (observe lower) (observe upper) {silent} {up}
  (λ _ → tt , tt , tt , tt , refl)
  (λ _ → mid , first , refl , tt , refl)

-- Going down we only encounter 10. It can reach 11 by setting the
-- second flag. Requiring this from 00 would exceed the allowance.
realizeAll : TotalAfter (realize B.composite) silent
realizeAll = totalAfterCompose (realize upper) (realize lower) {silent} {down}
  (λ _ → tt , tt , tt , tt , refl)
  (λ _ → (true , true) , second , refl , tt , refl)

-- Each side sees the entire concrete computation faithfully.
-- They nevertheless disagree on the meaning of its sole state.
lowerEmbedded : E.BothLegsFullEmbeddings lower
lowerEmbedded = ((λ _ _ → idEquiv _ .snd) , (λ _ _ → idEquiv _ .snd)) ,
  (λ _ _ → idEquiv _ .snd) , (λ _ _ → idEquiv _ .snd)

-- Even with no work requested, reporting 00 after realizing 11
-- would have to clear both flags.
noInterpretation : (rel : TransitionCorrespondence lower) → (∀ r o f → PT.∥ Answer lower rel r o f ∥₁) → ⊥
noInterpretation rel exists = PT.rec isProp⊥ (λ (h , _) → h .fst tt) (exists tt tt tt)

noObservability :
  (rel : TransitionCorrespondence lower) (S : Test Silent) →
  Observability lower rel S → ⊥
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
  preserves P r o h f (g , p , q) pf = subst P (sym p ∙ q) pf

  setSecond : Observability layer reports down
  setSecond = returnAtSafePoint layer {reports} {down}
    (λ _ _ → idEquiv _ .snd)
    (λ r o f → f , f , refl , refl)
    (λ r {z} f → (z .fst , true) , ((λ x → x) , (λ _ → tt)) , refl ,
      ∣ (z .fst , true) , refl ∣₁)

  bothFlags : Observability F.composite
    (compositeCorrespondence layer layer down up
      reports reports) idle
  bothFlags = returnabilityCompose layer layer down up
    reports reports {idle}
    setSecond
    (alignedReturnability flags {idle} (returnableId M idle refl))

  initial : DirectionalSkewView.R.ob F.composite
  initial = ((((false , false) , mid) , first) , refl)

bothFlagsReported :
  let _ , _ , _ , h , _ = bothFlags initial {mid} (Category.id M)
  in h ≡ (first ⋆⟨ M ⟩ second)
bothFlagsReported = refl

private
  flagImpl = K.aligned flags
  bridge = Stack.stack flagImpl flagImpl down up
  readLayer = I.bridgeInterpretability flagImpl (interpretabilityId {A = M})

-- Suppose each flag records completion of one independent task.
-- Only the first is done above (10), only the second below (01).
-- Neither state can serve as the common future. Both can reach 11.
module ParallelTasks where
  other : Category.ob M
  other = false , true

  noResume : M [ mid , other ] → ⊥
  noResume f = f .fst tt

  noObservation : M [ other , mid ] → ⊥
  noObservation f = f .snd tt

  open K.SkewImplementation bridge using (B; atPoint)

  finishFirst : M [ other , (true , true) ]
  finishFirst = (λ _ → tt) , (λ x → x)

  inFlight : Category.ob B
  inFlight = ((mid , other) , (true , true)) , second , finishFirst

  -- Start together at 00. While the upper layer sets the first
  -- flag and the lower sets the second, the common future advances
  -- from 00 to 11.
  start : B [ atPoint K.realization
    ((false , false) , (false , false) , Category.id M , refl) , inFlight ]
  start = ((first , ((λ ()) , (λ _ → tt))) , (first ⋆⟨ M ⟩ second)) , refl

  -- Both layers can finish. The common future already has both
  -- flags set, so it stays put as we reach the observation point.
  finish : B [ inFlight , atPoint K.observation
    ((true , true) , (true , true) , Category.id M , refl) ]
  finish = ((second , finishFirst) , Category.id M) , refl

-- Compute the answer on the composite bridge. Both lower points
-- are 10. The machine does nothing, but the source goes from 00 to 11.
bothSlackTransitionsObserved :
  I.interpret bridge (I.stackInterpretability flagImpl flagImpl down up readLayer readLayer)
    (mid , (false , false) , first , refl) (mid , (true , true) , second , refl)
    (Category.id M) ≡ (first ⋆⟨ M ⟩ second)
bothSlackTransitionsObserved = refl

-- In F the realization slack sets the first flag and the observation
-- slack the second. The same allowance covers every idle transition.
bothSlackTransitionsBounded :
  BoundsTranslations F.composite
    (compositeCorrespondence layer layer down up reports reports) idle twoFlags
bothSlackTransitionsBounded = boundsTranslationsCompose layer layer down up
  reports reports {idle} {idle} {up} {twoFlags} {twoFlags}
  addIdle allowBoth (preserves twoFlags) (preserves idle)
