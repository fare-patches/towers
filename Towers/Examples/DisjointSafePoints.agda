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

  The comma composite stores these two slack transitions separately. Compare
  Counterexamples.ExactComposition, where equality loses both.
  The last example uses two identity layers to check that reporting
  the effect of an immediate return includes both slack transitions.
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
open import Cubical.Categories.Functor.Base
open import Towers.Counterexamples.Fixtures.Events using (Silent)
open import Towers.Counterexamples.Fixtures.TwoFlags
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Pair
open import Towers.Skew.Excursion
open import Towers.Skew.BoundedExcursions
open import Towers.Skew.Budget
open import Towers.Skew.Totality
open import Towers.Skew.Trips
open import Towers.Skew.BoundedTrips using (returnabilityCompose)
import Towers.Skew.Interpretability.Strong as E
open import Towers.Skew.Interpretability.ForPair
open import Towers.Skew.Interpretability.Composition
open import Towers.Observation.Properties using (observableId)

open CrossingPair
open Excursion

private
  realizeUpper : ExcursionThroughAbstract upper
  realizeUpper .takeHome _ _ _ = Category.id M {mid}
  realizeUpper .before _ _ _ = refl
  realizeUpper .after _ _ _ = refl

  realizeLower : ExcursionThroughAbstract lower
  realizeLower .takeHome _ _ _ = tt
  realizeLower .before _ _ _ = refl
  realizeLower .after _ _ _ = refl

-- Observation can set only the first flag, realization only the second.
-- The upper layer changes neither flag. The lower layer must
-- accept the combined effect of setting both flags.
private
  up down idle : Test M
  up {x} {y} _ = x .snd ≡ y .snd
  down {x} {y} _ = x .fst ≡ y .fst
  idle {x} {y} _ = x ≡ y

  module B = Budgeted upper lower up down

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

-- The upper work is idle. Combining its allowance with up and
-- then down permits the lower layer to set both flags.
compositeRealizationIsSimple :
  SimpleRealization {I = B.composite} (B.realization realizeUpper realizeLower) silent silent
compositeRealizationIsSimple = simpleRealizationCompose upper lower up down
  realizeUpper realizeLower {silent} {idle} {up} {twoFlags} {silent}
  addIdle allowBoth
  (λ _ _ _ _ → refl) (λ _ _ _ _ → tt)

neitherAllowanceAlone :
  (up (first ⋆⟨ M ⟩ second) ⊎ down (first ⋆⟨ M ⟩ second)) → ⊥
neitherAllowanceAlone (inl p) = true≢false (sym p)
neitherAllowanceAlone (inr p) = true≢false (sym p)

-- Even an unlimited prefix cannot get from 11 back to 10. Going up
-- we only encounter 00, which can reach 10 by setting the first flag.
noUpperCoverage : (S : Test M) → TotalObservation upper S → ⊥
noUpperCoverage S cover with cover (true , true)
... | z , f , _ , _ , p =
  subst (λ m → M [ (true , true) , m ]) (sym p) f .snd tt

-- The lower layer reports only 00. It suffices to get from there
-- to 10. The impossible request to observe 11 never arises.
observeAll : TotalObservation B.composite silent
observeAll = totalAfterCompose (observe lower) (observe upper) {silent} {up}
  (λ _ → tt , tt , tt , tt , refl)
  (λ _ → mid , first , refl , tt , refl)

-- Going down we only encounter 10. It can reach 11 by setting the
-- second flag. Requiring this from 00 would exceed the allowance.
realizeAll : TotalRealization B.composite silent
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
noInterpretation : (rel : TransitionCorrespondence lower) → WeakInterpretability lower rel → ⊥
noInterpretation rel exists = PT.rec isProp⊥ (λ (h , _) → h .fst tt) (exists tt tt tt)

noExcursionThroughConcrete : ExcursionThroughConcrete lower → ⊥
noExcursionThroughConcrete read = read .takeHome tt tt tt .fst tt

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
  module F = Budgeted layer layer down up

  -- The identity layer reports exactly the two flag changes it sees.
  read : ExcursionThroughConcrete layer
  read .takeHome _ _ f = f
  read .before _ _ _ = refl
  read .after _ _ _ = refl
  reports = observedCorrespondence layer read

  setSecond : Observability layer reports down
  setSecond = returnAtSafePoint layer {reports} {down}
    (λ _ _ → idEquiv _ .snd)
    (λ r o f → observedFaithfulInterpretability layer read r o f .fst)
    (λ r {z} f → (z .fst , true) , ((λ x → x) , (λ _ → tt)) , refl ,
      ∣ (z .fst , true) , refl ∣₁)

  bothFlags : Observability F.composite
    (compositeCorrespondence layer layer down up
      reports (alignedCorrespondence flags)) idle
  bothFlags = returnabilityCompose layer layer down up
    reports (alignedCorrespondence flags) {idle}
    setSecond
    (alignedObservability flags {idle} (observableId M idle refl))

  initial : DirectionalSkewView.R.ob F.composite
  initial = ((((false , false) , mid) , first) , refl)

bothFlagsReported :
  let _ , _ , _ , h , _ = bothFlags initial {mid} (Category.id M)
  in h ≡ (first ⋆⟨ M ⟩ second)
bothFlagsReported = refl

-- Supply both witnesses directly. No concrete work occurs between
-- them, but the composed observation must still report both slack transitions.
bothSlackTransitionsObserved :
  F.observation (observationId M) (observationId M) .takeHome
    initial (((mid , (true , true)) , second) , refl) (Category.id M) ≡
    (first ⋆⟨ M ⟩ second)
bothSlackTransitionsObserved = refl

-- In F the realization slack sets the first flag and the observation
-- slack the second. The same allowance covers every idle transition.
bothSlackTransitionsBounded :
  SimpleObservation {I = F.composite}
    (F.observation (observationId M) (observationId M)) idle twoFlags
bothSlackTransitionsBounded = simpleObservationCompose layer layer down up
  (observationId M) (observationId M) {idle} {idle} {up} {twoFlags} {twoFlags}
  addIdle allowBoth (simpleObservationId M idle) (simpleObservationId M twoFlags)
