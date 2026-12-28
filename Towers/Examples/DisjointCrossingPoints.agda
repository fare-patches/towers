{-
  Requiring the layers to agree on an intermediate state can
  eliminate every crossing. Allowing forward slack restores both
  directions, even when one layer cannot cover every input alone.

  Two flags can be set independently and never cleared. The upper
  layer uses 10. The lower layer observes at 00 and realizes at 11.
  Going up sets the first flag. Coming down sets the second.
  Compare Examples.ExactComposition.

  Both lower crossings separately have fully faithful concrete
  legs with unique endpoints. Checking them separately misses a fault.
  Even an idle concrete run from realization to observation would
  require an impossible abstract run from 11 to 00.

  We then stack two identity layers. Their shared bridge can
  account for both changes, even when one layer has reached 10
  and the other 01. Both can still reach 11.
-}
module Towers.Examples.DisjointCrossingPoints where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (idEquiv; propBiimpl→isEquiv)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Data.Unit using (Unit; tt; tt*; isPropUnit)
open import Cubical.Categories.Category
open import Towers.Examples.Fixtures.Events using (Silent)
open import Towers.Examples.Fixtures.TwoFlags
open import Towers.Straight.Base
open import Towers.Test
open import Towers.Appendix.Totality
open import Towers.Straight.Return using (returnabilityId)
open import Towers.Straight.Interpretability using (interpretabilityId; StrongInterpretability)
import Towers.Skew.Base as K
import Towers.Straight.AsSkew as AsSkew
import Towers.Skew.Interpretability as I
open import Towers.Skew.Composition using (module Stack)

open import Towers.Appendix.ReturnCosts
open import Cubical.Foundations.HLevels using (isPropΠ; isProp×)

-- Observation can set only the first flag, realization only the second.
-- The upper layer changes neither flag. The lower layer must
-- accept the combined effect of setting both flags.
private
  up down idle : Test M
  up {x} {y} _ = x .snd ≡ y .snd
  down {x} {y} _ = x .fst ≡ y .fst
  idle {x} {y} _ = x ≡ y

  module B = Stack upper lower up down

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

-- Returning from 00 to 11 accounts for the two advances even
-- though the two outside computations have only empty runs.
compositeRealization : Resume.SpotTrip B.stack silent silent
-- Use the upper identity and the lower run that sets both flags.
compositeRealization (l , u , p , _) =
  (tt , tt , second , refl) ,
  B.buildConcreteRoundtripViaAbstract p second tt
    ((p ⋆⟨ M ⟩ Category.id M) ⋆⟨ M ⟩ second) refl , tt , tt

-- Neither individual allowance admits the entire change from 00 to 11.
neitherAllowanceAlone :
  (up (first ⋆⟨ M ⟩ second) ⊎ down (first ⋆⟨ M ⟩ second)) → ⊥
-- Each alternative would keep one changed bit fixed.
neitherAllowanceAlone (inl p) = true≢false (sym p)
neitherAllowanceAlone (inr p) = true≢false (sym p)

-- Even an unlimited prefix cannot get from 11 back to 10. Going up
-- we only encounter 00, which can reach 10 by setting the first flag.
noUpperCoverage : (S : Test M) → TotalObservationReachability upper S → ⊥
-- Ask for coverage at 11 and inspect the second bit.
noUpperCoverage S cover with cover (Category.id M {true , true}) tt*
... | _ , f , _ = f .snd tt

-- Only 00 is reported below, so reaching 10 from 11 never arises.
observeAll : TotalObservationReachability B.stack silent
-- Supply first at the only lower report.
observeAll = totalObservationReachabilityFrom upper lower up down {silent}
  (λ _ → tt , first , refl) (λ _ _ → tt , tt , tt)

-- Only 10 is requested above. The second flag takes us to 11.
realizeAll : TotalRealizationReachability B.stack silent
-- Use the upper point and supply second as intermediate slack.
realizeAll = totalRealizationReachabilityFrom upper lower up down {silent}
  (λ _ _ → tt , tt , tt) (λ _ → tt , second , refl)

private module Lower = K.SkewImplementation lower

-- Each crossing alone recovers its state and every run between such states.
lowerEmbedded : StrongInterpretability Lower.R.inducedSpan ×
  StrongInterpretability Lower.O.inducedSpan
-- Both maps on states are identities on Unit. Each endomorphism
-- of 11 or 00 is equal to the empty run at that point.
lowerEmbedded =
  ((λ _ _ → idEquiv _ .snd) , λ _ _ →
    propBiimpl→isEquiv (isProp× (isPropΠ λ _ → isPropUnit) (isPropΠ λ _ → isPropUnit))
      isPropUnit (λ _ → Category.id M)) ,
  ((λ _ _ → idEquiv _ .snd) , λ _ _ →
    propBiimpl→isEquiv (isProp× (isPropΠ λ _ → isProp⊥) (isPropΠ λ _ → isProp⊥))
      isPropUnit (λ _ → Category.id M))

-- No interpretation of an idle concrete run can clear both flags.
noInterpretation : I.WeakInterpretability lower → ⊥
-- Even a mere lift would have to clear the first flag.
noInterpretation exists = PT.rec isProp⊥ (λ (h , _) → h .fst tt) (exists tt tt tt)

-- No continuation can restore observability.
noObservability : (S : Test Silent) → K.Observability lower S → ⊥
-- The only observation is still 00.
noObservability S report with report tt {tt} tt
... | _ , h , _ = h .fst tt

private
  flags = idImpl M
  flagImpl = AsSkew.fromStraight flags
  module F = Stack flagImpl flagImpl down up
  bridge = F.stack
  readLayer : I.Interpretability flagImpl
  readLayer = interpretabilityId {A = M}

  -- Set the second flag before reporting, leaving the first alone.
  setSecond : K.Observability flagImpl down
  setSecond x {z} f = (z .fst , true) , (f .fst , (λ _ → tt)) ,
    ((λ x → x) , (λ _ → tt)) , refl , refl

  -- The lower observer takes no extra steps.
  bothFlags : K.Observability bridge idle
  bothFlags = F.observabilityCompose {idle} setSecond (returnabilityId M idle refl)

  initial : K.SkewImplementation.R.ob bridge
  initial = mid , (false , false) , first , refl

-- The chosen observer reports both changes for an idle concrete run.
bothFlagsReported :
  let _ , (((h , _) , _) , _) , _ = bothFlags initial {mid} (Category.id M)
  in h ≡ (first ⋆⟨ M ⟩ second)
-- Evaluate the observer at the departure carrying the first change.
bothFlagsReported = refl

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
  I.interpret bridge (I.interpretabilityCompose flagImpl flagImpl down up readLayer readLayer)
    (mid , (false , false) , first , refl) (mid , (true , true) , second , refl)
    (Category.id M) ≡ (first ⋆⟨ M ⟩ second)
-- Evaluate the two projections of the composite run.
bothSlackTransitionsObserved = refl

-- In F the realization slack sets the first flag and the observation
-- slack the second. The same allowance covers every idle transition.
bothSlackTransitionsBounded :
  Report.BoundsTranslations bridge idle twoFlags
-- The individual identity layers preserve any test on their runs.
bothSlackTransitionsBounded = translationsCompose flagImpl flagImpl down up
  {idle} {idle} {up} {twoFlags} {twoFlags} addIdle allowBoth
  (λ _ _ _ p → p) (λ _ _ _ p → p)
