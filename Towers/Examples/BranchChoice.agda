{-
  Committing to a branch before the next request can make even
  the identity implementation unable to honor that request.
  From a we can go to b or c. Once at b we can never reach c.

  The same fork separates two demands on an implementation.
  Every choice it makes may be allowed by the specification, yet
  the caller cannot force a choice the implementation has ruled out.
-}
module Towers.Examples.BranchChoice where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Towers.Straight.Base
open import Cubical.Data.Unit using (Unit; tt; tt*)
open import Towers.Test using (Test)
open import Towers.Straight.Realizability using (StrongRealizabilityForAllTransitions)
open import Towers.Straight.Observability using (Observability)
open import Towers.Appendix.SlackSpan
open import Towers.Appendix.Simulation using (Simulation; Bisimulation)
open import Cubical.Data.Empty using (isProp⊥)
import Cubical.HITs.PropositionalTruncation as PT
open import Towers.Examples.Fixtures.Chain using (Point; a; b; c)

private
  atB atC outsideB : Point → ℕ
  atB b = 1
  atB _ = 0
  atC c = 1
  atC _ = 0
  outsideB b = 0
  outsideB _ = 1

  -- The first two coordinates keep the branches incomparable.
  -- Requiring outsideB to be monotone also prevents entering b.
  fork : (guard : Point → ℕ) → Computation {ℓ-zero}
  fork guard .Category.ob = Point
  fork guard .Category.Hom[_,_] x y =
    (atB x ≤ atB y) × (atC x ≤ atC y) × (guard x ≤ guard y)
  fork guard .Category.id = ≤-refl , ≤-refl , ≤-refl
  fork guard .Category._⋆_ (p , q , r) (s , t , u) =
    ≤-trans p s , ≤-trans q t , ≤-trans r u
  fork guard .Category.⋆IdL _ = isProp× isProp≤ (isProp× isProp≤ isProp≤) _ _
  fork guard .Category.⋆IdR _ = isProp× isProp≤ (isProp× isProp≤ isProp≤) _ _
  fork guard .Category.⋆Assoc _ _ _ =
    isProp× isProp≤ (isProp× isProp≤ isProp≤) _ _
  fork guard .Category.isSetHom =
    isProp→isSet (isProp× isProp≤ (isProp× isProp≤ isProp≤))

  M = fork (λ _ → 0)
  C = fork outsideB
  upper = idImpl M

  -- The lower layer keeps every state but drops the choice a → b.
  lower : Bridge M C
  lower .S.Span.apex = C
  lower .S.Span.right = 𝟙⟨ C ⟩
  lower .S.Span.left .Functor.F-ob x = x
  lower .S.Span.left .Functor.F-hom (p , q , _) = p , q , ≤-refl
  lower .S.Span.left .Functor.F-id = refl
  lower .S.Span.left .Functor.F-seq _ _ = refl

-- The same state a admits both kinds of start. Observe a itself
-- and we can follow either branch. Promise to observe b instead
-- and we can no longer honor a request for a → c.
private
  -- Even an unlimited allowance cannot undo an irreversible choice.
  anySlack : Test M
  anySlack _ = Unit

  delayed = withSlack (S.converseSpan upper) anySlack

-- The identity can observe immediately after every run.
identityObserves : Observability upper anySlack
-- Report the endpoint and leave the continuation empty.
identityObserves x {z} f = z , f , Category.id M , tt , sym (Category.⋆IdR M f)

-- With no prior commitment, every request still lifts.
crossingPointsLift : StrongRealizabilityFromCrossingPoints upper anySlack tt
-- Start with the empty advance and use identityObserves.
crossingPointsLift =
  liftFromObservation upper anySlack tt identityObserves

private
  -- Neither branch can reach the other. Even an unlimited
  -- allowance for extra work cannot supply a common destination.
  noJoin : ∀ y → M [ b , y ] → M [ c , y ] → ⊥
  -- Each possible endpoint would require leaving b or c.
  noJoin a f _ = ¬-<-zero (f .fst)
  noJoin b _ h = ¬-<-zero (h .snd .fst)
  noJoin c f _ = ¬-<-zero (f .fst)

-- There is no residual for competing requests to enter b and c.
noResidual : Residual M anySlack {a} {b} {c}
  (zero-≤ , ≤-refl , ≤-refl) (≤-refl , zero-≤ , ≤-refl) → ⊥
-- Its endpoint would be a common future.
noResidual (y , g , k , _) = noJoin y g k

-- Exact realization cannot be guaranteed from every enlarged bridge state.
arbitraryStartsFail : StrongRealizabilityForAllTransitions delayed → ⊥
-- Start at a with a commitment to b and request c.
arbitraryStartsFail stronglyRealizable
  with stronglyRealizable (((a , b) , (zero-≤ , ≤-refl , ≤-refl)) , tt)
            {c} (≤-refl , zero-≤ , ≤-refl) tt*
... | (((w , y) , k) , _) , ((_ , g) , _) , _ , p , _ =
  noJoin y g (subst (λ z → M [ z , y ]) p k)

-- This failure survives forgetting all effects and bridge transitions.
-- From the pair (a , b) a request for c needs a concrete destination
-- reachable from b that can also represent c. There is none.
delayedCannotSimulate : Simulation delayed (λ _ → tt) (λ _ → tt) → ⊥
-- Even a mere reply to the request for c would yield a common future.
delayedCannotSimulate match = PT.rec isProp⊥
  (λ { ((((w , y) , k) , _) , p , g , _) →
    noJoin y g (subst (λ z → M [ z , y ]) p k) })
  (match (((a , b) , (zero-≤ , ≤-refl , ≤-refl)) , tt)
    {c} (≤-refl , zero-≤ , ≤-refl))

-- Can we observe again by resuming and then observing? At a the
-- concrete computation can choose b or c. The abstract computation can only
-- go to c. Resuming from a therefore commits us to c, whereas
-- the concrete run we have to explain may already have gone to b.
import Towers.Skew.Base as Skew
open import Cubical.Data.Bool using (Bool; true; false)

module ResumeFirst where
  open Skew.SkewImplementation using (bridge; RealizationPoint; ObservationPoint; realizeAt; observeAt; O)
  private
    -- Use one bit to select which branch we resume on.
    endpoint : Bool → Point
    endpoint false = b
    endpoint true = c

  -- We may report all three states but resume only after the choice.
  layer : Skew.SkewImplementation C M
  layer .bridge = S.converseSpan lower
  layer .RealizationPoint = Bool
  layer .realizeAt = endpoint
  layer .ObservationPoint = Point
  layer .observeAt x = x

  -- At b and c only the identity is possible. Observing there takes
  -- no extra work. At a we can observe but cannot resume in place.
  observe : Skew.Observability layer anySlack
  -- Eliminate the impossible exits from b and c.
  observe false {a} f = Cubical.Data.Empty.rec (¬-<-zero (f .fst))
  observe false {b} f = b , Category.id C , Category.id M , tt ,
    isProp× isProp≤ (isProp× isProp≤ isProp≤) _ _
  observe false {c} f = Cubical.Data.Empty.rec (¬-<-zero (f .fst))
  observe true {a} f = Cubical.Data.Empty.rec (¬-<-zero (f .snd .fst))
  observe true {b} f = Cubical.Data.Empty.rec (¬-<-zero (f .snd .fst))
  observe true {c} f = c , Category.id C , Category.id M , tt ,
    isProp× isProp≤ (isProp× isProp≤ isProp≤) _ _

  -- Realization can settle a choice left open by the request.
  resume : Skew.Realizability layer (λ _ → Unit)
  -- If the request ends at a, continue to c. Otherwise resume in place.
  resume x {a} f = true , _ , (≤-refl , zero-≤ , ≤-refl) , tt , refl
  resume x {b} f = false , _ , Category.id C , tt , refl
  resume x {c} f = true , _ , Category.id C , tt , refl

  -- No amount of extra concrete work can join the two branches.
  cannotObserveAgain : Observability (O.inducedSpan layer) anySlack → ⊥
  -- Request a → b. Only b remains reachable, and the bridge omits this move.
  cannotObserveAgain again with again a {b} (zero-≤ , ≤-refl , ≤-refl)
  ... | a , _ , k , _ = ¬-<-zero (k .fst)
  ... | b , g , _ = ¬-<-zero (g .snd .snd)
  ... | c , _ , k , _ = ¬-<-zero (k .fst)

  -- At a we may observe, but the only resumption points are b and c.
  -- Only the concrete computation admits a → b.
  -- Thus even with both roundtrips above the observation relation
  -- does not support starting the matching game from every report.
  cannotResumeHere : (r : Bool) → endpoint r ≡ a → ⊥
  -- Neither endpoint has the same branch indicator as a.
  cannotResumeHere false p = ¬-<-zero (subst (λ z → 1 ≤ atB z) p ≤-refl)
  cannotResumeHere true p = ¬-<-zero (subst (λ z → 1 ≤ atC z) p ≤-refl)

  -- Even identical effect labels cannot supply a reply to a → b.
  cannotMatchMachine : Simulation (Skew.observe layer) (λ _ → tt) (λ _ → tt) → ⊥
  -- The extra guard in C forbids entering b from outside.
  cannotMatchMachine match = PT.rec isProp⊥
    (λ { (y , p , g , _) → ¬-<-zero (subst (λ z → 1 ≤ outsideB z) p (g .snd .snd)) })
    (match a {b} (zero-≤ , ≤-refl , ≤-refl))

  -- Matching in both directions therefore fails on the observation span.
  noBisimulation : Bisimulation (O.inducedSpan layer) (λ _ → tt) (λ _ → tt) → ⊥
  -- Take the direction in which the concrete side chooses the move.
  noBisimulation both = cannotMatchMachine (both .snd)

  -- Read the same pair the other way round. Suppose the specification
  -- M permits b or c and the implementation C chooses c. Every concrete
  -- move is allowed, even though cannotMatchMachine above rules out
  -- matching every request from M. This distinction matters when the
  -- specification leaves the choice to the implementation.
  everyMachineMoveAllowed : Simulation (S.converseSpan lower) (λ _ → tt) (λ _ → tt)
  -- Forget the extra guard. The remaining inequalities give the same move in M.
  everyMachineMoveAllowed x {y} (p , q , _) = PT.∣ y , refl , (p , q , ≤-refl) , refl ∣₁

-- Even two identity lenses do not give a lens at every realization
-- point of a skew stack. Its intermediate budget can admit a promise
-- that neither lens would ever have made.
module PrematureChoice where
  open import Towers.Appendix.DeltaLens using (DeltaLens; deltaLensId)
  open import Towers.Straight.AsSkew using (fromStraight)
  open import Towers.Skew.Composition using (module Stack)
  open import Towers.Skew.Base using (SkewImplementation)

  eachLayer : DeltaLens upper
  eachLayer = deltaLensId M

  module Pair = Stack (fromStraight upper) (fromStraight upper) anySlack anySlack
  module K = SkewImplementation Pair.stack

  -- The caller still sees a, but the lower layer is already at b.
  -- Request c. Even unlimited slack after that request cannot help.
  noStackLens : (budget : Test M) → DeltaLens (withSlack K.realize budget) →
    (∀ {x} → budget (Category.id M {x})) → ⊥
  noStackLens budget lens ids with DeltaLens.realize lens
    (crossHere K.realize budget ids (b , a , (zero-≤ , ≤-refl , ≤-refl) , tt))
    {c} (≤-refl , zero-≤ , ≤-refl) tt*
  ... | (((w , (l , u , ul , _)) , k) , _) , ((_ , h) , _) , _ , p , _ =
    noJoin l (h .fst .fst .snd)
      (subst (λ z → M [ z , u ]) p k ⋆⟨ M ⟩ ul)
