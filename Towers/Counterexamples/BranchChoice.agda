{-
  At a the machine can go to b or c. Once it has gone to b,
  no amount of extra work can get it to c. Even for the identity
  implementation, promising in advance to observe at b rules out
  the request to go to c (Appendix.SlackSpan).

  Conversely, a request to resume at a may commit us to c
  when the machine run we need to explain already went to b.
-}
module Towers.Counterexamples.BranchChoice where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Towers.Implementation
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

  lower : Implementation M C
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
  anySlack : Test M
  anySlack _ = Unit

  delayed = withSlack (S.converseSpan upper) anySlack

identityObserves : Observability upper anySlack
identityObserves x {z} f = z , f , Category.id M , tt , sym (Category.⋆IdR M f)

crossingPointsLift : StrongRealizabilityFromCrossingPoints upper anySlack tt
crossingPointsLift =
  liftFromObservation upper anySlack tt identityObserves

private
  -- Neither branch can reach the other. Even an unlimited
  -- allowance for extra work cannot supply a common destination.
  noJoin : ∀ y → M [ b , y ] → M [ c , y ] → ⊥
  noJoin a f _ = ¬-<-zero (f .fst)
  noJoin b _ h = ¬-<-zero (h .snd .fst)
  noJoin c f _ = ¬-<-zero (f .fst)

noResidual : Residual M anySlack {a} {b} {c}
  (zero-≤ , ≤-refl , ≤-refl) (≤-refl , zero-≤ , ≤-refl) → ⊥
noResidual (y , g , k , _) = noJoin y g k

arbitraryStartsFail : StrongRealizabilityForAllTransitions delayed → ⊥
arbitraryStartsFail stronglyRealizable
  with stronglyRealizable (((a , b) , (zero-≤ , ≤-refl , ≤-refl)) , tt)
            {c} (≤-refl , zero-≤ , ≤-refl) tt*
... | (((w , y) , k) , _) , ((_ , g) , _) , _ , p , _ =
  noJoin y g (subst (λ z → M [ z , y ]) p k)

-- This failure survives forgetting all effects and bridge transitions.
-- From the pair (a , b) a request for c needs a machine destination
-- reachable from b that can also represent c. There is none.
delayedCannotSimulate : Simulation delayed (λ _ → tt) (λ _ → tt) → ⊥
delayedCannotSimulate match = PT.rec isProp⊥
  (λ { ((((w , y) , k) , _) , p , g , _) →
    noJoin y g (subst (λ z → M [ z , y ]) p k) })
  (match (((a , b) , (zero-≤ , ≤-refl , ≤-refl)) , tt)
    {c} (≤-refl , zero-≤ , ≤-refl))

-- Can we observe again by resuming and then observing? At a the
-- machine can choose b or c. The abstract computation can only
-- go to c. Resuming from a therefore commits us to c, whereas
-- the machine run we have to explain may already have gone to b.
import Towers.Skew.Base as Skew
open import Cubical.Data.Bool using (Bool; true; false)

module ResumeFirst where
  open Skew.SkewImplementation using (bridgeSpan; RealizationPoint; ObservationPoint; realizeAt; observeAt; O)
  private
    endpoint : Bool → Point
    endpoint false = b
    endpoint true = c

  layer : Skew.SkewImplementation C M
  layer .bridgeSpan = S.converseSpan lower
  layer .RealizationPoint = Bool
  layer .realizeAt = endpoint
  layer .ObservationPoint = Point
  layer .observeAt x = x

  -- At b and c only the identity is possible. Observing there takes
  -- no extra work. At a we can observe but cannot resume in place.
  observe : Skew.Observability layer anySlack
  observe false {a} f = Cubical.Data.Empty.rec (¬-<-zero (f .fst))
  observe false {b} f = b , Category.id C , Category.id M , tt ,
    isProp× isProp≤ (isProp× isProp≤ isProp≤) _ _
  observe false {c} f = Cubical.Data.Empty.rec (¬-<-zero (f .fst))
  observe true {a} f = Cubical.Data.Empty.rec (¬-<-zero (f .snd .fst))
  observe true {b} f = Cubical.Data.Empty.rec (¬-<-zero (f .snd .fst))
  observe true {c} f = c , Category.id C , Category.id M , tt ,
    isProp× isProp≤ (isProp× isProp≤ isProp≤) _ _

  resume : Skew.Realizability layer (λ _ → Unit)
  resume x {a} f = true , _ , (≤-refl , zero-≤ , ≤-refl) , tt , refl
  resume x {b} f = false , _ , Category.id C , tt , refl
  resume x {c} f = true , _ , Category.id C , tt , refl

  -- No amount of extra machine work can join the two branches.
  cannotObserveAgain : Observability (O.inducedSpan layer) anySlack → ⊥
  cannotObserveAgain again with again a {b} (zero-≤ , ≤-refl , ≤-refl)
  ... | a , _ , k , _ = ¬-<-zero (k .fst)
  ... | b , g , _ = ¬-<-zero (g .snd .snd)
  ... | c , _ , k , _ = ¬-<-zero (k .fst)

  -- At a we may observe, but the only resumption points are b and c.
  -- The machine admits a → b. The program cannot enter b from a.
  -- Thus even with both roundtrips above the observation relation
  -- does not support starting the matching game from every report.
  cannotResumeHere : (r : Bool) → endpoint r ≡ a → ⊥
  cannotResumeHere false p = ¬-<-zero (subst (λ z → 1 ≤ atB z) p ≤-refl)
  cannotResumeHere true p = ¬-<-zero (subst (λ z → 1 ≤ atC z) p ≤-refl)

  cannotMatchMachine : Simulation (Skew.observe layer) (λ _ → tt) (λ _ → tt) → ⊥
  cannotMatchMachine match = PT.rec isProp⊥
    (λ { (y , p , g , _) → ¬-<-zero (subst (λ z → 1 ≤ outsideB z) p (g .snd .snd)) })
    (match a {b} (zero-≤ , ≤-refl , ≤-refl))

  noBisimulation : Bisimulation (O.inducedSpan layer) (λ _ → tt) (λ _ → tt) → ⊥
  noBisimulation both = cannotMatchMachine (both .snd)

  -- Read the same pair the other way round. Suppose the specification
  -- M permits b or c and the implementation C chooses c. Every machine
  -- move is allowed, even though cannotMatchMachine above rules out
  -- matching every request from M. This distinction matters when the
  -- specification leaves the choice to the implementation.
  everyMachineMoveAllowed : Simulation (S.converseSpan lower) (λ _ → tt) (λ _ → tt)
  everyMachineMoveAllowed x {y} (p , q , _) = PT.∣ y , refl , (p , q , ≤-refl) , refl ∣₁
