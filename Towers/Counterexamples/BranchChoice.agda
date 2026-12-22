{-
  Each layer can preserve the possibility of progress while the
  composite loses it. A layer may choose a different branch from
  the one that made progress useful to its neighbour.

  At a the middle computation can go to b or c. Only b counts as
  abstract progress. The lower layer can reach only c from a.
  All three states have representatives, including b.

  The same fork explains two other failures. After choosing b
  there is no way to catch up with a request for c (Examples.Fixtures.Residual).
  Even for the identity implementation, attaching that advance to
  the starting observation breaks the lifting property of Appendix.SlackSpan.
-}
module Towers.Counterexamples.BranchChoice where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Towers.Implementation
open import Cubical.Data.Unit using (Unit; tt; tt*)
open import Towers.Test using (Test)
open import Towers.Realizability using (StrongRealizabilityForAllTransitions)
open import Towers.Observability using (Observability)
open import Towers.Appendix.SlackSpan
open import Towers.Examples.Fixtures.Residual
open import Towers.Progress.Base
open import Towers.Examples.Fixtures.Chain using (Point; a; b; c; rankProgress)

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

  rank : Point → ℕ
  rank x = atB x + atC x

  bound : (x : Point) → rank x ≤ 1
  bound a = zero-≤
  bound b = ≤-refl
  bound c = ≤-refl

  -- P counts reaching b. Q counts reaching either endpoint. R counts
  -- reaching c. The upper identity therefore changes the progress test.
  P = rankProgress M atB fst 0
  Q = rankProgress M rank (λ f → ≤-+-≤ (f .fst) (f .snd .fst)) 0
  R = rankProgress C atC (λ f → f .snd .fst) 0

  module Upper = ImplementationProgress upper P Q
  module Lower = ImplementationProgress lower Q R
  module Composite = ImplementationProgress (upper I⋆ lower) P R

allObservable : (x : Point) → Implementation.Observations upper x ×
  Implementation.Observations lower x × Implementation.Observations (upper I⋆ lower) x
allObservable x = (x , refl) , (x , refl) , (((x , x) , refl) , refl)

upperProgresses : Upper.JointProgress
upperProgresses x {y} f p = y , f , ≤-+-≤ p (f .snd .fst) , p

lowerProgresses : Lower.JointProgress
lowerProgresses a _ _ = c , (≤-refl , zero-≤ , ≤-refl) , ≤-refl , ≤-refl
lowerProgresses b {y} _ p = Cubical.Data.Empty.rec
  (<-irrefl (≤-trans p (bound y)))
lowerProgresses c {y} _ p = Cubical.Data.Empty.rec
  (<-irrefl (≤-trans p (bound y)))

-- The abstract request enables progress at a. Any answer must
-- reach b, but the lower guard forbids entering b from a.
compositeLosesProgress : Composite.JointProgress → ⊥
compositeLosesProgress preserve
  with preserve ((a , a) , refl) {b} (zero-≤ , ≤-refl , ≤-refl) ≤-refl
... | ((x , y) , e) , ((_ , g) , _) , _ , p =
  impossible y (subst (λ z → 1 ≤ atB z) e p) (g .snd .snd)
  where
  impossible : (z : Point) → 1 ≤ atB z → 1 ≤ outsideB z → ⊥
  impossible a h _ = ¬-<-zero h
  impossible b _ h = ¬-<-zero h
  impossible c h _ = ¬-<-zero h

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
