{-
  Every state is observable and represented at both layers.
  The middle computation can take a → b or a → c. Only a → b makes
  abstract progress, and only a → c is available below.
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
open import Towers.Completeness.Base using (CompletenessForAllTransitions)
open import Towers.Observation.Base using (Observability)
open import Towers.Skew.Prefix
open import Towers.Skew.RoundTrip using (identityRoundTrips)
open import Towers.Skew.Coupled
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

  P = rankProgress M atB fst 0
  Q = rankProgress M rank (λ f → ≤-+-≤ (f .fst) (f .snd .fst)) 0
  R = rankProgress C atC (λ f → f .snd .fst) 0

  module Upper = Dynamics upper P Q
  module Lower = Dynamics lower Q R
  module Composite = Dynamics (upper I⋆ lower) P R

allObservable : (x : Point) → View.ObservationWitness upper x ×
  View.ObservationWitness lower x × View.ObservationWitness (upper I⋆ lower) x
allObservable x = (x , refl) , (x , refl) , (((x , x) , refl) , refl)

upperProgresses : Upper.ProgressPreservation
upperProgresses x {y} f p = y , f , ≤-+-≤ p (f .snd .fst) , p

lowerProgresses : Lower.ProgressPreservation
lowerProgresses a _ _ = c , (≤-refl , zero-≤ , ≤-refl) , ≤-refl , ≤-refl
lowerProgresses b {y} _ p = Cubical.Data.Empty.rec
  (<-irrefl (≤-trans p (bound y)))
lowerProgresses c {y} _ p = Cubical.Data.Empty.rec
  (<-irrefl (≤-trans p (bound y)))

compositeFails : Composite.ProgressPreservation → ⊥
compositeFails preserve
  with preserve ((a , a) , refl) {b} (zero-≤ , ≤-refl , ≤-refl) ≤-refl
... | ((x , y) , e) , ((_ , g) , _) , _ , p =
  impossible y (subst (λ z → 1 ≤ atB z) e p) (g .snd .snd)
  where
  impossible : (z : Point) → 1 ≤ atB z → 1 ≤ outsideB z → ⊥
  impossible a h _ = ¬-<-zero h
  impossible b _ h = ¬-<-zero h
  impossible c h _ = ¬-<-zero h

-- The identity can observe either branch. A comma object with lag
-- a → b has already committed to b and cannot lift a request for c.
private
  anyLag : Test M
  anyLag _ = Unit

  delayed = prefixed (S.converseSpan upper) anyLag

identityObserves : Observability upper anyLag
identityObserves x {z} f = z , f , Category.id M , tt , sym (Category.⋆IdR M f)

exactStarts : CompleteFromObservations upper anyLag tt
exactStarts =
  observable→completeFromObservations upper anyLag tt identityObserves

arbitraryStartsFail : CompletenessForAllTransitions delayed → ⊥
arbitraryStartsFail complete
  with complete (((a , b) , (zero-≤ , ≤-refl , ≤-refl)) , tt)
            {c} (≤-refl , zero-≤ , ≤-refl) tt*
... | (((w , y) , k) , _) , ((_ , g) , _) , _ , p , _ =
  noJoin y g (subst (λ z → M [ z , y ]) p k)
  where
  noJoin : ∀ y → M [ b , y ] → M [ c , y ] → ⊥
  noJoin a f _ = ¬-<-zero (f .fst)
  noJoin b _ h = ¬-<-zero (h .snd .fst)
  noJoin c f _ = ¬-<-zero (f .fst)

-- The unit leaves the branch open. Every concrete request is already
-- a translation, with the identity as its extension.
chosenStarts : Coupled.ObserveFromRealizations (identityRoundTrips M)
  anyLag (λ _ → tt)
chosenStarts = Coupled.observeByExtension (identityRoundTrips M)
  anyLag (λ _ → tt) anyLag
  (λ x {y} f → y , f , Category.id M , tt ,
    isProp× isProp≤ (isProp× isProp≤ isProp≤) _ _)
  (λ _ _ _ → tt)
