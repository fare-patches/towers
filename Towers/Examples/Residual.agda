{-
  A request can already have been fulfilled by the extra work we
  did for a previous request. Keeping the slack tells us when to skip
  that work the second time.

  In the chain a → b → c only a and c have representatives.
  To implement a → b we go on to c. If the next request is b → c,
  we can stay at c. The remaining transition is the identity.

  Extra work need never pay off. In AccumulatingSlack we do
  an extra B for every requested A. An observer who counts only
  As sees a match in both directions even as the number of
  unrequested Bs grows without bound.
-}
module Towers.Examples.Residual where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
open import Cubical.Categories.Instances.FullSubcategory
import Cubical.Categories.Span.Base as S
open import Towers.Straight.Base
open import Towers.Test
import Towers.Straight as Straight
open import Towers.Experiments.Independent.SlackImplementation
open import Towers.Experiments.Independent.Pair
open import Towers.Experiments.Independent.Trips
open import Towers.Experiments.Independent.BoundedSpotTrips
open import Towers.Examples.Fixtures.Residual
open import Towers.Examples.Fixtures.Chain

private
  -- Only a and c have representatives.
  endpoint : Point → Type₀
  endpoint a = Unit
  endpoint b = ⊥
  endpoint c = Unit

  -- Use the same two endpoints on both sides.
  partial : Bridge M M
  partial = S.span (FullSubcategory M endpoint)
        (FullInclusion M endpoint) (FullInclusion M endpoint)

  -- Permit either individual step but exclude the whole a → c advance.
  near : Point → Point → Type₀
  near a c = ⊥
  near _ _ = Unit

  idle small : Test M
  idle {x} {y} _ = x ≡ y
  small {x} {y} _ = near x y

  -- Every run can reach a represented endpoint within this allowance.
  finish : Straight.Observability partial small
  -- Stay at a or c. From b take the remaining step to c.
  finish x {a} f = (a , tt) , f , ≤-refl , tt , isProp≤ _ _
  finish x {b} f =
    (c , tt) , ≤-trans f ≤-sucℕ , ≤-sucℕ , tt , isProp≤ _ _
  finish x {c} f = (c , tt) , f , ≤-refl , tt , isProp≤ _ _

  -- The extra work following the first request.
  slack : M [ b , c ]
  slack = ≤-sucℕ

  -- The representative reached by that extra work.
  atEnd : Journey.B.ob partial
  atEnd = (c , tt)

-- We cannot report b itself.
unobservable : Journey.Origins partial b → ⊥
-- A representative would give evidence of endpoint b.
unobservable ((x , e) , p) = subst endpoint p e

-- We cannot resume exactly at b either.
unrealizable : Journey.Origins (S.converseSpan partial) b → ⊥
-- Both legs use the same inclusion.
unrealizable = unobservable

-- Starting at the supplied representative costs nothing in either direction.
immediate : BoundedSpotTrip (aligned partial) (alignedCorrespondence partial) idle idle
-- Use the straight trip with identity advances on both sides.
immediate = alignedBoundedSpotTrip partial idle idle refl refl

-- Pay for the initial slack exactly once.
tripBound : near b c
-- Prepend the advance b → c to the immediate trip at c.
tripBound = spotTripAfterPrefix (aligned partial) {alignedCorrespondence partial}
  {small} {idle}
  {small} {idle} (λ {x} {y} {z} f g sf p →
    subst (near x) p sf)
  {b} (atEnd , slack , tt) immediate .snd

private
  -- An idle prefix consumes none of the allowance.
  join : ComposableTests {C = M} idle small small
  -- Identify the two starting positions before applying the bound.
  join {x} {y} {z} f g p sg = subst (λ w → near w z) (sym p) sg

  -- Reverse the straight implementation to handle both requests in
  -- the realization direction. The destination of the first request
  -- can serve as the starting witness of the second.
  continue = continueAfterSlack (reverseSkew (aligned partial))
    {alignedCorrespondence (S.converseSpan partial)} {idle} {small} {small}
    join (alignedReturnability
      (S.converseSpan partial) {small} finish)

  -- We request a → b. Recovery contributes b → c.
  start = continue (a , tt) {a} {b} ≤-refl zero-≤
    (residualId M idle {a} {b} refl zero-≤)

  -- Reuse the destination and overshoot returned by start.
  -- Both paths already end at c, so both continuations can be empty.
  result =
    let nextWitness , _ , overshoot , _ = start
    in continue nextWitness {b} {c} overshoot slack
         (c , ≤-refl , ≤-refl , refl , isProp≤ _ _)

-- Requesting b → c next requires no further work.
secondRequestNeedsNoWork : result .snd .fst ≡ Category.id M {c}
-- Both continuations are endomorphisms of c in a preorder.
secondRequestNeedsNoWork = isProp≤ _ _

-- A concrete transition to b stores b → c in the observation apex. The
-- opposite switch immediately realizes c and retains precisely this slack.
private
  -- The small allowance includes every identity.
  ids : ∀ {x} → small (Category.id M {x})
  -- No identity has endpoints a and c.
  ids {a} = tt
  ids {b} = tt
  ids {c} = tt

  up = alignedCorrespondence partial
  down = alignedCorrespondence (S.converseSpan partial)

  -- Store the continuation in both directions of travel.
  trips : ExactTrips (aligned partial) small small up down
  trips = storeBothRecoveries (aligned partial) small small up down
    (alignedReturnability partial {small} finish , alignedReturnability (S.converseSpan partial) {small} finish)

  observed = trips .fst (((a , (a , tt)) , ≤-refl) , tt) {b} zero-≤
  resumed = alignedSpotTripWithSlack (S.converseSpan partial) small small ids
    (observed .fst)

-- Observation at b retains exactly the remaining step to c.
storedSlack : observed .fst .fst .snd ≡ slack
-- Evaluate the destination chosen by finish.
storedSlack = refl

-- Resumption accounts for the very same step.
resumedTransition : let _ , _ , _ , h , _ = resumed in h ≡ slack
-- Read the transition from the reversed trip.
resumedTransition = refl

-- What if the caller never asks for the work we did in advance?
-- For each A requested, the concrete computation does one extra B. Only A is
-- visible. The two operations commute, so every later request
-- can still be honored. We count outstanding Bs in the bridge.
module AccumulatingSlack where
  open import Cubical.Foundations.HLevels using (isSet×)
  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-zero; +-comm; +-suc; isSetℕ)
  import Towers.Appendix.SlackSpan as Slack
  open import Towers.Appendix.Simulation

  -- A run records the counts of A and B, in either order.
  jobs : Computation {ℓ-zero}
  jobs .Category.ob = Unit
  jobs .Category.Hom[_,_] _ _ = ℕ × ℕ
  jobs .Category.id = 0 , 0
  jobs .Category._⋆_ (a₁ , b₁) (a₂ , b₂) = a₁ + a₂ , b₁ + b₂
  jobs .Category.⋆IdL _ = refl
  jobs .Category.⋆IdR (m , n) = ΣPathP (+-zero m , +-zero n)
  jobs .Category.⋆Assoc (i , j) (k , l) (m , n) =
    ΣPathP (sym (+-assoc i k m) , sym (+-assoc j l n))
  jobs .Category.isSetHom = isSet× isSetℕ isSetℕ

  -- A silent run performs no A jobs but may perform arbitrarily many Bs.
  silent : Test jobs
  silent f = f .fst ≡ 0

  layer = Slack.withSlack (idImpl jobs) silent
  private module L = Bridge layer

  -- Leave the previous advance p outstanding and do the requested f.
  commute : Slack.HasResiduals (idImpl jobs) silent silent
  -- Commute the A and B counts separately.
  commute _ (i , j) sp (m , n) =
    tt , (m , n) , (i , j) , sp , ΣPathP (+-comm i m , +-comm j n)

  -- Each request for A alone produces an extra B.
  runAhead : Straight.Realizability (idImpl jobs) silent
  -- Append one extra B for each requested A.
  runAhead _ f = tt , (f ⋆⟨ jobs ⟩ (0 , f .fst)) , (0 , f .fst) , refl , refl

  -- The observer sees only the number of A jobs.
  countA : Effect jobs ℕ
  countA f = f .fst

  -- Each request has a matching reply despite the growing advance.
  forward : SplitSimulation layer countA countA
  -- Counts add under sequencing. Use commute to keep prior work
  -- and runAhead to introduce more silent work.
  forward = simulateAfterSilentSlack (idImpl jobs) silent countA countA {silent} {silent}
    _+_ 0 (λ _ → refl) +-zero (λ _ _ → refl) (λ _ sp → sp)
    (λ _ → refl) (λ p q sp sq → cong₂ _+_ sp sq) commute runAhead

  -- Every concrete move also has a match. Even asking for both
  -- directions on this relation imposes no bound on the advance.
  both : Bisimulation layer countA countA
  -- In reverse, copy the requested transition and keep the pairing.
  both = splitSimulation→simulation layer countA countA forward ,
    splitSimulation→simulation (S.converseSpan layer) countA countA
      (λ x f → x , refl , f , refl)

  -- Count the B jobs already performed ahead of the requests.
  pending : L.B.ob → ℕ
  pending (((_ , _) , p) , _) = p .snd

  -- Iterate the very matches returned by forward, starting in sync.
  -- Follow the same strategy through n requests for one A and no Bs.
  after : ℕ → L.B.ob
  after zero = (((tt , tt) , (0 , 0)) , refl)
  after (suc n) = forward (after n) {tt} (1 , 0) .fst

  -- After n requests the implementation is exactly n Bs ahead.
  pendingAfter : ∀ n → pending (after n) ≡ n
  -- Each reply adds one B to the previous advance.
  pendingAfter zero = refl
  pendingAfter (suc n) = cong (_+ 1) (pendingAfter n) ∙ +-comm n 1

  -- No uniform bound on that advance follows from bisimulation.
  unbounded : (bound : ℕ) → (∀ n → pending (after n) ≤ bound) → ⊥
  -- Given a proposed bound, issue one more request than it permits.
  unbounded bound fits = <-irrefl (subst (_≤ bound) (pendingAfter (suc bound)) (fits (suc bound)))
