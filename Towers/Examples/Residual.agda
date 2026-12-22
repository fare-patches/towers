{-
  A request can already have been fulfilled by the extra work we
  did for a previous request. Keeping the slack tells us when to skip
  that work the second time.

  In the chain a → b → c only a and c have representatives.
  To implement a → b we go on to c. If the next request is b → c,
  we can stay at c. The remaining transition is the identity.

  We compute this answer with continueAfterSlack. We then switch
  directions with the slack stored in the observation and check that
  the reported transition still accounts for b → c.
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
open import Towers.Implementation
open import Towers.Test
import Towers.Observability as Aligned
open import Towers.Experiments.Independent.SlackImplementation
open import Towers.Experiments.Independent.Pair
open import Towers.Experiments.Independent.Trips
open import Towers.Experiments.Independent.BoundedSpotTrips
open import Towers.Examples.Fixtures.Residual
open import Towers.Examples.Fixtures.Chain

private
  endpoint : Point → Type₀
  endpoint a = Unit
  endpoint b = ⊥
  endpoint c = Unit

  partial : Implementation M M
  partial = S.span (FullSubcategory M endpoint)
        (FullInclusion M endpoint) (FullInclusion M endpoint)

  near : Point → Point → Type₀
  near a c = ⊥
  near _ _ = Unit

  idle small : Test M
  idle {x} {y} _ = x ≡ y
  small {x} {y} _ = near x y

  finish : Aligned.Observability partial small
  finish x {a} f = (a , tt) , f , ≤-refl , tt , isProp≤ _ _
  finish x {b} f =
    (c , tt) , ≤-trans f ≤-sucℕ , ≤-sucℕ , tt , isProp≤ _ _
  finish x {c} f = (c , tt) , f , ≤-refl , tt , isProp≤ _ _

  slack : M [ b , c ]
  slack = ≤-sucℕ

  atEnd : Journey.B.ob partial
  atEnd = (c , tt)

unobservable : Journey.Origins partial b → ⊥
unobservable ((x , e) , p) = subst endpoint p e

unrealizable : Journey.Origins (S.converseSpan partial) b → ⊥
unrealizable = unobservable

-- Starting at the supplied representative costs nothing in either direction.
immediate : BoundedSpotTrip (aligned partial) (alignedCorrespondence partial) idle idle
immediate = alignedBoundedSpotTrip partial idle idle refl refl

-- Pay for the initial slack exactly once.
tripBound : near b c
tripBound = spotTripAfterPrefix (aligned partial) {alignedCorrespondence partial}
  {small} {idle}
  {small} {idle} (λ {x} {y} {z} f g sf p →
    subst (near x) p sf)
  {b} (atEnd , slack , tt) immediate .snd

private
  join : ComposableTests {C = M} idle small small
  join {x} {y} {z} f g p sg = subst (λ w → near w z) (sym p) sg

  -- Reverse the aligned implementation to handle both requests in
  -- the realization direction. The destination of the first request
  -- can serve as the starting witness of the second.
  continue = continueAfterSlack (reverseSkew (aligned partial))
    {alignedCorrespondence (S.converseSpan partial)} {idle} {small} {small}
    join (alignedReturnability
      (S.converseSpan partial) {small} finish)

  -- We request a → b. Recovery contributes b → c.
  start = continue (a , tt) {a} {b} ≤-refl zero-≤
    (residualId M idle refl {a} {b} zero-≤)

  -- Reuse the destination and overshoot returned by start.
  -- Both paths already end at c, so both continuations can be empty.
  result =
    let nextWitness , _ , overshoot , _ = start
    in continue nextWitness {b} {c} overshoot slack
         (c , ≤-refl , ≤-refl , refl , isProp≤ _ _)

secondRequestNeedsNoWork : result .snd .fst ≡ Category.id M {c}
secondRequestNeedsNoWork = isProp≤ _ _

-- A concrete transition to b stores b → c in the observation apex. The
-- opposite switch immediately realizes c and retains precisely this slack.
private
  ids : ∀ {x} → small (Category.id M {x})
  ids {a} = tt
  ids {b} = tt
  ids {c} = tt

  up = alignedCorrespondence partial
  down = alignedCorrespondence (S.converseSpan partial)

  trips : ExactTrips (aligned partial) small small up down
  trips = storeBothRecoveries (aligned partial) small small up down
    (alignedReturnability partial {small} finish , alignedReturnability (S.converseSpan partial) {small} finish)

  observed = trips .fst (((a , (a , tt)) , ≤-refl) , tt) {b} zero-≤
  resumed = alignedSpotTripWithSlack (S.converseSpan partial) small small ids
    (observed .fst)

storedSlack : observed .fst .fst .snd ≡ slack
storedSlack = refl

resumedTransition : let _ , _ , _ , h , _ = resumed in h ≡ slack
resumedTransition = refl
