{-
  Returnability lets us return Home after any amount of work Away
  and account for everything we did since we left.

  The Away computation may have to perform an extra transition
  (the "slack") to reach a crossing point before returning.
  It may need to restore a data structure invariant, finish a
  transaction, exit a critical section, complete a garbage collection
  cycle, etc.

  The caller supplies the departure point and the transition f Away.
  CrossingPointReachability lets us choose a return point and a
  slack transition k that reaches it and passes the test S.
  Returnability additionally supplies a bridge transition accounting
  for f followed by k. Its projection at Home tells us what to report.
-}
module Towers.Return where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Journey
open import Towers.Test

import Towers.Crossability as Cross

-- A return point names a state of the bridge. We need no separate
-- transition structure on the points, since the bridge supplies it.
module To {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away)
          {R : Type ℓ} (arrive : R → Journey.B.ob I) where
  open Journey I

  -- To return, depart from the Away side of the same bridge.
  -- Origins z describes exact matches for z. Departures S z lets
  -- us advance from z to a return point within the allowance S.
  open Cross.From (converseSpan I) arrive public
    using (Departures; Reachability; ReachabilityFrom)

  -- We left at x and took f. The bridge transition g must account
  -- for f followed by the slack k. The result at home is homeTransition g.
  Trip : Test Away → (x : B.ob) {z : Category.ob Away} →
    Away [ awayState x , z ] → Type ℓ
  Trip S x {z} f =
    Σ[ y ∈ R ] Σ[ g ∈ B [ x , arrive y ] ] Σ[ k ∈ Away [ z , awayState (arrive y) ] ]
      S k × (awayTransition g ≡ (f ⋆⟨ Away ⟩ k))

  -- We must be able to return after any transition starting at x.
  ReturnabilityFrom : Test Away → B.ob → Type ℓ
  ReturnabilityFrom S x =
    {z : Category.ob Away} (f : Away [ awayState x , z ]) → Trip S x f

module Between {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away)
               {D R : Type ℓ} (depart : D → Journey.B.ob I) (arrive : R → Journey.B.ob I) where
  open Journey I
  open To I arrive public

  -- The caller may choose any of the designated departure points.
  Returnability : Test Away → Type ℓ
  Returnability S = (x : D) → ReturnabilityFrom S (depart x)

  -- To come home we must reach a crossing point on the Away side.
  -- Exchange the computations, keeping the start and end of the run
  -- in the same order. See Examples.Interpretability.Omission for why reaching
  -- a return point needn't suffice to explain the trip.
  open Cross.Between (converseSpan I) depart arrive public
    using (CrossingPointReachability; fromDeparture)

  -- Both tests apply to the same continuation. We may require, for
  -- instance, no further output and at most a hundred instructions.
  BudgetedReturnability : Test Away → Test Away → Type ℓ
  BudgetedReturnability S budget = Returnability (λ k → S k × budget k)

  -- A single bound must suffice however long we ran before stopping.
  BoundedReturnability : Test Away → (∀ {x y} → Away [ x , y ] → ℕ) → Type ℓ
  BoundedReturnability S cost = Σ[ n ∈ ℕ ] BudgetedReturnability S (within {C = Away} cost n)

  module _ {S : Test Away} where
    -- A budgeted return still satisfies the original test S.
    forgetBound : (budget : Test Away) → BudgetedReturnability S budget → Returnability S
    -- Keep the chosen continuation and its evidence for S.
    forgetBound budget travel x f with travel x f
    ... | y , g , k , (sk , _) , e = y , g , k , sk , e

    -- Precompose the departure map with any function, keeping the same
    -- returns. For example, use fst to require evidence at departure.
    restrict : {D′ : Type ℓ} (select : D′ → D) → Returnability S →
      (x : D′) → ReturnabilityFrom S (depart (select x))
    -- Use the selected departure without changing the answer.
    restrict select travel x = travel (select x)

    -- A return guarantees that we can reach a return point within S.
    returnability→crossingPointReachability : Returnability S → CrossingPointReachability S
    -- Use the given departure point to name the start of f.
    -- Keep the return point and slack, discarding the bridge run.
    returnability→crossingPointReachability travel {z = z} f (x , p)
      with travel x (subst (λ a → Away [ a , z ]) (sym p) f)
    ... | y , _ , k , sk , _ = y , k , sk

    -- Conversely, it suffices to lift between the designated endpoints.
    -- We need an actual lift for the trip, even if several would work.
    crossingPointReachability→returnability :
      ((x : D) (y : R) (f : Away [ awayState (depart x) , awayState (arrive y) ]) →
        Σ[ g ∈ B [ depart x , arrive y ] ] awayTransition g ≡ f) →
      CrossingPointReachability S → Returnability S
    -- Choose the return point first, then lift f followed by the chosen k.
    crossingPointReachability→returnability chooseLift reach x f with reach f (x , refl)
    ... | y , k , sk with chooseLift x y (f ⋆⟨ Away ⟩ k)
    ... | g , p = y , g , k , sk , p
