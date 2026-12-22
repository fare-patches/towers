{-
  We left Home at a given point and took a transition f Away.
  Can we get back? How much extra work may we do before we can
  account at Home for the whole trip?

  Suppose the bank ledger records a transfer as one operation.
  We interrupt the database after it debits one account but before
  it credits the other. There may be no ledger state corresponding
  to what we see. We might allow the database to finish the transfer
  or roll it back, but forbid it to begin another transfer.

  SafePointReachability lets us choose a return point and a permitted
  continuation k to reach it. Returnability also supplies a bridge
  transition accounting for f followed by k. Its projection at Home
  tells us what to report on the ledger.
-}
module Towers.Return where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
open import Towers.Test

import Towers.Crossability as Cross

-- A return point names a state of the bridge. We need no separate
-- transition structure on the points, since the bridge supplies it.
module To {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away)
          {R : Type ℓ} (arrive : R → Journey.B.ob I) where
  open Journey I

  -- A return point is a departure point for the journey home.
  -- The continuation still runs forward from z.
  Recovery = Cross.From.Departures (converseSpan I) arrive

  -- We left at x and took f. The bridge transition g must account
  -- for f followed by the recovery k. The result at home is homeTransition g.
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
  -- in the same order. See Counterexamples.Omission for why reaching
  -- a return point needn't suffice to explain the trip.
  SafePointReachability = Cross.Between.SafePointReachability (converseSpan I) depart arrive

  -- Both tests apply to the same continuation. We may require, for
  -- instance, no further output and at most a hundred instructions.
  BudgetedReturnability : Test Away → Test Away → Type ℓ
  BudgetedReturnability S budget = Returnability (λ k → S k × budget k)

  -- A single bound must suffice however long we ran before stopping.
  BoundedReturnability : Test Away → (∀ {x y} → Away [ x , y ] → ℕ) → Type ℓ
  BoundedReturnability S cost = Σ[ n ∈ ℕ ] BudgetedReturnability S (within {C = Away} cost n)

  module _ {S : Test Away} where
    forgetBound : (budget : Test Away) → BudgetedReturnability S budget → Returnability S
    forgetBound budget travel x f with travel x f
    ... | y , g , k , (sk , _) , e = y , g , k , sk , e

    -- Precompose the departure map with any function, keeping the same
    -- returns. For example, use fst to require evidence at departure.
    restrict : {D′ : Type ℓ} (select : D′ → D) → Returnability S →
      (x : D′) → ReturnabilityFrom S (depart (select x))
    restrict select travel x = travel (select x)

    -- Forget the bridge transition and keep the recovery.
    returnability→safePointReachability : Returnability S → SafePointReachability S
    returnability→safePointReachability travel x f with travel x f
    ... | y , _ , k , sk , _ = y , k , sk

    -- Conversely, it suffices to lift between the designated endpoints.
    -- We need an actual lift for the trip, even if several would work.
    safePointReachability→returnability :
      ((x : D) (y : R) (f : Away [ awayState (depart x) , awayState (arrive y) ]) →
        Σ[ g ∈ B [ depart x , arrive y ] ] awayTransition g ≡ f) →
      SafePointReachability S → Returnability S
    safePointReachability→returnability chooseLift reach x f with reach x f
    ... | y , k , sk with chooseLift x y (f ⋆⟨ Away ⟩ k)
    ... | g , p = y , g , k , sk , p

-- In a simple implementation we may leave and return at any bridge state.
module Simple {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away) =
  Between I (λ x → x) (λ y → y)

open Simple public

-- When two layers meet, one may name the starting state differently.
-- Transport the request along their agreement p, keeping its end fixed.
module _ {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away) where
  open Journey I

  extendAlong : {isSimple : Test Away} → Returnability I isSimple →
    (x : B.ob) {m z : Category.ob Away} (p : awayState x ≡ m) (h : Away [ m , z ]) →
    Σ[ y ∈ B.ob ] Σ[ g ∈ B [ x , y ] ] Σ[ k ∈ Away [ z , awayState y ] ]
      isSimple k × PathP (λ i → Away [ p i , awayState y ]) (awayTransition g) (h ⋆⟨ Away ⟩ k)
  extendAlong {isSimple} ext x {z = z} = J (λ m p → (h : Away [ m , z ]) →
    Σ[ y ∈ B.ob ] Σ[ g ∈ B [ x , y ] ] Σ[ k ∈ Away [ z , awayState y ] ]
      isSimple k × PathP (λ i → Away [ p i , awayState y ]) (awayTransition g) (h ⋆⟨ Away ⟩ k))
    (ext x)

-- On either side of the identity bridge, return immediately after f.
-- The test need only accept doing nothing.
returnableId : ∀ {ℓ} (X : Computation {ℓ}) (S : Test X) →
  (∀ {x} → S (Category.id X {x})) → Returnability (idImpl X) S
returnableId X S idle x {z} f = z , f , Category.id X , idle , sym (Category.⋆IdR X f)

-- Require a return in each direction, with a separate test for each.
ObservabilityAndRealizability : ∀ {ℓ} {A C : Computation {ℓ}} →
  Implementation A C → Test A → Test C → Type ℓ
ObservabilityAndRealizability I P S =
  Returnability I S × Returnability (converseSpan I) P
