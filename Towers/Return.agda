{-
  After leaving Home and doing some work Away, can we get back?
  Where we may leave and where we may return needn't be the same.

  A debugger may have to finish a store before it can report a source
  state. Only that extra work must pass the simplicity test. The source
  transition must account for everything the machine did since we left,
  including the store.

  The caller tells us where we left and what we did while away.
  We choose where to return and how to get there. One bridge transition
  accounts for the whole trip. Its two projections tell us what happened
  away and what to report at home.

  Starting from the abstract computation, we return by observation.
  Starting from the concrete computation, we return by realization.
-}
module Towers.Return where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
open import Towers.Test

-- A return point names a state of the bridge. We need no separate
-- transition structure on the points, since the bridge supplies it.
module To {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away)
          {R : Type ℓ} (arrive : R → Journey.B.ob I) where
  open Journey I

  -- From z, choose a return point and a simple transition to it.
  Recovery : Test Away → Category.ob Away → Type ℓ
  Recovery S z = Σ[ y ∈ R ] Σ[ k ∈ Away [ z , awayState (arrive y) ] ] S k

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

  -- Can we reach a return point, even if we cannot explain the trip?
  SafePointReachability : Test Away → Type ℓ
  SafePointReachability S = (x : D) {z : Category.ob Away} →
    Away [ awayState (depart x) , z ] → Recovery S z

  module _ {S : Test Away} where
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

-- On either side of the identity bridge, return immediately after f.
-- The test need only accept doing nothing.
returnableId : ∀ {ℓ} (X : Computation {ℓ}) (S : Test X) →
  (∀ {x} → S (Category.id X {x})) → Returnability (idImpl X) S
returnableId X S idle x {z} f = z , f , Category.id X , idle , sym (Category.⋆IdR X f)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  -- Return from concrete execution to the abstract computation.
  Observability = Returnability I

  -- Exchange Home and Away to return from abstract execution.
  Realizability = Returnability (converseSpan I)

  -- The caller requests a prefix h. We may continue arbitrarily far
  -- beyond it, even producing further output. The bridge must still
  -- account for h followed by the entire continuation.
  WeakRealizability = Realizability (anyTransition A)

  ObservabilityAndRealizability : Test A → Test C → Type ℓ
  ObservabilityAndRealizability P S = Observability S × Realizability P
