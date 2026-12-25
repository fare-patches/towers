{-
  In a straight implementation, every bridge state is a safe point,
  usable both for departure and for return.

  Having observed the concrete computation, we can resume it
  from the very same bridge state, without advancing either
  computation or reconstructing their correspondence.

  Thus successive roundtrips can be composed directly,
  provided we remember the bridge state across calls.
-}
module Towers.Straight.Return where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Straight.Base
open import Towers.Test
import Towers.Crossability as General
import Towers.Return as Return

module Cross {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away) =
  General.Between I (λ x → x) (λ y → y)

module _ {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away) where
  open Return.Between I (λ x → x) (λ y → y) public

-- When two layers meet, one may name the starting state differently.
-- Transport the request along their agreement p, keeping its end fixed.
module _ {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away) where
  open Journey I

  -- Returnability still applies when the caller names the initial
  -- Away state m by an equality p with the state paired at x.
  extendAlong : {isSimple : Test Away} → Returnability I isSimple →
    (x : B.ob) {m z : Category.ob Away} (p : awayState x ≡ m) (h : Away [ m , z ]) →
    Σ[ y ∈ B.ob ] Σ[ g ∈ B [ x , y ] ] Σ[ k ∈ Away [ z , awayState y ] ]
      isSimple k × PathP (λ i → Away [ p i , awayState y ]) (awayTransition g) (h ⋆⟨ Away ⟩ k)
  -- Reduce p to reflexivity. The original return then has the required type.
  extendAlong {isSimple} ext x {z = z} = J (λ m p → (h : Away [ m , z ]) →
    Σ[ y ∈ B.ob ] Σ[ g ∈ B [ x , y ] ] Σ[ k ∈ Away [ z , awayState y ] ]
      isSimple k × PathP (λ i → Away [ p i , awayState y ]) (awayTransition g) (h ⋆⟨ Away ⟩ k))
    (ext x)

-- On either side of the identity bridge, return immediately after f.
-- The test need only accept doing nothing.
returnabilityId : ∀ {ℓ} (X : Computation {ℓ}) (S : Test X) →
  (∀ {x} → S (Category.id X {x})) → Returnability (idImpl X) S
-- Use f itself as the bridge run and the identity as its continuation.
returnabilityId X S idle x {z} f = z , f , Category.id X , idle , sym (Category.⋆IdR X f)

-- Require a return in each direction, with a separate test for each.
ObservabilityAndRealizability : ∀ {ℓ} {A C : Computation {ℓ}} →
  StraightImplementation A C → Test A → Test C → Type ℓ
ObservabilityAndRealizability I P S =
  Returnability I S × Returnability (converseSpan I) P
