{-
  After switching from Home to Away, can we always get back?
  We may take a simple extra transition to reach a safe point.
  One witness transition must account for the entire time away.

  A debugger may finish a store before reporting a source state.
  Conversely, an interpreter may finish a statement before resuming
  on the machine. Both use the same rule with the span reversed.
-}
module Towers.Observation.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
open import Towers.Test
import Towers.Trips as Trips

module _ {ℓ} {Home Away : Computation {ℓ}} (I : Implementation Home Away) where
  open View I
  module Shared = Trips.Along I (converseSpan I)

  -- We left at x and took f. Return at y after the extra work k.
  -- The home transition is homeTransition g. Only k must pass S.
  Trip : Test Away → (x : W.ob) {z : Category.ob Away} →
    Away [ awayState x , z ] → Type ℓ
  Trip S x {z} f =
    Σ[ y ∈ W.ob ] Σ[ g ∈ W [ x , y ] ] Σ[ k ∈ Away [ z , awayState y ] ]
      S k × (awayTransition g ≡ (f ⋆⟨ Away ⟩ k))

  ReturnabilityFrom : Test Away → W.ob → Type ℓ
  ReturnabilityFrom S x =
    {z : Category.ob Away} (f : Away [ awayState x , z ]) → Trip S x f

  Returnability : Test Away → Type ℓ
  Returnability S = (x : W.ob) → ReturnabilityFrom S x

  -- With one shared span, a transition g between witnesses tells us
  -- both what happened away and what to bring home.
  alignedCorrespondence : Shared.TransitionCorrespondence
  alignedCorrespondence x y h f = Σ[ g ∈ W [ x , y ] ]
    (awayTransition g ≡ f) × (homeTransition g ≡ h)

  toShared : {S : Test Away} → Returnability S →
    Shared.Returnability alignedCorrespondence S
  toShared travel x f with travel x f
  ... | y , g , k , sk , p = y , k , sk , homeTransition g , g , p , refl

  fromShared : {S : Test Away} →
    Shared.Returnability alignedCorrespondence S → Returnability S
  fromShared travel x f with travel x f
  ... | y , k , sk , _ , g , p , _ = y , g , k , sk , p

  SafePointReachability : Test Away → Type ℓ
  SafePointReachability = Shared.SafePointReachability

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  ObservabilityFrom : Test C → View.W.ob I → Type ℓ
  ObservabilityFrom = ReturnabilityFrom I

  Observability : Test C → Type ℓ
  Observability = Returnability I

  Realizability : Test A → Type ℓ
  Realizability = Returnability (converseSpan I)

  ObservabilityAndRealizability : Test A → Test C → Type ℓ
  ObservabilityAndRealizability P S = Observability S × Realizability P

module _ {ℓ} where

  module RecoveryConditions {A C : Computation {ℓ}}
                            (I : Implementation A C) where
    open View I
    -- A reachable state need not be observable. Recoveries keep the
    -- transition, so distinct transitions with the same target are allowed.
    Recovery : Test C → Category.ob C → Type ℓ
    Recovery = Shared.Recovery I

    Reachable : Type ℓ
    Reachable = Σ[ z ∈ Category.ob C ] Σ[ x ∈ W.ob ] C [ awayState x , z ]

    module AtTest (isSimple : Test C) where
      RestrictedObservability : (valid : Category.ob A → Type ℓ) → Type ℓ
      RestrictedObservability valid =
        (x : W.ob) → valid (homeState x) → ObservabilityFrom I isSimple x

      BudgetedObservability : Test C → Type ℓ
      BudgetedObservability budget =
        Observability I (λ f → isSimple f × budget f)

      -- One bound must cover the recovery cost for every prefix.
      BoundedObservability : (∀ {x y} → C [ x , y ] → ℕ) → Type ℓ
      BoundedObservability cost = Σ[ n ∈ ℕ ]
        BudgetedObservability (within {C = C} cost n)

      meaning : ∀ {z} → Recovery isSimple z → Category.ob A
      meaning r = homeLeg ⟅ r .fst ⟆

      -- E can be equality or equivalence modulo simple reductions.
      UniqueUpTo : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
      UniqueUpTo E = (x : W.ob) {z : Category.ob C} → C [ awayState x , z ] →
        (r s : Recovery isSimple z) → E (meaning r) (meaning s)

      -- Recovery may take different paths. From the same reachable
      -- machine state, all simple recoveries must report the same
      -- abstract meaning up to E. The result is deterministic up to E.
      -- Called “Strong Observability” in Rideau2018Thesis, §3.2.5, pp. 64–65.
      DeterministicObservability : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
      DeterministicObservability E = Observability I isSimple × UniqueUpTo E

    open AtTest public
