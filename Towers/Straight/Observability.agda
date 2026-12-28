{-
  We call a function written in a high-level language. What runs
  is machine code produced by an optimizing compiler, perhaps a JIT.
  When the function returns, we want its result and an account of
  its side effects in terms of the high-level language.

  Can we also give a high-level meaning to the machine state halfway
  through the call? The compiler may have reordered the instructions
  so that no source state corresponds directly to where we stopped.

  Observability lets us do a little more work to reach an observation
  point and explain the whole run, including that extra work.
  DeterministicObservability lets us use the abstract state we observe
  there as the meaning of the machine state where we interrupted the call.

  Different runs may reach that machine state. Different continuations
  may take us to different observation points. Even at one such point
  we may have several ways to read the result. All these readings
  must agree up to E. This says nothing about which point we reach
  first or whether we can reconstruct the history of the call.
-}
module Towers.Straight.Observability where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Straight.Base
open import Towers.Test
open import Towers.Straight.Return

-- The machine has already run. We must accept its past, including
-- any effects it has produced. We can choose how to continue within
-- the observation budget, but must explain the entire run.
Observability : ∀ {ℓ} {A C : Computation {ℓ}} → StraightImplementation A C → Test C → Type ℓ
Observability = Returnability

module _ {ℓ} {A C : Computation {ℓ}} (I : StraightImplementation A C) where
  open StraightImplementation I

  -- From a concrete state, choose a safe point and an admissible
  -- concrete transition to it. Its abstract state gives the report.
  NextObservation = Departures I

  -- A reachable state need not itself be a crossing point.
  Reachable : Type ℓ
  Reachable = Σ[ z ∈ Category.ob C ] Σ[ x ∈ B.ob ] C [ concreteState x , z ]

  module _ (isSimple : Test C) where
    -- Report the abstract state at the chosen safe point.
    meaning : ∀ {z} → NextObservation isSimple z → Category.ob A
    meaning r = abstractState (r .fst)

    -- The incoming run establishes that z is reachable. Compare every
    -- pair of possible observations from z, even if neither was chosen by
    -- our observation procedure. E specifies which distinctions matter,
    -- for instance equality of source states or agreement on their outputs.
    -- We need no laws for E here.
    UniqueUpTo : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
    UniqueUpTo E = (x : B.ob) {z : Category.ob C} → C [ concreteState x , z ] →
      (r s : NextObservation isSimple z) → E (meaning r) (meaning s)

    -- Observability supplies an observation. UniqueUpTo alone would hold
    -- vacuously at a state from which we could never observe anything.
    -- Called “Strong Observability” in Rideau2018Reconciling, §3.2.5, pp. 64–65.
    DeterministicObservability : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
    DeterministicObservability E = Observability I isSimple × UniqueUpTo E

    private
      -- Every observable run admits a continuation to a safe point.
      reach : Observability I isSimple → CrossingPointReachability I isSimple
      -- Discard the bridge run but retain the chosen continuation.
      reach = returnability→crossingPointReachability I {isSimple}

    -- We can already compute a report with Observability alone.
    -- It may depend on the run supplied as evidence of reachability.
    extend : Observability I isSimple → Reachable → Category.ob A
    extend obs (_ , x , f) = meaning (reach obs f (x , refl))

    -- With determinism, even runs starting at different bridge states
    -- give reports related by E if they reach the same machine state.
    independent : ∀ {E} (deterministic : DeterministicObservability E)
      {z} (x y : B.ob) (f : C [ concreteState x , z ]) (g : C [ concreteState y , z ]) →
      E (extend (deterministic .fst) (z , x , f)) (extend (deterministic .fst) (z , y , g))
    -- Use f to establish reachability and compare the two chosen observations.
    independent (obs , unique) x y f g =
      unique x f (reach obs f (x , refl)) (reach obs g (y , refl))

    -- If doing nothing is simple, we could have observed immediately.
    -- Thus the extended meaning agrees with the original one up to E.
    agrees : ∀ {E} (deterministic : DeterministicObservability E)
      (idSimple : ∀ {z} → isSimple (Category.id C {z})) (x : B.ob) →
      E (extend (deterministic .fst) (concreteState x , x , Category.id C)) (abstractState x)
    -- Compare the chosen observation with the identity at x.
    agrees (obs , unique) idSimple x =
      unique x (Category.id C) (reach obs (Category.id C) (x , refl))
        (x , Category.id C , idSimple)

    -- This constrains what we can afford to call simple. Suppose a
    -- single instruction sets a flag with no I/O. If we can observe
    -- just before and just after it, and E distinguishes the two values,
    -- we cannot allow both doing nothing and setting the flag as simple
    -- continuations.
    simplePreservesMeaning : ∀ {E} → UniqueUpTo E →
      (∀ {z} → isSimple (Category.id C {z})) →
      (x y : B.ob) (f : C [ concreteState x , concreteState y ]) →
      isSimple f → E (abstractState x) (abstractState y)
    -- At x we can observe immediately or take f and observe at y.
    simplePreservesMeaning unique idle x y f sf =
      unique x (Category.id C) (x , Category.id C , idle) (y , f , sf)

module _ {ℓ} (X : Computation {ℓ}) (simple : Test X)
  (idSimple : ∀ {x} → simple (Category.id X {x})) where

  -- The identity is deterministically observable if doing nothing is
  -- simple and E relates the endpoints of all simple alternatives.
  deterministicObservabilityId : (E : Category.ob X → Category.ob X → Type ℓ) →
    (∀ {x y z} (f : X [ x , y ]) (g : X [ x , z ]) →
      simple f → simple g → E y z) →
    DeterministicObservability (idImpl X) simple E
  -- Return immediately for existence. Compare the endpoints of any two
  -- simple continuations for agreement.
  deterministicObservabilityId E agree = returnabilityId X simple idSimple , λ _ _ r s →
    agree (r .snd .fst) (s .snd .fst) (r .snd .snd) (s .snd .snd)
