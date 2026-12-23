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
module Towers.Observability where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Crossability using (TotalCrossability)
open import Towers.Implementation
open import Towers.Test
open import Towers.Return

-- The machine has already run. We must accept its past, including
-- any effects it has produced. We can choose how to continue within
-- the observation budget, but must explain the entire run.
Observability : ∀ {ℓ} {A C : Computation {ℓ}} → Implementation A C → Test C → Type ℓ
Observability = Returnability

-- From any concrete state, reach a point we can observe within
-- the given budget. There is no previous run to explain here.
TotalObservationReachability : ∀ {ℓ} {A C : Computation {ℓ}} → Implementation A C → Test C → Type ℓ
TotalObservationReachability I = TotalCrossability (converseSpan I)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open Implementation I

  -- A reachable state need not itself be a crossing point.
  Reachable : Type ℓ
  Reachable = Σ[ z ∈ Category.ob C ] Σ[ x ∈ B.ob ] C [ concreteState x , z ]

  module _ (isSimple : Test C) where
    meaning : ∀ {z} → Recovery I isSimple z → Category.ob A
    meaning r = abstractState (r .fst)

    -- The incoming run establishes that z is reachable. Compare every
    -- pair of simple recoveries from z, even if neither was chosen by
    -- our observation procedure. E specifies which distinctions matter,
    -- for instance equality of source states or agreement on their outputs.
    -- We need no laws for E here.
    UniqueUpTo : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
    UniqueUpTo E = (x : B.ob) {z : Category.ob C} → C [ concreteState x , z ] →
      (r s : Recovery I isSimple z) → E (meaning r) (meaning s)

    -- Observability supplies a recovery. UniqueUpTo alone would hold
    -- vacuously at a state from which we could never observe anything.
    -- Called “Strong Observability” in Rideau2018Thesis, §3.2.5, pp. 64–65.
    DeterministicObservability : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
    DeterministicObservability E = Observability I isSimple × UniqueUpTo E

    private
      reach : Observability I isSimple → CrossingPointReachability I isSimple
      reach = returnability→crossingPointReachability I {isSimple}

    -- We can already compute a report with Observability alone.
    -- It may depend on the run supplied as evidence of reachability.
    extend : Observability I isSimple → Reachable → Category.ob A
    extend obs (_ , x , f) = meaning (reach obs x f)

    -- With determinism, even runs starting at different bridge states
    -- give reports related by E if they reach the same machine state.
    independent : ∀ {E} (deterministic : DeterministicObservability E)
      {z} (x y : B.ob) (f : C [ concreteState x , z ]) (g : C [ concreteState y , z ]) →
      E (extend (deterministic .fst) (z , x , f)) (extend (deterministic .fst) (z , y , g))
    independent (obs , unique) x y f g =
      unique x f (reach obs x f) (reach obs y g)

    -- If doing nothing is simple, we could have observed immediately.
    -- Thus the extended meaning agrees with the original one up to E.
    agrees : ∀ {E} (deterministic : DeterministicObservability E)
      (idSimple : ∀ {z} → isSimple (Category.id C {z})) (x : B.ob) →
      E (extend (deterministic .fst) (concreteState x , x , Category.id C)) (abstractState x)
    agrees (obs , unique) idSimple x =
      unique x (Category.id C) (reach obs x (Category.id C))
        (x , Category.id C , idSimple)

    -- This constrains what we can afford to call simple. Suppose a
    -- single instruction sets a flag with no I/O. If we can observe
    -- just before and just after it, and E distinguishes the two values,
    -- we cannot allow both doing nothing and setting the flag as simple
    -- recoveries. Compare those two choices at the first point.
    simplePreservesMeaning : ∀ {E} → UniqueUpTo E →
      (∀ {z} → isSimple (Category.id C {z})) →
      (x y : B.ob) (f : C [ concreteState x , concreteState y ]) →
      isSimple f → E (abstractState x) (abstractState y)
    simplePreservesMeaning unique idle x y f sf =
      unique x (Category.id C) (x , Category.id C , idle) (y , f , sf)

module _ {ℓ} (X : Computation {ℓ}) (simple : Test X)
  (idSimple : ∀ {x} → simple (Category.id X {x})) where

  -- Simple transitions from the same state must end in equivalent states.
  deterministicallyObservableId : (E : Category.ob X → Category.ob X → Type ℓ) →
    (∀ {x y z} (f : X [ x , y ]) (g : X [ x , z ]) →
      simple f → simple g → E y z) →
    DeterministicObservability (idImpl X) simple E
  deterministicallyObservableId E agree = returnableId X simple idSimple , λ _ _ r s →
    agree (r .snd .fst) (s .snd .fst) (r .snd .snd) (s .snd .snd)
