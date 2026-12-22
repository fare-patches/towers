{-
  Interrupt a machine during an update. Two ways of finishing the
  update may lead to different machine states. Would they give the
  debugger the same answer?

  Observability lets us choose a recovery and explain the run.
  DeterministicObservability asks every permitted recovery from
  the interrupted state to agree on the abstract result up to E.
  It does not require the debugger to reconstruct the same history.
-}
module Towers.Observability where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test
open import Towers.Return

-- After running the machine, return to the abstract computation.
Observability : ∀ {ℓ} {A C : Computation {ℓ}} → Implementation A C → Test C → Type ℓ
Observability = Returnability

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open Implementation I

  -- A reachable state need not itself be a safe point.
  Reachable : Type ℓ
  Reachable = Σ[ z ∈ Category.ob C ] Σ[ x ∈ B.ob ] C [ concreteState x , z ]

  module _ (isSimple : Test C) where
    meaning : ∀ {z} → Recovery I isSimple z → Category.ob A
    meaning r = abstractState (r .fst)

    -- E can be equality or equivalence modulo simple reductions.
    UniqueUpTo : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
    UniqueUpTo E = (x : B.ob) {z : Category.ob C} → C [ concreteState x , z ] →
      (r s : Recovery I isSimple z) → E (meaning r) (meaning s)

    -- Recovery may take different paths. From the same reachable
    -- machine state, all simple recoveries must report the same
    -- abstract meaning up to E. The result is deterministic up to E.
    -- Called “Strong Observability” in Rideau2018Thesis, §3.2.5, pp. 64–65.
    DeterministicObservability : (Category.ob A → Category.ob A → Type ℓ) → Type ℓ
    DeterministicObservability E = Observability I isSimple × UniqueUpTo E

    private
      reach : Observability I isSimple → SafePointReachability I isSimple
      reach = returnability→safePointReachability I {isSimple}

    -- Report a meaning even when the interrupted state is not a safe point.
    extend : Observability I isSimple → Reachable → Category.ob A
    extend obs (_ , x , f) = meaning (reach obs x f)

    -- Two runs reaching the same machine state yield equivalent reports.
    independent : ∀ {E} (deterministic : DeterministicObservability E)
      {z} (x y : B.ob) (f : C [ concreteState x , z ]) (g : C [ concreteState y , z ]) →
      E (extend (deterministic .fst) (z , x , f)) (extend (deterministic .fst) (z , y , g))
    independent (obs , unique) x y f g =
      unique x f (reach obs x f) (reach obs y g)

    -- At a safe point we could have returned immediately.
    agrees : ∀ {E} (deterministic : DeterministicObservability E)
      (idSimple : ∀ {z} → isSimple (Category.id C {z})) (x : B.ob) →
      E (extend (deterministic .fst) (concreteState x , x , Category.id C)) (abstractState x)
    agrees (obs , unique) idSimple x =
      unique x (Category.id C) (reach obs x (Category.id C))
        (x , Category.id C , idSimple)

module _ {ℓ} (X : Computation {ℓ}) (simple : Test X)
  (idSimple : ∀ {x} → simple (Category.id X {x})) where

  -- Simple transitions from the same state must end in equivalent states.
  deterministicallyObservableId : (E : Category.ob X → Category.ob X → Type ℓ) →
    (∀ {x y z} (f : X [ x , y ]) (g : X [ x , z ]) →
      simple f → simple g → E y z) →
    DeterministicObservability (idImpl X) simple E
  deterministicallyObservableId E agree = returnableId X simple idSimple , λ _ _ r s →
    agree (r .snd .fst) (s .snd .fst) (r .snd .snd) (s .snd .snd)
