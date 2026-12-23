{-
  Even StrongInterpretability can tell us very little.
  A specification can ignore everything the machine does.
  A machine can have no states at all. Or it can store a core
  dump of every possible program state without ever being able
  to execute the next instruction.

  In each case the machine itself serves as the bridge.
  We can reconstruct the whole bridge run from the machine run
  by handing back exactly what we were given.
-}
module Towers.Examples.Trivial where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥; ⊥*; elim*)
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functors.Constant using (Constant)
open import Cubical.Categories.Instances.Discrete
open import Cubical.Categories.Instances.Terminal using (TerminalCategory)
open import Cubical.Categories.Span.Base using (span)
open import Towers.Straight.Base
open import Towers.Straight.Interpretability
open import Towers.Straight.Realizability using (WeakRealizability)
open import Towers.Liveness.Progress using (Progress)

private
  module _ {ℓ} {A C : Computation {ℓ}} (meaning : Functor C A) where
    implement : StraightImplementation A C
    implement = span C meaning 𝟙⟨ C ⟩

    strong : StrongInterpretability implement
    strong = strongInterpretabilityId {A = C}

module _ {ℓ} where
  Unit Zero : Computation {ℓ}
  Unit = TerminalCategory
  Zero = DiscreteCategory (⊥* , elim*)

  -- Every machine run means doing nothing in the sole abstract state.
  implementsUnit : (C : Computation {ℓ}) → StraightImplementation Unit C
  implementsUnit C = implement (Constant C Unit tt*)

  unitStrong : (C : Computation {ℓ}) → StrongInterpretability (implementsUnit C)
  unitStrong C = strong (Constant C Unit tt*)

  -- There is no machine state from which to demand an explanation.
  implementedByZero : (A : Computation {ℓ}) → StraightImplementation A Zero
  implementedByZero A = implement (DiscFunc {A = ⊥* , elim*} {C = A} elim*)

  zeroStrong : (A : Computation {ℓ}) → StrongInterpretability (implementedByZero A)
  zeroStrong A = strong (DiscFunc {A = ⊥* , elim*} {C = A} elim*)

-- The discrete category keeps just the identities and their transports.
-- Its homs are equalities of states, which must be sets. This holds
-- in particular whenever the program states themselves form a set.
module CoreDump {ℓ} (A : Computation {ℓ}) (states : isGroupoid (Category.ob A)) where
  C : Computation {ℓ}
  C = DiscreteCategory (Category.ob A , states)

  private
    restore : Functor C A
    restore = DiscFunc (λ a → a)

  coreDump : StraightImplementation A C
  coreDump = implement restore

  dumpStrong : StrongInterpretability coreDump
  dumpStrong = strong restore

  save : (a : Category.ob A) → Bridge.Realizations coreDump a
  save a = a , refl

  -- No choice of what counts as progress can make a dump run.
  halted : (D : Progress C ℓ) (x : Category.ob C) → Progress.Halted D x
  halted D x (y , p , step) =
    J (λ y p → Progress.isStuttering D {x} {y} p) (Progress.idIsNotProgress D) p step

  -- Even if we allow arbitrary extra work after the requested step,
  -- the whole run would still have to make abstract progress.
  noWeakRealizability : (D : Progress A ℓ) {x : Category.ob A} →
    Progress.Running D x → WeakRealizability coreDump → ⊥
  noWeakRealizability D {x} (y , f , step) run with run x f
  ... | z , p , k , _ , eq =
    J (λ z p → Progress.isStuttering D (Functor.F-hom restore {x} {z} p))
      (subst (Progress.isStuttering D) (sym (Functor.F-id restore {x}))
        (Progress.idIsNotProgress D)) p
      (subst (Progress.isProgress D) (sym eq) (Progress.transʳ D f k step))
