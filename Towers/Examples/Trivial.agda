{-
  Even StrongInterpretability can tell us very little.
  A specification can ignore everything the concrete computation does.
  A concrete computation can have no states at all. Or it can store a core
  dump of every possible abstract state without ever being able
  to execute the next instruction.

  In each case the concrete computation itself serves as the bridge.
  We can reconstruct the whole bridge run from the concrete run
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
    -- A functor giving every concrete run a meaning defines a bridge.
    implement : StraightImplementation A C
    implement = span C meaning 𝟙⟨ C ⟩

    -- The concrete run itself then supplies the entire transcript.
    strong : StrongInterpretability implement
    -- Strong interpretation uses only the concrete leg, here the identity.
    strong = strongInterpretabilityId {A = C}

module _ {ℓ} where
  Unit Zero : Computation {ℓ}
  Unit = TerminalCategory
  Zero = DiscreteCategory (⊥* , elim*)

  -- Every concrete run means doing nothing in the sole abstract state.
  implementsUnit : (C : Computation {ℓ}) → StraightImplementation Unit C
  -- Give every concrete state and transition the sole possible meaning.
  implementsUnit C = implement (Constant C Unit tt*)

  -- Forgetting everything abstractly still permits strong interpretation.
  unitStrong : (C : Computation {ℓ}) → StrongInterpretability (implementsUnit C)
  -- Apply strong to the constant functor.
  unitStrong C = strong (Constant C Unit tt*)

  -- There is no concrete state from which to demand an explanation.
  implementedByZero : (A : Computation {ℓ}) → StraightImplementation A Zero
  -- The empty concrete computation leaves no runs to interpret.
  implementedByZero A = implement (DiscFunc {A = ⊥* , elim*} {C = A} elim*)

  -- Strong interpretation holds vacuously on this empty domain.
  zeroStrong : (A : Computation {ℓ}) → StrongInterpretability (implementedByZero A)
  -- Apply strong to the unique functor out of Zero.
  zeroStrong A = strong (DiscFunc {A = ⊥* , elim*} {C = A} elim*)

-- The discrete category keeps just the identities and their transports.
-- Its homs are equalities of states, which must be sets. This holds
-- in particular whenever the abstract states themselves form a set.
module CoreDump {ℓ} (A : Computation {ℓ}) (states : isGroupoid (Category.ob A)) where
  -- Store every abstract state with only equality as a transition.
  C : Computation {ℓ}
  C = DiscreteCategory (Category.ob A , states)

  private
    -- Restore the stored state verbatim.
    restore : Functor C A
    restore = DiscFunc (λ a → a)

  -- Use the stored states themselves as the bridge.
  coreDump : StraightImplementation A C
  coreDump = implement restore

  -- The dump determines its entire bridge history.
  dumpStrong : StrongInterpretability coreDump
  -- The concrete projection is still the identity.
  dumpStrong = strong restore

  -- Every abstract state can be saved.
  save : (a : Category.ob A) → Bridge.Realizations coreDump a
  -- Store that state unchanged.
  save a = a , refl

  -- No choice of what counts as progress can make a dump run.
  halted : (D : Progress C ℓ) (x : Category.ob C) → Progress.Halted D x
  -- By path induction any proposed advance reduces to an identity.
  halted D x (y , p , step) =
    J (λ y p → Progress.isStuttering D {x} {y} p) (Progress.idIsNotProgress D) p step

  -- Even if we allow arbitrary extra work after the requested step,
  -- the whole run would still have to make abstract progress.
  noWeakRealizability : (D : Progress A ℓ) {x : Category.ob A} →
    Progress.Running D x → WeakRealizability coreDump → ⊥
  -- Request the progressing transition f. Appending k preserves its
  -- progress, whereas restoring a path between dumps can only stutter.
  noWeakRealizability D {x} (y , f , step) run with run x f
  ... | z , p , k , _ , eq =
    J (λ z p → Progress.isStuttering D (Functor.F-hom restore {x} {z} p))
      (subst (Progress.isStuttering D) (sym (Functor.F-id restore {x}))
        (Progress.idIsNotProgress D)) p
      (subst (Progress.isProgress D) (sym eq) (Progress.transʳ D f k step))

-- Even exact realization can leave us unable to change representation.
-- The abstract computation has one state, represented by either bit.
module OneWay where
  open import Cubical.Data.Bool using (false; true)
  open import Cubical.Data.Unit using (tt; isSetUnit*)
  open import Towers.Examples.Fixtures.Return using (Bottom)
  open import Towers.Appendix.Lifting using (Convertibility)
  open import Towers.Straight.Realizability using (StrongRealizabilityForAllTransitions)

  -- The concrete bit can be set but cannot be cleared.
  flags = implementsUnit Bottom

  -- Every abstract request can be fulfilled exactly.
  exact : StrongRealizabilityForAllTransitions flags
  -- Stay with whichever representation the caller supplied.
  exact x {tt*} f _ = x , Category.id Bottom , tt* , refl , isSetUnit* tt* tt* refl f

  -- Requiring a particular final representation can be impossible.
  cannotConvert : Convertibility flags → ⊥
  -- Converting true to false would require clearing the bit.
  cannotConvert convert = convert true false refl .fst tt
