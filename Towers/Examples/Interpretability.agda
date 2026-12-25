{-
  What can we recover from a concrete run with given endpoints?
  Omission loses a run altogether. TurnCount can always choose an
  explanation, but its choices can disagree under composition.
  Confusion separates agreement on the abstract run from uniqueness
  of the bridge run. Trivial asks how little we can get away with
  even under strong interpretability.
-}
module Towers.Examples.Interpretability where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Data.Empty using (⊥; isProp⊥; ⊥*; elim*)
open import Cubical.Data.Sigma using (fst; snd; _,_)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Towers.Straight.Base
open import Towers.Straight.Interpretability

{-
  Omission violates fullness. The only state is observable and the
  concrete leg is faithful, but the event has no lift.
-}
module Omission where
  open import Cubical.Data.Unit using (Unit; tt; tt*)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Categories.Functor.Properties using (isFullyFaithful→Full)
  open import Towers.Straight.Return using (CrossingPointReachability)
  open import Towers.Straight.Observability using (Observability)
  open import Towers.Examples.Fixtures.Events

  private
    -- Include only the empty transition of Events.
    includeId : Functor Silent Events
    includeId .Functor.F-ob x = x
    includeId .Functor.F-hom _ = true
    includeId .Functor.F-id = refl
    includeId .Functor.F-seq _ _ = refl

    -- The bridge represents the sole state but records no event.
    silentOnly : Bridge Silent Events
    silentOnly = S.span Silent 𝟙⟨ Silent ⟩ includeId

  -- Two lifts of the same run agree whenever they exist.
  faithful : Functor.isFaithful includeId
  -- There is only one bridge transition.
  faithful _ _ _ _ _ = refl

  -- The event itself has no lift.
  missing : Functor.isFull includeId → ⊥
  -- Its image would have to be both true and false.
  missing all = PT.rec isProp⊥ (λ w → true≢false (w .snd)) (all tt tt false)

  -- Faithfulness alone therefore falls short of full faithfulness.
  notFullyFaithful : Functor.isFullyFaithful includeId → ⊥
  -- Extract fullness and ask for the missing event.
  notFullyFaithful h = missing (isFullyFaithful→Full {F = includeId} h)

  -- No continuation can undo the missing event.
  crossingPointReachable : CrossingPointReachability silentOnly (λ _ → Unit)
  -- Stay at the only point, regardless of the run just taken.
  crossingPointReachable x f = tt , true , tt

  -- Reachability alone does not explain the observed run.
  noObservability : Observability silentOnly (λ _ → Unit) → ⊥
  -- Once emitted, the event survives every continuation.
  noObservability recover with recover tt {tt} false
  ... | _ , _ , _ , _ , eq = true≢false eq

  -- Give both computations the same visible event. Each can match
  -- the other's event exactly. The bridge still records only the
  -- identity, so its concrete leg still fails fullness.
  open import Towers.Appendix.Simulation using (Bisimulation; SplitSimulation; splitSimulation→simulation)

  -- Use the same incomplete bridge between two copies of Events.
  silentBridge : Bridge Events Events
  silentBridge = S.span Silent includeId includeId

  -- Matching needs no record of the move in this bridge.
  chooseMatch : SplitSimulation silentBridge (λ f → f) (λ f → f)
  -- Answer each event with itself.
  chooseMatch x f = tt , refl , f , refl

  -- Both directions of simulation hold.
  matchingEvents : Bisimulation silentBridge (λ f → f) (λ f → f)
  -- The legs coincide, so the same strategy works in either direction.
  matchingEvents = both , both
    where both = splitSimulation→simulation silentBridge (λ f → f) (λ f → f) chooseMatch

  -- Even weak interpretation would require the omitted run.
  noInterpretation : WeakInterpretability silentBridge → ⊥
  -- Apply missing to the concrete leg.
  noInterpretation = missing

  open import Towers.Straight.Realizability using (isStronglyRealizableForAllTransitions)

  -- The same omission blocks exact realization on the abstract leg.
  noRealization : isStronglyRealizableForAllTransitions silentBridge → ⊥
  -- Request the event and inspect the projection of the proposed lift.
  noRealization liftRun = PT.rec isProp⊥
    (λ { (_ , _ , _ , _ , q) → true≢false (λ i → q i) }) (liftRun tt {tt} false tt*)

{-
  The dancer faces left at every safe point. The abstract transition
  counts how many complete turns she made. The concrete run
  records nothing, so any count explains it.

  We can always answer “one turn”. Asked twice, we account for two
  turns. Asked once about the same two runs taken together, we still
  answer “one turn”. Even sticking to the same SplitWeakInterpretability
  strategy needn't give consistent answers.

  The same construction works for any monoid of abstract effects.
  Ordinary Interpretability would force all those effects to agree.
-}
module TurnCount where
  open import Cubical.Data.Unit using (tt*; isSetUnit*)
  open import Cubical.Data.Nat using (znots; predℕ)
  open import Cubical.Algebra.Monoid using (Monoid; MonoidStr)
  open import Cubical.Algebra.Monoid.Instances.Nat using (NatMonoid)
  open import Cubical.Categories.Span.Base using (converseSpan)
  open import Towers.Examples.Fixtures.Erasure using (Unit; implementsUnit; module Effects)

  module Erase {ℓ} (M : Monoid ℓ) where
    open MonoidStr (snd M) using (ε)
    open Effects M public

    -- The bridge records the entire abstract effect. Unit erases it.
    implementedByUnit : StraightImplementation oneState Unit
    -- Reverse the implementation that forgets the monoid.
    implementedByUnit = converseSpan (implementsUnit oneState)

    -- Any fixed monoid element explains every concrete run.
    always : fst M → SplitWeakInterpretability implementedByUnit
    -- The sole concrete hom-set identifies its image with the given run.
    always m _ _ f = m , isSetUnit* tt* tt* refl f

    -- Hence an explanation always exists.
    weak : WeakInterpretability implementedByUnit
    -- Choose the monoid unit and forget the choice.
    weak = splitWeak→weak implementedByUnit (always ε)

    -- Agreement of all explanations forces all monoid elements to coincide.
    agreement : Interpretability implementedByUnit → isProp (fst M)
    -- Their images in Unit agree automatically.
    agreement (_ , agree) x y = agree {tt*} {tt*} x y refl

  open Erase NatMonoid

  -- Always explain the run as one turn, even for the empty run.
  oneTurn : SplitWeakInterpretability implementedByUnit
  oneTurn = always 1

  -- Ordinary interpretability fails for natural turn counts.
  notInterpretable : Interpretability implementedByUnit → ⊥
  -- Compare the explanations zero and one.
  notInterpretable ordinary = znots (agreement ordinary 0 1)

  -- Counting the parts gives two turns. Counting their composite gives one.
  inconsistent : (f g : Unit [ tt* , tt* ]) →
    (fst (oneTurn tt* tt* f) ⋆⟨ oneState ⟩ fst (oneTurn tt* tt* g)) ≡
      fst (oneTurn tt* tt* (f ⋆⟨ Unit ⟩ g)) → ⊥
  -- Taking predecessors of the alleged equality would identify zero and one.
  inconsistent f g eq = znots (cong predℕ (sym eq))

{-
  Confusion of transitions violates faithfulness. The concrete leg sends
  both the event and the identity to the same concrete transition.
  Vary the abstract leg to distinguish ambiguity from redundancy.
  If both legs erase the event, we can still recover the abstract
  transition. The event is then just an unused bit on a lift.
  If only the abstract leg erases it, even the lift is unique.
-}
module Confusion where
  open import Cubical.Foundations.Equiv using (idEquiv)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Categories.Span.Descent using (module Descent)
  open import Cubical.Categories.Span.Relation using (isLocallyLeftUnique)
  open import Cubical.Categories.Functor.Properties using (isFullyFaithful→Faithful)
  open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
  open import Towers.Examples.Fixtures.Events

  private
    -- Send both the event and the empty run to the sole silent run.
    erase : Functor Events Silent
    erase .Functor.F-ob x = x
    erase .Functor.F-hom _ = tt
    erase .Functor.F-id = refl
    erase .Functor.F-seq _ _ = refl

    -- The concrete leg even has chosen lifts, but φ distinguishes them.
    ambiguous = S.span Events 𝟙⟨ Events ⟩ erase

  -- The concrete computation may handle an internal event without changing
  -- anything in the abstract computation.
  silentEvent = S.span Events erase 𝟙⟨ Events ⟩

  -- The event is still recoverable when only the abstract leg erases it.
  silentEventFullyFaithful : Functor.isFullyFaithful (S.Span.right silentEvent)
  -- The concrete leg is the identity on transitions.
  silentEventFullyFaithful _ _ = idEquiv _ .snd

  -- Every silent transition has an explanation.
  full : Functor.isFull erase
  -- The empty run suffices.
  full _ _ _ = ∣ true , refl ∣₁

  -- The two explanations disagree when the abstract leg retains the event.
  ambiguousMeaning : isLocallyLeftUnique ambiguous → ⊥
  -- Agreement would identify true and false.
  ambiguousMeaning d = true≢false (d true false refl)

  private
    -- Same concrete leg, now φ agrees on its fibers without j being faithful.
    agreed = S.span Events erase erase

  -- The concrete leg cannot distinguish the two bridge runs.
  nonfaithful : Functor.isFaithful erase → ⊥
  -- Both erase to the same transition.
  nonfaithful faithful = true≢false (faithful tt tt true false refl)

  -- When both legs erase, all explanations agree on their abstract image.
  locallyInjective : isLocallyLeftUnique agreed
  -- The abstract computation has just one transition.
  locallyInjective _ _ _ = refl

  -- Fullness and agreement still allow distinct lifts.
  notFullyFaithful : Functor.isFullyFaithful erase → ⊥
  -- Full faithfulness would give the faithfulness just refuted.
  notFullyFaithful h = nonfaithful (isFullyFaithful→Faithful {F = erase} h)

  interpretation = Descent.descend agreed full locallyInjective

  -- Existence alone leaves the abstract event undecided.
  weakOnly : WeakInterpretability ambiguous
  -- Reuse fullness of erase.
  weakOnly = full

  -- Weak interpretability therefore need not give an agreed meaning.
  ambiguousNotInterpretable : Interpretability ambiguous → ⊥
  -- Apply the agreement component to the two conflicting runs.
  ambiguousNotInterpretable (_ , agree) = ambiguousMeaning agree

  -- Agreement allows the unused bit. Faithful interpretability forbids it.
  interpretable : Interpretability agreed
  -- Pair existence with agreement after erasing on both sides.
  interpretable = full , locallyInjective

  -- Agreement still does not recover the original bridge run.
  notFaithful : FaithfulInterpretability agreed → ⊥
  -- The concrete leg is the same erase functor as before.
  notFaithful = notFullyFaithful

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
module Trivial where
  open import Cubical.Data.Unit using (tt*)
  open import Cubical.Categories.Functors.Constant using (Constant)
  open import Cubical.Categories.Instances.Discrete
  open import Cubical.Categories.Span.Base using (span)
  open import Towers.Straight.Realizability using (WeakRealizability)
  open import Towers.Liveness.Progress using (Progress)
  open import Towers.Examples.Fixtures.Erasure using (Unit; implementsUnit)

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
    Zero : Computation {ℓ}
    Zero = DiscreteCategory (⊥* , elim*)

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
