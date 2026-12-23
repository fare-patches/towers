{-
  What promise do we make when we say two states correspond?

  In a simulation the caller chooses an abstract transition. The
  machine must be able to match its visible effect and reach another
  related pair. The caller may then choose again. This is useful
  when the caller controls the choices. If the program leaves a
  choice to its implementation, we may only want to check that every
  machine behavior is allowed. For that question exchange the legs.
  Bisimulation asks for both guarantees on the same relation.

  A related pair need not be a place where we can interrupt or resume
  a machine. In a skew implementation we may observe at O and resume
  at R. Each roundtrip accounts for a run between those points. It
  need not enable another request of the same kind at its destination.
  In Counterexamples.MissingLift.Alternating the two sets of crossing
  points are disjoint. Both roundtrips work. Neither set by itself
  supports simulation, although the whole bridge is a bisimulation.
  Counterexamples.BranchChoice shows what happens when one machine
  commits to one of two permitted branches.

  Here the relation consists of the pairs represented by this bridge.
  Failure for that relation leaves open what another relation could do.
  Moves include identities and composites. We choose the visible effects.

  Two independent questions matter for reflection. Do we get to keep
  the matching move? Does the bridge record how the two moves correspond?
  SplitSimulation keeps the match. Simulation asserts its existence
  separately for each request. Either can ignore the bridge transitions.
  In Counterexamples.Omission each side can match the other's event,
  yet the bridge contains no record of the event.

  The last section asks when we can include pending work in the
  relation and still let the caller choose the next transition.
-}
module Towers.Appendix.Simulation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; squash₁)
open import Towers.Implementation
open import Towers.Realizability using
  (isStronglyRealizableForAllTransitions; StrongRealizabilityForAllTransitions; Realization; Realizability)
open import Towers.Test using (anyTransition; Test; ClosureUnderComposition)
open import Towers.Appendix.SlackSpan using (withSlack; HasResiduals; realizeAfterSlack)
open import Towers.Interpretability using (WeakInterpretability)

-- Label each transition by what the observer can distinguish.
Effect : ∀ {ℓ} → Computation {ℓ} → Type ℓ → Type ℓ
Effect C E = ∀ {x y} → C [ x , y ] → E

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open Implementation I

  -- This asks only for a representative at the exact destination.
  -- We learn nothing yet about getting there on the machine.
  CoversDestinations : Type ℓ
  CoversDestinations = (x : B.ob) {z : Category.ob A} →
    A [ abstractState x , z ] → ∥ Realizations z ∥₁

  module _ {E : Type ℓ} (abstractEffect : Effect A E) (concreteEffect : Effect C E) where
    -- The caller chooses f. We may choose any final pair over its
    -- target and any concrete run g with the same effect.
    Match : (x : B.ob) {z : Category.ob A} → A [ abstractState x , z ] → Type ℓ
    Match x {z} f = Σ[ y ∈ B.ob ] (abstractState y ≡ z) ×
      (Σ[ g ∈ C [ concreteState x , concreteState y ] ] abstractEffect f ≡ concreteEffect g)

    SplitSimulation : Type ℓ
    SplitSimulation = (x : B.ob) {z : Category.ob A} (f : A [ abstractState x , z ]) → Match x f

    Answer : (x : B.ob) {z : Category.ob A} → A [ abstractState x , z ] → Type ℓ
    Answer x f = ∥ Match x f ∥₁

    Simulation : Type ℓ
    Simulation = (x : B.ob) {z : Category.ob A} (f : A [ abstractState x , z ]) → Answer x f

    splitSimulation→simulation : SplitSimulation → Simulation
    splitSimulation→simulation match x f = PT.∣ match x f ∣₁

    PreservesEffects : Type ℓ
    PreservesEffects = ∀ {x y} (g : B [ x , y ]) →
      abstractEffect (abstractTransition g) ≡ concreteEffect (concreteTransition g)

    -- Exact realization supplies the whole bridge run. Project
    -- it to the machine and forget how it was justified.
    forgetBridge : PreservesEffects → ∀ x {z} (f : A [ abstractState x , z ]) →
      Realization I (anyTransition C) x f → Match x f
    forgetBridge same x f (y , g , _ , p , q) =
      y , p , concreteTransition g , sym (λ i → abstractEffect (q i)) ∙ same g

    exact→splitSimulation : PreservesEffects →
      StrongRealizabilityForAllTransitions I → SplitSimulation
    exact→splitSimulation same run x f = forgetBridge same x f (run x f tt*)

    realization→simulation : PreservesEffects →
      isStronglyRealizableForAllTransitions I → Simulation
    realization→simulation same liftRun x f =
      PT.map (forgetBridge same x f) (liftRun x f tt*)

    -- To go back, it suffices to record every matching pair. We do
    -- not require a unique record or that the two translations undo
    -- each other's choices.
    splitSimulation→exact :
      (∀ x y (f : A [ abstractState x , abstractState y ])
        (g : C [ concreteState x , concreteState y ]) →
        abstractEffect f ≡ concreteEffect g →
        Σ[ h ∈ B [ x , y ] ] (abstractTransition h ≡ f) × (concreteTransition h ≡ g)) →
      SplitSimulation → StrongRealizabilityForAllTransitions I
    splitSimulation→exact recordPair match x f _ with match x f
    ... | y , p , g , e = subst (λ z → (h : A [ abstractState x , z ]) →
      abstractEffect h ≡ concreteEffect g → Realization I (anyTransition C) x h)
      p (λ h eq → let k , a , _ = recordPair x y h g eq in y , k , tt* , refl , a) f e

    -- Conversely, the state relation alone need not tell us which
    -- pairs of runs the bridge records (Counterexamples.Omission).
    -- It suffices that every matching pair has a common lift.
    simulation→realization :
      (∀ x y (f : A [ abstractState x , abstractState y ])
        (g : C [ concreteState x , concreteState y ]) →
        abstractEffect f ≡ concreteEffect g →
        ∥ Σ[ h ∈ B [ x , y ] ] (abstractTransition h ≡ f) × (concreteTransition h ≡ g) ∥₁) →
      Simulation → isStronglyRealizableForAllTransitions I
    simulation→realization both match x f _ =
      PT.rec squash₁ (λ { (y , p , g , e) → finish y g p f e }) (match x f)
      where
      finish : ∀ y (g : C [ concreteState x , concreteState y ]) {z}
        (p : abstractState y ≡ z) (h : A [ abstractState x , z ]) →
        abstractEffect h ≡ concreteEffect g → ∥ Realization I (anyTransition C) x h ∥₁
      finish y g p = subst (λ z → (h : A [ abstractState x , z ]) →
        abstractEffect h ≡ concreteEffect g → ∥ Realization I (anyTransition C) x h ∥₁)
        p (λ h e → PT.map (λ { (k , eq , _) → y , k , tt* , refl , eq }) (both x y h g e))

    -- Forget the matching move and retain just its destination.
    simulation→coverage : Simulation → CoversDestinations
    simulation→coverage match x f = PT.map (λ { (y , p , _) → y , p }) (match x f)

    -- Once we know a destination, fullness supplies the bridge run.
    -- Its other projection gives the matching move.
    coverage→simulation : WeakInterpretability (converseSpan I) →
      PreservesEffects →
      CoversDestinations → Simulation
    coverage→simulation full same cover x f =
      PT.rec squash₁ (λ { (y , p) → finish y p f }) (cover x f)
      where
      finish : (y : B.ob) {z : Category.ob A} (p : abstractState y ≡ z)
        (h : A [ abstractState x , z ]) → Answer x h
      finish y p = subst (λ z → (h : A [ abstractState x , z ]) → Answer x h)
        p (λ h → PT.map (λ { (g , e) →
          y , refl , concreteTransition g , cong abstractEffect (sym e) ∙ same g }) (full x y h))

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         {E : Type ℓ} (a : Effect A E) (c : Effect C E) where
  open Implementation I
  private reverse = converseSpan I

  -- This tests the state relation represented by this bridge.
  -- A pointed comparison also needs an initial pair in the relation.
  Bisimulation : Type ℓ
  Bisimulation = Simulation I a c × Simulation reverse c a

  bisimulation→coverage : Bisimulation → CoversDestinations I × CoversDestinations reverse
  bisimulation→coverage (forth , back) =
    simulation→coverage I a c forth , simulation→coverage reverse c a back

  coverage→bisimulation : WeakInterpretability I → WeakInterpretability reverse →
    PreservesEffects I a c →
    CoversDestinations I × CoversDestinations reverse → Bisimulation
  coverage→bisimulation read write same (above , below) =
    coverage→simulation I a c write same above ,
    coverage→simulation reverse c a read (λ g → sym (same g)) below

-- In withSlack a related pair remembers the advance p we have
-- already made. To answer f, we need work g from where p left us
-- and an allowed advance q after f, with p ⋆ g ≡ f ⋆ q.
-- If advances on either end are silent we can report exactly the
-- effect of f. Merely calling the advances silent supplies no such
-- square. See delayedCannotSimulate in Counterexamples.BranchChoice.
module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (S : Test A) {E : Type ℓ} (a : Effect A E) (c : Effect C E) where
  private module A = Category A

  simulateAfterSlack :
    (∀ {x y z} (p : A [ x , y ]) (g : A [ y , z ]) → S p → a (p A.⋆ g) ≡ a g) →
    (∀ {x y z} (f : A [ x , y ]) (q : A [ y , z ]) → S q → a (f A.⋆ q) ≡ a f) →
    PreservesEffects I a c → ClosureUnderComposition {C = A} S →
    HasResiduals I S → Realizability I S → SplitSimulation (withSlack I S) a c
  simulateAfterSlack before after same join residual run =
    exact→splitSimulation (withSlack I S) a c (λ {x} {y} → silent {x} {y})
      (realizeAfterSlack I S join residual run)
    where
    silent : PreservesEffects (withSlack I S) a c
    silent {(((_ , x) , p) , sp)} {(((_ , y) , q) , sq)} ((f , u) , square) =
      sym (after f q sq) ∙ sym (cong (λ h → a h) square) ∙
      before p (Implementation.abstractTransition I {x} {y} u) sp ∙ same u
