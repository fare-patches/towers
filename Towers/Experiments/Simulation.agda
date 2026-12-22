{-
  Can the concrete computation match every abstract transition,
  with the same visible effect, and leave the states related again?

  Suppose the abstract computation sends a message. A concrete
  transition can enqueue it. Whether that counts as a match depends
  on what we promise the user. Enqueuing may suffice for submission.
  Delivery requires more.

  Simulation uses the state pairs in the bridge. Strong realizability
  also requires a bridge transition accounting for the chosen match.
  The two existence claims coincide if the bridge records every
  matching pair of transitions and all its transitions preserve effects.

  To check what the program can do, let the abstract computation
  move first. To check what the machine can do, exchange the legs.
  Bisimulation asks for both. Here moves include identities and
  composites. The labels specify which effects we distinguish.
-}
module Towers.Experiments.Simulation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; squash₁)
open import Towers.Implementation
open import Towers.Realizability using (isStronglyRealizableForAllTransitions; Realization)
open import Towers.Test using (anyTransition)
open import Towers.Interpretability using (WeakInterpretability)

-- Label each transition by what the observer can distinguish.
Effect : ∀ {ℓ} → Computation {ℓ} → Type ℓ → Type ℓ
Effect C E = ∀ {x y} → C [ x , y ] → E

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open Implementation I

  CoversDestinations : Type ℓ
  CoversDestinations = (x : B.ob) {z : Category.ob A} →
    A [ abstractState x , z ] → ∥ Realizations z ∥₁

  module _ {E : Type ℓ} (abstractEffect : Effect A E) (concreteEffect : Effect C E) where
    -- The caller chooses f. We may choose any final pair over its
    -- target and any concrete run g with the same effect.
    Answer : (x : B.ob) {z : Category.ob A} → A [ abstractState x , z ] → Type ℓ
    Answer x {z} f = ∥ Σ[ y ∈ B.ob ] (abstractState y ≡ z) ×
      (Σ[ g ∈ C [ concreteState x , concreteState y ] ] abstractEffect f ≡ concreteEffect g) ∥₁

    Simulation : Type ℓ
    Simulation = (x : B.ob) {z : Category.ob A} (f : A [ abstractState x , z ]) → Answer x f

    PreservesEffects : Type ℓ
    PreservesEffects = ∀ {x y} (g : B [ x , y ]) →
      abstractEffect (abstractTransition g) ≡ concreteEffect (concreteTransition g)

    -- Exact realization supplies the whole bridge run. Project
    -- it to the machine and forget how it was justified.
    realization→simulation : PreservesEffects →
      isStronglyRealizableForAllTransitions I → Simulation
    realization→simulation same liftRun x f =
      PT.map (λ { (y , g , _ , p , q) → y , p , concreteTransition g ,
        (sym (λ i → abstractEffect (q i)) ∙ same g) }) (liftRun x f tt*)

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
