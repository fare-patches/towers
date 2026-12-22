{-
  If Home makes a move, can Away match its effect and leave
  the two computations related again? Simulation lets Home
  choose the move. Bisimulation lets either side choose.

  At each bridge state we ask for a match for every transition,
  including identities and composites. The matching move must
  have the same effect. We choose the final pair in the bridge.
  We need no bridge transition between the two pairs.

  WeakInterpretability of the reverse journey fixes both pairs
  in advance and asks for a bridge transition. This helps only
  if the destination has a representative. Observability can
  carry us beyond that destination before reporting a result.
  See Counterexamples.MissingLift and Counterexamples.Omission.

  If bridge transitions preserve effects and we have weak
  interpretability in the required direction, simulation amounts
  to coverage of reachable destinations. The same argument in
  both directions characterizes bisimulation.
-}
module Towers.Simulation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; squash₁)
open import Towers.Implementation
open import Towers.Interpretability using (WeakInterpretability)

-- Label each transition by what the observer can distinguish.
Effect : ∀ {ℓ} → Computation {ℓ} → Type ℓ → Type ℓ
Effect C E = ∀ {x y} → C [ x , y ] → E

module _ {ℓ} {H K : Computation {ℓ}} (I : Journey H K) where
  open Journey I

  CoversDestinations : Type ℓ
  CoversDestinations = (x : B.ob) {z : Category.ob H} →
    H [ homeState x , z ] → ∥ Destinations z ∥₁

  module _ {E : Type ℓ} (home : Effect H E) (away : Effect K E) where
    Answer : (x : B.ob) {z : Category.ob H} → H [ homeState x , z ] → Type ℓ
    Answer x {z} f = ∥ Σ[ y ∈ B.ob ] (homeState y ≡ z) ×
      (Σ[ g ∈ K [ awayState x , awayState y ] ] home f ≡ away g) ∥₁

    Simulation : Type ℓ
    Simulation = (x : B.ob) {z : Category.ob H} (f : H [ homeState x , z ]) → Answer x f

    -- Forget the matching move and retain just its destination.
    simulation→coverage : Simulation → CoversDestinations
    simulation→coverage match x f = PT.map (λ { (y , p , _) → y , p }) (match x f)

    -- Once we know a destination, fullness supplies the bridge run.
    -- Its other projection gives the matching move.
    coverage→simulation : WeakInterpretability (converseSpan I) →
      (∀ {x y} (g : B [ x , y ]) → home (homeTransition g) ≡ away (awayTransition g)) →
      CoversDestinations → Simulation
    coverage→simulation full same cover x f =
      PT.rec squash₁ (λ { (y , p) → finish y p f }) (cover x f)
      where
      finish : (y : B.ob) {z : Category.ob H} (p : homeState y ≡ z)
        (h : H [ homeState x , z ]) → Answer x h
      finish y p = subst (λ z → (h : H [ homeState x , z ]) → Answer x h)
        p (λ h → PT.map (λ { (g , e) →
          y , refl , awayTransition g , cong home (sym e) ∙ same g }) (full x y h))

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
    (∀ {x y} (g : B [ x , y ]) → a (abstractTransition g) ≡ c (concreteTransition g)) →
    CoversDestinations I × CoversDestinations reverse → Bisimulation
  coverage→bisimulation read write same (above , below) =
    coverage→simulation I a c write same above ,
    coverage→simulation reverse c a read (λ g → sym (same g)) below
