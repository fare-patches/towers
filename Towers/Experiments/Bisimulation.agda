{-
  Can either computation follow every move of the other?

  Consider a program that can set a flag and a machine that
  represents only the unset flag. Every run between represented
  states translates both ways. Setting the flag has no match.
  See StoppedMachine in Counterexamples.TerminationSoundness.

  Interpretability fixes both bridge states before we ask about
  a run. In a bisimulation we fix only the starting pair. Either
  computation can move first. The other must match the effect
  and end up related again. Here a move is any transition of the
  computation, including identities and composites. To compare
  individual instructions we would have to designate those steps.

  Suppose bridge transitions preserve the effects we care about,
  and we have weak interpretability both ways. Then the missing
  condition is exactly coverage of reachable destinations on both
  sides. No need to represent states unreachable from the bridge.
-}
module Towers.Experiments.Bisimulation where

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

    Matches : Type ℓ
    Matches = (x : B.ob) {z : Category.ob H} (f : H [ homeState x , z ]) → Answer x f

    -- Forget the matching move and retain just its destination.
    matches→coverage : Matches → CoversDestinations
    matches→coverage match x f = PT.map (λ { (y , p , _) → y , p }) (match x f)

    -- Once we know a destination, fullness supplies the bridge run.
    -- Its other projection gives the matching move.
    coverage→matches : WeakInterpretability (converseSpan I) →
      (∀ {x y} (g : B [ x , y ]) → home (homeTransition g) ≡ away (awayTransition g)) →
      CoversDestinations → Matches
    coverage→matches full same cover x f =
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
  Bisimulation = Matches I a c × Matches reverse c a

  bisimulation→coverage : Bisimulation → CoversDestinations I × CoversDestinations reverse
  bisimulation→coverage (forth , back) =
    matches→coverage I a c forth , matches→coverage reverse c a back

  coverage→bisimulation : WeakInterpretability I → WeakInterpretability reverse →
    (∀ {x y} (g : B [ x , y ]) → a (abstractTransition g) ≡ c (concreteTransition g)) →
    CoversDestinations I × CoversDestinations reverse → Bisimulation
  coverage→bisimulation read write same (above , below) =
    coverage→matches I a c write same above ,
    coverage→matches reverse c a read (λ g → sym (same g)) below
