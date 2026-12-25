{-
  In the forward direction the concrete computation must match
  every abstract move (Simulation I). In the backward direction
  we ask for an abstract account of each concrete move
  (Simulation (converseSpan I)).
  These directions follow CompCert's Smallstep. Here moves include
  identities and composites, and we impose no further conditions
  on initial states, termination or infinite stuttering.

  A match must have the same visible effect and leave the states
  related again. Exact realization also gives the bridge run that
  explains the match. See Examples.Interpretability.Omission.

  A caller who chooses the next abstract move can demand a choice
  the implementation has already settled (Examples.BranchChoice).
  A challenger who stops between safe points can demand a match
  where the implementation only promises to finish (Examples.Endpoints).

  Silent work can accumulate without bound even as visible requests
  are met (Examples.Residual.AccumulatingSlack). A strategy for both
  directions can even match endless concrete work
  with repeated abstract identities (Examples.Residual.Spinning).
  This game checks each reply. Divergence-sensitive games impose
  further conditions on infinite plays.
-}
module Towers.Appendix.Simulation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Towers.Bridge
open import Towers.Straight.Realizability using
  (StrongRealizabilityForAllTransitions; Realization; Realizability)
open import Towers.Test using (anyTransition; Test; ComposableTests)
open import Towers.Appendix.SlackSpan using (withSlack; HasResiduals; realizeAfterSlack)

-- A metacomputation can play the following game. Starting from
-- a related pair of states, the challenger chooses an abstract move.
-- We answer with a concrete move of the same visible effect and
-- a new related pair. The challenger can immediately play again
-- from that pair. In the bisimulation game the challenger can
-- also choose which side to play on at each round.
--
-- SplitSimulation gives us a strategy for answering abstract moves.
-- Simulation only says an answer exists. To play either side we
-- need a strategy in each direction.
--
-- A straight implementation lets us use the safe point at the end
-- of one round as the starting point of the next without advancing
-- either computation (see Towers.Straight.AsSkew). If the challenger
-- also demands a bridge run implementing the exact abstract move,
-- StrongRealizabilityForAllTransitions supplies it. PreservesEffects
-- ensures the concrete move passes the game's effect check.
--
-- In a skew implementation we may have to advance the abstract computation
-- before we can realize again. A choice the challenger could make
-- at the observation point may already be lost by then.

-- Label each transition by what the observer can distinguish.
Effect : ∀ {ℓ} → Computation {ℓ} → Type ℓ → Type ℓ
Effect C E = ∀ {x y} → C [ x , y ] → E

module _ {ℓ} {A C : Computation {ℓ}} (I : Bridge A C) where
  open Bridge I

  module _ {E : Type ℓ} (abstractEffect : Effect A E) (concreteEffect : Effect C E) where
    -- The caller chooses f. We may choose any final pair over its
    -- target and any concrete run g with the same effect.
    Match : (x : B.ob) {z : Category.ob A} → A [ abstractState x , z ] → Type ℓ
    Match x {z} f = Σ[ y ∈ B.ob ] (abstractState y ≡ z) ×
      (Σ[ g ∈ C [ concreteState x , concreteState y ] ] abstractEffect f ≡ concreteEffect g)

    -- Keep the destination and matching run for each request.
    SplitSimulation : Type ℓ
    SplitSimulation = (x : B.ob) {z : Category.ob A} (f : A [ abstractState x , z ]) → Match x f

    -- Truncate each answer separately. This loses the choice of
    -- match even when the proof was constructed in Agda.
    Simulation : Type ℓ
    Simulation = (x : B.ob) {z : Category.ob A} (f : A [ abstractState x , z ]) → ∥ Match x f ∥₁

    -- A strategy entails the existence of a match at every turn.
    splitSimulation→simulation : SplitSimulation → Simulation
    -- Forget each chosen reply separately.
    splitSimulation→simulation match x f = PT.∣ match x f ∣₁

    -- The two projections of every bridge run have the same visible effect.
    PreservesEffects : Type ℓ
    PreservesEffects = ∀ {x y} (g : B [ x , y ]) →
      abstractEffect (abstractTransition g) ≡ concreteEffect (concreteTransition g)

    -- A realization is a valid reply whenever both legs agree on effects.
    forgetBridge : PreservesEffects → ∀ x {z} (f : A [ abstractState x , z ]) →
      Realization I (anyTransition C) x f → Match x f
    -- Keep the concrete projection and the final state pairing.
    -- Use same to justify the effect of the projected run.
    forgetBridge same x f (y , g , _ , p , q) =
      y , p , concreteTransition g , sym (λ i → abstractEffect (q i)) ∙ same g

    -- Exact realization supplies a strategy when the legs agree on effects.
    exact→splitSimulation : PreservesEffects →
      StrongRealizabilityForAllTransitions I → SplitSimulation
    -- Realize f and forget the bridge run as above.
    exact→splitSimulation same run x f = forgetBridge same x f (run x f tt*)

    -- To go back, it suffices to record every matching pair. We do
    -- not require a unique record or that the two translations undo
    -- each other's choices.
    splitSimulation→exact :
      (∀ x y (f : A [ abstractState x , abstractState y ])
        (g : C [ concreteState x , concreteState y ]) →
        abstractEffect f ≡ concreteEffect g →
        Σ[ h ∈ B [ x , y ] ] (abstractTransition h ≡ f) × (concreteTransition h ≡ g)) →
      SplitSimulation → StrongRealizabilityForAllTransitions I
    -- Align the requested endpoint with the one returned by match.
    -- Then recordPair supplies the missing bridge run.
    splitSimulation→exact recordPair match x f _ with match x f
    ... | y , p , g , e = subst (λ z → (h : A [ abstractState x , z ]) →
      abstractEffect h ≡ concreteEffect g → Realization I (anyTransition C) x h)
      p (λ h eq → let k , a , _ = recordPair x y h g eq in y , k , tt* , refl , a) f e

module _ {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
         {E : Type ℓ} (a : Effect A E) (c : Effect C E) where
  -- Backward simulation requires a representative at every concrete
  -- state reachable from a represented one. For a straight implementation
  -- these are safe points. For an arbitrary bridge this says nothing
  -- about which representatives permit observation or realization.
  --
  -- Halfway through a transfer the abstract state before the transfer
  -- may still serve. From that same pairing we must be able to match
  -- every possible concrete continuation. We cannot wait to see how
  -- the transfer ends before choosing which state to relate it to.
  backward→represented : Simulation (converseSpan I) c a →
    (x : Bridge.B.ob I) {z : Category.ob C} →
    C [ Bridge.concreteState I x , z ] → ∥ Bridge.Observations I z ∥₁
  -- Keep the endpoint of the match under the same truncation.
  backward→represented match x f = PT.map (λ { (y , p , _) → y , p }) (match x f)

  -- A common mistake is to assume a related pair must be a crossing
  -- point. Simulation lets us ask for another match there. Whether we
  -- can interrupt or resume the concrete computation there is a separate question.
  -- In Examples.Observability.MissingLift.Alternating the whole bridge is a
  -- bisimulation. Neither O nor R alone supports simulation, although
  -- both skew roundtrips work and O and R are disjoint.
  Bisimulation : Type ℓ
  Bisimulation = Simulation I a c × Simulation (converseSpan I) c a

-- In withSlack a related pair remembers the advance p we have
-- already made. To answer f, we need work g from where p left us
-- and an allowed advance q after f, with p ⋆ g ≡ f ⋆ q.
-- If advances on either end are silent we can report exactly the
-- effect of f. Merely calling the advances silent supplies no such
-- square. See delayedCannotSimulate in Examples.BranchChoice.
module _ {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
         (S : Test A) {E : Type ℓ} (a : Effect A E) (c : Effect C E) where
  private module A = Category A

  -- After an advance, we can still match each request if the two runs
  -- can meet within budget and slack is invisible on either side.
  simulateAfterSlack : {Q K : Test A} →
    (∀ {x y z} (p : A [ x , y ]) (g : A [ y , z ]) → S p → a (p A.⋆ g) ≡ a g) →
    (∀ {x y z} (f : A [ x , y ]) (q : A [ y , z ]) → S q → a (f A.⋆ q) ≡ a f) →
    PreservesEffects I a c → ComposableTests {C = A} Q K S →
    HasResiduals I S Q → Realizability I K → SplitSimulation (withSlack I S) a c
  -- Use residuals to realize the request exactly in the enlarged
  -- bridge. It remains to compare the effects around its square.
  simulateAfterSlack {Q} {K} before after same join residual run =
    exact→splitSimulation (withSlack I S) a c (λ {x} {y} → silent {x} {y})
      (realizeAfterSlack I S {Q} {K} join residual run)
    where
    -- Adding slack to the bridge preserves agreement on effects.
    silent : PreservesEffects (withSlack I S) a c
    -- Remove q after the request and p before the original bridge run.
    silent {(((_ , x) , p) , sp)} {(((_ , y) , q) , sq)} ((f , u) , square) =
      sym (after f q sq) ∙ sym (cong (λ h → a h) square) ∙
      before p (Bridge.abstractTransition I {x} {y} u) sp ∙ same u

  -- An arbitrary label on a run may depend on how the run starts
  -- or ends. When effects combine under sequencing, it suffices
  -- to show once that allowed slack contributes the empty effect.
  simulateAfterSilentSlack : {Q K : Test A} →
    (_⊕_ : E → E → E) (empty : E) →
    (∀ e → empty ⊕ e ≡ e) → (∀ e → e ⊕ empty ≡ e) →
    (∀ {x y z} (f : A [ x , y ]) (g : A [ y , z ]) →
      a (f A.⋆ g) ≡ (a f ⊕ a g)) →
    (∀ {x y} (p : A [ x , y ]) → S p → a p ≡ empty) →
    PreservesEffects I a c → ComposableTests {C = A} Q K S →
    HasResiduals I S Q → Realizability I K → SplitSimulation (withSlack I S) a c
  -- Expand the composite effect. The left and right unit laws
  -- remove a silent prefix and a silent suffix respectively.
  simulateAfterSilentSlack {Q} {K} _⊕_ empty left right combine silent =
    simulateAfterSlack {Q} {K}
      (λ p g sp → combine p g ∙ cong (_⊕ a g) (silent p sp) ∙ left _)
      (λ f q sq → combine f q ∙ cong (a f ⊕_) (silent q sq) ∙ right _)
