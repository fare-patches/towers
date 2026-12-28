{-
  An emulator can run a program correctly and still hide a race.
  Suppose two threads each print one letter. The machine can print
  AB or BA. An emulator that always runs the first thread first
  prints AB. Every run it produces is legal. If the bug only shows
  up on BA, I'd like the emulator to reproduce that run too!

  Fix the public starts and finishes and what we observe of a run.
  Two computations are behaviorally equivalent if, between each
  such pair of endpoints, each admits all and only the observable
  behaviors of the other. Counting letters would miss the difference
  above. Keeping the order in which they appear exposes it.

  One bridge can prove both inclusions. WeakInterpretability in
  one direction accounts for every emulator run on the machine.
  In the other it accounts for every machine run on the emulator.
  In both cases the two projections of each bridge run between
  the given endpoints must have the same observable effect.
  On the bridge of all pairs of runs with equal finite traces,
  equality of the possible traces also suffices for both lifts.

  With ordinary Interpretability in both directions, translating
  a run across and back recovers the very run we started with,
  even if several bridge runs explain it.

  In Examples.Endpoints, two steps implement three and vice versa
  when we count completed operations. The bisimulation game of
  Appendix.Simulation still rejects them at the first internal
  step, which no user can see. Whether a run ever finishes is a
  separate question.
-}
module Towers.Appendix.MutualImplementation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
import Cubical.HITs.PropositionalTruncation as PT
open import Towers.Straight.Base
open import Towers.Straight.AsSkew using (fromStraight)
open import Towers.Skew.Base using (SkewImplementation)
open import Towers.Skew.Interpretability using (WeakInterpretability; Interpretability; interpret)
open import Towers.Appendix.Simulation using (Effect)

-- Which effects can a run from x to y produce? Different runs
-- producing the same effect count as one possibility.
Behaviors : ∀ {ℓ} (X : Computation {ℓ}) {E : Type ℓ} →
  Effect X E → Category.ob X → Category.ob X → E → Type ℓ
Behaviors X effect x y e = PT.∥ Σ[ f ∈ X [ x , y ] ] effect f ≡ e ∥₁

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I

  -- Exchange the machines while asking about the very same runs.
  -- Exchanging the marks too would compare O → R instead of R → O.
  exchange : SkewImplementation C A
  exchange .SkewImplementation.bridge = converseSpan bridge
  exchange .SkewImplementation.RealizationPoint = RealizationPoint
  exchange .SkewImplementation.ObservationPoint = ObservationPoint
  exchange .SkewImplementation.realizeAt = realizeAt
  exchange .SkewImplementation.observeAt = observeAt

  -- Each machine can account for every public run of the other.
  MutualImplementation : Type ℓ
  MutualImplementation = WeakInterpretability I × WeakInterpretability exchange

  module _ {E : Type ℓ} (a : Effect A E) (c : Effect C E) where
    -- Fix the correspondence of endpoints before comparing behaviors.
    -- Include every public start and finish of interest. An empty
    -- interface would make this condition vacuous.
    SameBehaviors : Type (ℓ-suc ℓ)
    SameBehaviors = (r : R.ob) (o : O.ob) →
      Behaviors A a (R.abstractState r) (O.abstractState o) ≡
      Behaviors C c (R.concreteState r) (O.concreteState o)

    -- Only the effects of complete roundtrips need agree.
    SameEffects : Type ℓ
    SameEffects = (r : R.ob) (o : O.ob) (h : B [ realizeAt r , observeAt o ]) →
      a (abstractTransition h) ≡ c (concreteTransition h)

    -- Lift the given run and project the lift to the other machine.
    -- Both answers are mere possibilities, so neither lift needs a strategy.
    mutual→sameBehaviors : SameEffects → MutualImplementation → SameBehaviors
    mutual→sameBehaviors agree (up , down) r o = funExt λ e →
      hPropExt PT.squash₁ PT.squash₁
        (PT.rec PT.squash₁ λ { (f , p) → PT.map
          (λ { (h , q) → concreteTransition h , sym (agree r o h) ∙ cong a q ∙ p })
          (down r o f) })
        (PT.rec PT.squash₁ λ { (g , p) → PT.map
          (λ { (h , q) → abstractTransition h , agree r o h ∙ cong c q ∙ p })
          (up r o g) })

-- For finite event traces we already have a bridge that records all
-- matching pairs. An arbitrary bridge might omit one of the runs,
-- as in Examples.Interpretability.Omission.
open import Towers.Appendix.CompCert using (Semantics; module Diagram)

module Traces {Event : Type₀} (events : isSet Event) (A C : Semantics Event)
              (Match : Semantics.State A → Semantics.State C → Type₀) where
  private
    module A = Semantics A
    module C = Semantics C
    module D = Diagram events A C Match
    paired = fromStraight D.bridge

  -- The trace equation is part of every bridge transition.
  mutual→sameTraces : MutualImplementation paired → SameBehaviors paired A.trace C.trace
  mutual→sameTraces = mutual→sameBehaviors paired A.trace C.trace (λ _ _ → snd)

  -- Ask for the trace of the given run, then pair it with a run
  -- producing that trace on the other side. Keep both endpoints fixed.
  sameTraces→mutual : SameBehaviors paired A.trace C.trace → MutualImplementation paired
  sameTraces→mutual same .fst x y g =
    PT.map (λ { (f , p) → ((f , g) , p) , refl })
      (transport (λ i → same x y (~ i) (C.trace g)) PT.∣ g , refl ∣₁)
  sameTraces→mutual same .snd x y f =
    PT.map (λ { (g , p) → ((f , g) , sym p) , refl })
      (transport (λ i → same x y i (A.trace f)) PT.∣ f , refl ∣₁)

-- With ordinary interpretability all lifts agree on the other run.
-- Applying the two interpretations in succession recovers the very
-- run we started with, even if the bridge recorded it several ways.
open import Cubical.Foundations.Isomorphism using (Iso; iso)

private
  module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
    open SkewImplementation I

    -- Any particular lift computes the agreed interpretation.
    computes : (up : Interpretability I) (r : R.ob) (o : O.ob)
      (h : B [ realizeAt r , observeAt o ]) →
      interpret I up r o (concreteTransition h) ≡ abstractTransition h
    computes (exists , agree) r o h =
      cong (PT.rec→Set (Category.isSetHom A) (λ w → abstractTransition (w .fst))
        (λ p q → agree {r} {o} (p .fst) (q .fst) (p .snd ∙ sym (q .snd))))
        (PT.squash₁ (exists r o (concreteTransition h)) PT.∣ h , refl ∣₁)

  module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
    open SkewImplementation I

    -- Use the same bridge run to compute in both directions.
    recover : (up : Interpretability I) (down : Interpretability (exchange I))
      (r : R.ob) (o : O.ob) (g : C [ R.concreteState r , O.concreteState o ]) →
      interpret (exchange I) down r o (interpret I up r o g) ≡ g
    recover up down r o g = PT.rec (Category.isSetHom C _ _)
      (λ { (h , p) → cong (interpret (exchange I) down r o)
        (cong (interpret I up r o) (sym p) ∙ computes I up r o h)
        ∙ computes (exchange I) down r o h ∙ p })
      (up .fst r o g)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I

  -- At each pair of public endpoints the translations are inverse.
  runIso : Interpretability I → Interpretability (exchange I) →
    (r : R.ob) (o : O.ob) →
    Iso (C [ R.concreteState r , O.concreteState o ])
        (A [ R.abstractState r , O.abstractState o ])
  runIso up down r o = iso (interpret I up r o) (interpret (exchange I) down r o)
    (recover (exchange I) down up r o) (recover I up down r o)

-- For straight layers, both legs of the composite are full at
-- every pair of shared safe points. There may be no such points.
open import Cubical.Modalities.Family using (propTruncFamily)
open import Cubical.Categories.Span.Relation using (module TotalityLaws)

mutualCompose : ∀ {ℓ} {A M C : Computation {ℓ}}
  (U : StraightImplementation A M) (L : StraightImplementation M C) →
  MutualImplementation (fromStraight U) → MutualImplementation (fromStraight L) →
  MutualImplementation (fromStraight (U I⋆ L))
mutualCompose U L (u , u′) (l , l′) =
  TotalityLaws.locallyRightTotalCompose propTruncFamily U L u l ,
  TotalityLaws.locallyLeftTotalCompose propTruncFamily U L u′ l′

-- If both layers use the same observations of M, the path identifying
-- their intermediate runs also identifies the effects of those runs.
sameEffectsCompose : ∀ {ℓ} {A M C : Computation {ℓ}} {E : Type ℓ}
  (U : StraightImplementation A M) (L : StraightImplementation M C)
  (a : Effect A E) (m : Effect M E) (c : Effect C E) →
  SameEffects (fromStraight U) a m → SameEffects (fromStraight L) m c →
  SameEffects (fromStraight (U I⋆ L)) a c
sameEffectsCompose U L a m c hi lo ((x , u) , p) ((y , v) , q) ((f , g) , path) =
  hi x y f ∙ (λ i → m {p i} {q i} (path i)) ∙ lo u v g
