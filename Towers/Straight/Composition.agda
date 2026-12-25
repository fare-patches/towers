{-
  All six variants of Interpretability compose. Each interpretation
  of a machine run in the lower layer gives a run of the intermediate
  computation between the very endpoints the upper layer needs
  to interpret it.

  Neither Observability nor WeakRealizability composes in general.
  The difficulty is synchronization. Both layers must agree on
  the states and transitions of the intermediate computation.

  For Observability, the upper layer may need a few more steps
  of the intermediate computation to finish observing.
  StrongRealizability of the lower layer lets us execute exactly
  those steps. The composite budget must cover both stages of
  stopping. See Examples.Observability.MissingLift.

  For WeakRealizability, the lower layer may advance the intermediate
  computation beyond the requested state. We additionally require
  Observability of the upper layer to account for the overshoot,
  and again use StrongRealizability of the lower layer to finish
  observing. See Examples.Realizability.Overshoot.

  In both cases the lower layer must accept every extra transition
  of the intermediate computation that the upper layer allows
  itself when observing. Towers.Skew.Composition avoids this
  requirement by recording the extra work in the composite
  crossing point.
-}
module Towers.Straight.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (compPathP-diagonal)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.PathPullback
  using (module PathPullback)
open import Cubical.Categories.Span.Bicategory using (Spans)
open import Cubical.WildCat.Bicategory.Decorated using (Decoration)
open import Cubical.Functions.Embedding using (isEmbedding-∘)
open import Cubical.Modalities.Family using (propTruncFamily; identityFamily)
import Cubical.Categories.Span.Relation as R
open import Towers.Straight.Interpretability
open import Towers.Straight.Base
open import Towers.Test
open import Towers.Straight.Realizability
open import Towers.Straight.Return using (extendAlong)
open import Towers.Straight.Observability

module _ {ℓ} where
  private variable
    A M C : Computation {ℓ}

  -- Every concrete run between the supplied endpoints has a lift
  -- through both layers, even when neither layer chooses a lift.
  weakInterpretabilityCompose : (U : StraightImplementation A M) (L : StraightImplementation M C) →
    WeakInterpretability U → WeakInterpretability L → WeakInterpretability (U I⋆ L)
  -- Apply the span composition law with propositional truncation.
  weakInterpretabilityCompose = R.TotalityLaws.locallyRightTotalCompose propTruncFamily

  -- The composite gives one abstract meaning to the concrete run.
  interpretabilityCompose : (U : StraightImplementation A M) (L : StraightImplementation M C) →
    Interpretability U → Interpretability L → Interpretability (U I⋆ L)
  -- Lower agreement fixes the intermediate run. Upper agreement
  -- then fixes its abstract image.
  interpretabilityCompose U L (u , a) (l , b) =
    weakInterpretabilityCompose U L u l , R.locallyLeftUniqueCompose U L a b

  -- The composite supplies a transcript through both layers.
  splitWeakInterpretabilityCompose : (U : StraightImplementation A M) (L : StraightImplementation M C) →
    SplitWeakInterpretability U → SplitWeakInterpretability L →
    SplitWeakInterpretability (U I⋆ L)
  -- Lift below, then lift the intermediate transition above.
  splitWeakInterpretabilityCompose = R.TotalityLaws.locallyRightTotalCompose identityFamily

  -- We can inspect the composite transcript and rely on its abstract
  -- meaning even if other transcripts exist.
  splitInterpretabilityCompose : (U : StraightImplementation A M) (L : StraightImplementation M C) →
    SplitInterpretability U → SplitInterpretability L → SplitInterpretability (U I⋆ L)
  -- Combine the two choices and compose the agreement proofs separately.
  splitInterpretabilityCompose U L (u , a) (l , b) =
    splitWeakInterpretabilityCompose U L u l , R.locallyLeftUniqueCompose U L a b

  -- With the composite endpoints fixed, the whole transcript is unique.
  faithfulInterpretabilityCompose : (U : StraightImplementation A M) (L : StraightImplementation M C) →
    FaithfulInterpretability U → FaithfulInterpretability L → FaithfulInterpretability (U I⋆ L)
  -- Full faithfulness of the concrete legs is preserved by span composition.
  faithfulInterpretabilityCompose = R.fullyFaithfulRightCompose

  -- A concrete run between safe points determines both composite
  -- endpoints as well as the transcript.
  strongInterpretabilityCompose : (U : StraightImplementation A M) (L : StraightImplementation M C) →
    StrongInterpretability U → StrongInterpretability L →
    StrongInterpretability (U I⋆ L)
  -- The projection to the lower bridge is an embedding because
  -- the upper concrete leg embeds states. Compose the two embeddings.
  strongInterpretabilityCompose U L hi lo =
    isEmbedding-∘ (lo .fst) (P.embedding₂ (hi .fst)) ,
    R.fullyFaithfulRightCompose U L (hi .snd) (lo .snd)
    where module P = PathPullback (Bridge.concreteLeg U) (Bridge.abstractLeg L)

module _ {ℓ} where
  -- Interpretable spans contain the identities and are closed under
  -- stacking. Decoration packages those laws for the bicategory of spans.
  interpretabilityDecoration : Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → Interpretability)
  -- Supply the identity and composition proofs for the ordinary grade.
  interpretabilityDecoration .Decoration.id₁ᴰ A = interpretabilityId {A = A}
  interpretabilityDecoration .Decoration.comp₁ᴰ _ _ _ {U} {L} = interpretabilityCompose U L

open Category
open Functor

module _ {ℓ} {A M C : Computation {ℓ}}
    (U : StraightImplementation A M) (L : StraightImplementation M C) where
  private module VU = StraightImplementation U
  private module VL = StraightImplementation L

  -- Both layers can finish observing together if the lower layer can
  -- implement the upper continuation exactly and the concrete budget
  -- covers both stages. See Examples.Observability.MissingLift.compositeFails.
  observabilityCompose :
    {isSimpleMU isSimpleML : Test M} →
    {lowerSuffix liftedSuffix compositeSuffix : Test C} →
    MiddleCompatible {M = M} isSimpleMU isSimpleML →
    ComposableTests {C = C} lowerSuffix liftedSuffix compositeSuffix →
    Observability U isSimpleMU → Observability L lowerSuffix →
    StrongRealizability L isSimpleML liftedSuffix →
    Observability (U I⋆ L) compositeSuffix
  -- Observe f below, using concrete slack s. Observe the resulting
  -- intermediate run above, then realize its slack t below as k.
  observabilityCompose {isSimpleMU} compat combine hi lo lifting ((x , y) , p) f
    with lo y f
  ... | z , g , s , ss , e with extendAlong U {isSimpleMU} hi x p
    (VL.abstractTransition {y} {z} g)
  ... | u , h , t , qt , a with lifting z t (compat t qt)
  ... | v , k , sk , q , b =
    ((u , v) , sym q) , ((h , g ⋆⟨ VL.B ⟩ k) , match) ,
    (s ⋆⟨ C ⟩ VL.concreteTransition k) , combine s _ ss sk ,
    (VL.concreteLeg .F-seq g k ∙ cong (λ r → r ⋆⟨ C ⟩ VL.concreteTransition k) e ∙
     C .⋆Assoc f s (VL.concreteTransition k))
    where
    -- The upper run h accounts for both lower runs g and k together.
    match : PathP (λ i → M [ p i , q (~ i) ]) (VU.concreteTransition h)
      (VL.abstractTransition {y} {v} (g ⋆⟨ VL.B ⟩ k))
    match = compPathP-diagonal (λ i j → M [ p i , q (~ j) ]) a
      ((λ i → VL.abstractTransition {y} {z} g ⋆⟨ M ⟩ b (~ i)) ▷
        sym (VL.abstractLeg .F-seq {y} {z} {v} g k))

  -- Weak realizations compose if we can observe the intermediate
  -- overshoot above and realize the observation slack exactly below.
  -- See Examples.Realizability.Overshoot.compositeFails.
  weakRealizabilityCompose :
    {isSimpleMU isSimpleML : Test M} {isSimpleC : Test C} →
    MiddleCompatible {M = M} isSimpleMU isSimpleML →
    Observability U isSimpleMU → StrongRealizability L isSimpleML isSimpleC →
    WeakRealizability U → WeakRealizability L → WeakRealizability (U I⋆ L)
  -- The lower layer overshoots m by d. Observe d from the upper
  -- endpoint, then realize just the simple recovery suffix s exactly.
  weakRealizabilityCompose compat observe liftSuffix hi lo ((x , y) , p) h
    with hi x h
  ... | u , f , k , _ , upper
    with lo y (subst (λ a → M [ a , VU.concreteState u ]) p (VU.concreteTransition f))
  ... | v , g , d , _ , overshoot with observe u d
  ... | w , r , s , simple , recovery with liftSuffix v s (compat s simple)
  ... | t , l , _ , q , suffix =
    ((w , t) , sym q) , ((f VU.B.⋆ r , g VL.B.⋆ l) , match) ,
    (k ⋆⟨ A ⟩ VU.abstractTransition r) , tt* ,
    (VU.abstractLeg .F-seq f r ∙ cong (λ a → a ⋆⟨ A ⟩ VU.abstractTransition r) upper ∙
     A .⋆Assoc h k (VU.abstractTransition r))
    where
    -- Move the initial request m across the equality of starting states p.
    m = VU.concreteTransition f
    move = subst-filler (λ a → M [ a , VU.concreteState u ]) p m

    -- Both layers now account for the intermediate run (m ⋆ d) ⋆ s.
    match : PathP (λ i → M [ p i , q (~ i) ])
      (VU.concreteTransition (f VU.B.⋆ r)) (VL.abstractTransition (g VL.B.⋆ l))
    match =
      (VU.concreteLeg .F-seq f r ∙ cong (λ a → m ⋆⟨ M ⟩ a) recovery ∙
       sym (M .⋆Assoc m d s))
      ◁ (λ i → (move i ⋆⟨ M ⟩ d) ⋆⟨ M ⟩ suffix (~ i)) ▷
      (cong (λ a → a ⋆⟨ M ⟩ VL.abstractTransition l) (sym overshoot) ∙
       sym (VL.abstractLeg .F-seq g l))
