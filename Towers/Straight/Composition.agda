{-
  All six variants of interpretability compose. Each interpretation
  of a machine run in the lower layer gives a middle run between
  the very endpoints the upper layer needs to interpret it.

  Two observable implementations can have an unobservable composite.
  Two weakly realizable implementations can likewise fail to realize
  a request together, even with unlimited overshoot.

  The difficulty is synchronization. When we stack two straight
  implementations, both layers must agree on the states and transitions
  of the middle computation. See _I⋆_ in Towers.Straight.Base.

  Observability and weak realizability make different demands on
  the upper and lower layers. In particular, the lower layer must be
  able to do extra work on behalf of the upper layer.

  For observableCompose, suppose both layers are observable.
  The machine may stop halfway through a source operation. To report
  a source state, the upper layer may need a few more bytecode steps.
  We ask the lower layer for StrongRealizability so the machine can
  execute exactly those steps. The composite budget must cover both
  stages of stopping. See Counterexamples.MissingLift.

  For weaklyRealizableCompose, suppose both layers are weakly realizable.
  The machine may run past the bytecode state the upper layer requested.
  We ask the upper layer for Observability to account for the overshoot,
  and the lower layer for StrongRealizability to execute exactly the
  extra steps needed to finish observing. See Counterexamples.Overshoot.

  In both proofs the lower layer must accept every extra bytecode
  transition the upper layer allows itself when observing.
  Towers.Skew.Composition shows how to avoid this requirement by
  recording the extra work in the composite crossing point.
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

  weakInterpretabilityCompose : (U : StraightImplementation A M) (L : StraightImplementation M C) →
    WeakInterpretability U → WeakInterpretability L → WeakInterpretability (U I⋆ L)
  weakInterpretabilityCompose = R.TotalityLaws.locallyRightTotalCompose propTruncFamily

  interpretabilityCompose : (U : StraightImplementation A M) (L : StraightImplementation M C) →
    Interpretability U → Interpretability L → Interpretability (U I⋆ L)
  interpretabilityCompose U L (u , a) (l , b) =
    weakInterpretabilityCompose U L u l , R.locallyLeftUniqueCompose U L a b

  -- For the split variants, composing the two choices supplies a lift
  -- through both layers. The same agreement proof works as above.
  splitWeakInterpretabilityCompose : (U : StraightImplementation A M) (L : StraightImplementation M C) →
    SplitWeakInterpretability U → SplitWeakInterpretability L →
    SplitWeakInterpretability (U I⋆ L)
  splitWeakInterpretabilityCompose = R.TotalityLaws.locallyRightTotalCompose identityFamily

  splitInterpretabilityCompose : (U : StraightImplementation A M) (L : StraightImplementation M C) →
    SplitInterpretability U → SplitInterpretability L → SplitInterpretability (U I⋆ L)
  splitInterpretabilityCompose U L (u , a) (l , b) =
    splitWeakInterpretabilityCompose U L u l , R.locallyLeftUniqueCompose U L a b

  faithfulInterpretabilityCompose : (U : StraightImplementation A M) (L : StraightImplementation M C) →
    FaithfulInterpretability U → FaithfulInterpretability L → FaithfulInterpretability (U I⋆ L)
  faithfulInterpretabilityCompose = R.fullyFaithfulRightCompose

  strongInterpretabilityCompose : (U : StraightImplementation A M) (L : StraightImplementation M C) →
    StrongInterpretability U → StrongInterpretability L →
    StrongInterpretability (U I⋆ L)
  strongInterpretabilityCompose U L hi lo =
    isEmbedding-∘ (lo .fst) (P.embedding₂ (hi .fst)) ,
    R.fullyFaithfulRightCompose U L (hi .snd) (lo .snd)
    where module P = PathPullback (Bridge.concreteLeg U) (Bridge.abstractLeg L)

module _ {ℓ} where
  interpretabilityDecoration : Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → Interpretability)
  interpretabilityDecoration .Decoration.id₁ᴰ A = interpretabilityId {A = A}
  interpretabilityDecoration .Decoration.comp₁ᴰ _ _ _ {U} {L} = interpretabilityCompose U L

open Category
open Functor

module _ {ℓ} {A M C : Computation {ℓ}}
    (U : StraightImplementation A M) (L : StraightImplementation M C) where
  private module VU = StraightImplementation U
  private module VL = StraightImplementation L

  -- The concrete suffix first restores lower observability, then
  -- realizes the middle suffix requested by the upper implementation.
  observableCompose :
    {isSimpleMU isSimpleML : Test M} →
    {lowerSuffix liftedSuffix compositeSuffix : Test C} →
    MiddleCompatible {M = M} isSimpleMU isSimpleML →
    ComposableTests {C = C} lowerSuffix liftedSuffix compositeSuffix →
    Observability U isSimpleMU → Observability L lowerSuffix →
    StrongRealizability L isSimpleML liftedSuffix →
    Observability (U I⋆ L) compositeSuffix
  observableCompose {isSimpleMU} compat combine hi lo lifting ((x , y) , p) f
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
    match : PathP (λ i → M [ p i , q (~ i) ]) (VU.concreteTransition h)
      (VL.abstractTransition {y} {v} (g ⋆⟨ VL.B ⟩ k))
    match = compPathP-diagonal (λ i j → M [ p i , q (~ j) ]) a
      ((λ i → VL.abstractTransition {y} {z} g ⋆⟨ M ⟩ b (~ i)) ▷
        sym (VL.abstractLeg .F-seq {y} {z} {v} g k))

  -- The lower layer overshoots by d. Observe d from the upper
  -- endpoint, then lift just the simple recovery suffix s exactly.
  -- Both layers now agree on the middle transition m ⋆ d ⋆ s.
  weaklyRealizableCompose :
    {isSimpleMU isSimpleML : Test M} {isSimpleC : Test C} →
    MiddleCompatible {M = M} isSimpleMU isSimpleML →
    Observability U isSimpleMU → StrongRealizability L isSimpleML isSimpleC →
    WeakRealizability U → WeakRealizability L → WeakRealizability (U I⋆ L)
  weaklyRealizableCompose compat observe liftSuffix hi lo ((x , y) , p) h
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
    m = VU.concreteTransition f
    move = subst-filler (λ a → M [ a , VU.concreteState u ]) p m

    match : PathP (λ i → M [ p i , q (~ i) ])
      (VU.concreteTransition (f VU.B.⋆ r)) (VL.abstractTransition (g VL.B.⋆ l))
    match =
      (VU.concreteLeg .F-seq f r ∙ cong (λ a → m ⋆⟨ M ⟩ a) recovery ∙
       sym (M .⋆Assoc m d s))
      ◁ (λ i → (move i ⋆⟨ M ⟩ d) ⋆⟨ M ⟩ suffix (~ i)) ▷
      (cong (λ a → a ⋆⟨ M ⟩ VL.abstractTransition l) (sym overshoot) ∙
       sym (VL.abstractLeg .F-seq g l))
