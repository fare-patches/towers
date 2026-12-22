{-
  When we ask a compiled function to stop, the machine may reach
  a bytecode boundary halfway through a source operation. The upper
  layer can ask for a few more bytecode steps to finish that operation.
  Can the lower layer execute exactly those steps?

  Simple span composition requires both layers to agree on the middle
  state. Observability alone can fail to compose (Counterexamples.MissingLift).
  In observableCompose, strong realizability below lets the machine
  execute the requested steps. Its budget must cover both the initial
  stop and the extra work. In Skew.Composition, the observation point
  itself can record the extra steps while the machine stays put.

  In weaklyRealizableCompose, the lower layer may run past the point
  requested by the upper one. Observe the extra work above, then
  realize the resulting recovery steps exactly below.
-}
module Towers.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (compPathP-diagonal)
open import Cubical.Data.Sigma
open import Cubical.Categories.Span.Bicategory using (Spans)
open import Cubical.WildCat.Bicategory.Decorated using (Decoration)
open import Cubical.Data.Unit using (tt*)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Realizability
open import Towers.Return
open import Towers.Observability

open Category
open Functor

module _ {ℓ} {A M C : Computation {ℓ}}
    (U : Implementation A M) (L : Implementation M C) where
  private module VU = Implementation U
  private module VL = Implementation L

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

module _ {ℓ} where
  -- Only the two suffixes contribute to the cost after interruption.
  module _ {A M C : Computation {ℓ}} (U : Implementation A M)
    (L : Implementation M C) (cost : ∀ {x y} → C [ x , y ] → ℕ) where
    private
      budget = within {C = C} cost

    boundedObservableCompose :
      (subadditive : ∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
        cost (s ⋆⟨ C ⟩ t) ≤ cost s + cost t) →
      (isSimpleM : Test M) (r l : ℕ) →
      Observability U isSimpleM →
      Observability L (budget r) →
      StrongRealizability L isSimpleM (budget l) →
      Observability (U I⋆ L) (budget (r + l))
    boundedObservableCompose subadditive isSimpleM r l =
      observableCompose U L {isSimpleM} {isSimpleM}
        {budget r} {budget l} {budget (r + l)} (λ _ p → p)
        (withinCompose {C = C} cost subadditive r l)

module _ {ℓ} where
  open SimpleComputation

  ObservabilityAndStrongRealizability : (A C : SimpleComputation {ℓ}) →
    Implementation (base A) (base C) → Type ℓ
  ObservabilityAndStrongRealizability A C I =
    Observability I (simple C) × StrongRealizability I (simple A) (simple C)

  observableAndStronglyRealizableDecoration :
    Decoration (Spans ℓ ℓ) base ObservabilityAndStrongRealizability
  observableAndStronglyRealizableDecoration .Decoration.id₁ᴰ A =
    returnableId (base A) (simple A) (idSimple A) ,
    stronglyRealizableId (base A) (simple A)

  -- Strong realizability below lifts the simple suffix requested by the upper
  -- layer. Closure lets us append that lift to the lower recovery.
  observableAndStronglyRealizableDecoration .Decoration.comp₁ᴰ A M C {U} {L}
    (ou , cu) (ol , cl) =
    observableCompose U L {simple M} {simple M}
      {simple C} {simple C} {simple C} (λ _ s → s) (composeSimple C) ou ol cl ,
    stronglyRealizableCompose U L {simple A} {simple M} {simple M}
      {simple C} (λ _ s → s) cu cl

  -- Weak realizability alone need not compose. The other two
  -- properties supply the recovery and exact lift at each layer.
  observableAndStronglyRealizableWithPrefixes :
    Decoration (Spans ℓ ℓ) base
      (λ A C I → ObservabilityAndStrongRealizability A C I × WeakRealizability I)
  observableAndStronglyRealizableWithPrefixes .Decoration.id₁ᴰ A =
    observableAndStronglyRealizableDecoration .Decoration.id₁ᴰ A ,
    weaklyRealizableId (base A)
  observableAndStronglyRealizableWithPrefixes .Decoration.comp₁ᴰ A M C {U} {L}
    (upper , pu) (lowerLaws , pl) =
    observableAndStronglyRealizableDecoration .Decoration.comp₁ᴰ A M C {U} {L}
      upper lowerLaws ,
    weaklyRealizableCompose U L {simple M} {simple M} {simple C}
      (λ _ s → s) (upper .fst) (lowerLaws .snd) pu pl
