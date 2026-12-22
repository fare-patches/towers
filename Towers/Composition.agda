{-
  To stack two implementations, match their states and transitions
  in the middle computation. That is the whole definition of _I⋆_
  in Towers.Implementation.

  Why might two observable layers fail to give an observable stack?
  Suppose machine code stops at a bytecode boundary halfway through
  a source operation. The upper layer needs a few more bytecode steps
  to report a source state. The lower layer may have no way to execute
  exactly those steps. See Counterexamples.MissingLift.

  A skew stack can record those steps in its observation point while
  the machine stays put. A regular stack must make the two layers
  agree before returning. We prove both composition laws below by
  using the skew stack and then closing the gap.

  Exact.fullyFaithful explains why this works. Between two states
  where the layers agree, the regular and skew bridges account for
  exactly the same runs. They may disagree along the way.
-}
module Towers.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Isomorphism using (pathToIso-Comm)
open import Cubical.Categories.Span.Cospan using (module PullbackToCospan)
open import Towers.Skew.Base using (fromSimple; SkewImplementation)
open import Towers.Skew.Composition using (module Stack)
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

open Category hiding (_⋆_)
open Functor

module _ {ℓ} {A M C : Computation {ℓ}}
    (U : Implementation A M) (L : Implementation M C) where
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

  -- The lower layer overshoots by d. Observe d from the upper
  -- endpoint, then lift just the simple recovery suffix s exactly.
  -- Both layers now agree on the middle transition m ⋆ d ⋆ s.
  weaklyRealizableCompose :
    {isSimpleMU isSimpleML : Test M} {isSimpleC : Test C} →
    MiddleCompatible {M = M} isSimpleMU isSimpleML →
    Observability U isSimpleMU → StrongRealizability L isSimpleML isSimpleC →
    WeakRealizability U → WeakRealizability L → WeakRealizability (U I⋆ L)

  -- Proofs. Use unrestricted intermediate points in the bridge.
  -- The particular observation and realization procedures below
  -- supply the evidence that each required budget is respected.

  -- Each regular state supplies a realization point of the skew stack.
  -- Its middle advance is the identity transported along the given
  -- equality of states. Keep that equality even when it is not unique.
  module Exact where
    private
      module U = Implementation U
      module L = Implementation L
      module D = Implementation (U I⋆ L)
      module K = Stack (fromSimple U) (fromSimple L) (anyTransition M) (anyTransition M)
      module S = SkewImplementation K.stack
      open Category M using (_⋆_)
      at : ∀ {a b} → a ≡ b → M [ a , b ]
      at = pathToMorphism {C = M}

    start : D.B.ob → S.RealizationPoint
    start ((x , y) , p) = y , x , at p , tt*

    -- Cubical identifies runs between exact endpoints with runs
    -- in the pullback. Both outside projections agree by definition.
    open PullbackToCospan U L public
      using (point; inclusion; fullyFaithful; includeSpan; pointEmbedding)
      renaming (restrictHom to restrictRun)

    -- The same equality lets us start a realization from an observation
    -- point. Changing which layer supplies the common future is idle
    -- on both outside computations.
    readPoint : D.B.ob → S.ObservationPoint
    readPoint ((x , y) , p) = y , x , isIso.inv (pathToIso {C = M} p .snd) , tt*

    switch : (x : D.B.ob) → S.B [ point x , S.observeAt (readPoint x) ]
    switch ((x , y) , p) = K.buildAbstractRoundtripViaConcrete (at p) u U.B.id L.B.id
      (U.concreteLeg .F-id ∙ sym (cong (_⋆ u) (cong (at p ⋆_) (L.abstractLeg .F-id) ∙
        M .⋆IdR _) ∙ isIso.ret (pathToIso {C = M} p .snd)))
      where u = isIso.inv (pathToIso {C = M} p .snd)

    -- Eliminate observation slack t by running it on the lower layer.
    -- This reaches an exact state with the upper state unchanged. The
    -- concrete work passes Q and the abstract effect is the identity.
    finish : {P : Test M} {Q : Test C} → StrongRealizability L P Q →
      (x : U.B.ob) (y : L.B.ob) (t : M [ L.abstractState y , U.concreteState x ]) → P t →
      Σ[ v ∈ L.B.ob ] Σ[ p ∈ U.concreteState x ≡ L.abstractState v ]
      Σ[ k ∈ S.B [ S.observeAt (y , x , t , tt*) , point ((x , v) , p) ] ]
      Q (S.concreteTransition k) × (S.abstractTransition k ≡ A .id)
    finish lifting x y t ok with lifting y t ok
    ... | v , k , sk , q , e =
      v , sym q , K.buildConcreteRoundtripViaAbstract t (at (sym q)) U.B.id k proof , sk , U.abstractLeg .F-id
      where
      proof : L.abstractTransition k ≡ (t ⋆ U.concreteTransition U.B.id) ⋆ at (sym q)
      proof = sym
        (cong (_⋆ at (sym q)) (cong (t ⋆_) (U.concreteLeg .F-id) ∙ M .⋆IdR t)
         ∙ pathToIso-Comm {C = M} refl (sym q) t (L.abstractTransition k) (λ i → e (~ i))
         ∙ cong (_⋆ L.abstractTransition k) (cong fst (pathToIso-refl {C = M}))
         ∙ M .⋆IdL _)

    -- After realization the lower layer may have run ahead by d.
    -- Observe just d above, leaving the lower state alone. This turns
    -- arbitrary realization slack into observation slack we can finish.
    catchUp : {P : Test M} → Observability U P →
      (r : S.RealizationPoint) →
      Σ[ x ∈ U.B.ob ] Σ[ t ∈ M [ L.abstractState (r .fst) , U.concreteState x ] ]
      P t × S.B [ S.realizeAt r , S.observeAt (r .fst , x , t , tt*) ]
    catchUp observe (y , a , d , _) with observe a d
    ... | x , h , t , ok , e = x , t , ok , K.buildAbstractRoundtripViaConcrete d t h L.B.id
      (e ∙ cong (_⋆ t) (sym (cong (d ⋆_) (L.abstractLeg .F-id) ∙ M .⋆IdR d)))

  private
    open Exact
    module K = Stack (fromSimple U) (fromSimple L) (anyTransition M) (anyTransition M)
    module S = SkewImplementation K.stack
    module VU = Implementation U

  -- The skew observation ends at (z , u , t). Run t below and
  -- restrict the resulting run to the two exact endpoints.
  observableCompose {isSimpleMU} {isSimpleML} {lowerSuffix} {liftedSuffix}
      compat combine hi lo lifting x f
    with Stack.observabilityCompose (fromSimple U) (fromSimple L) isSimpleMU (anyTransition M)
           {lowerSuffix} hi lo (start x) f
  ... | (z , u , t , qt) , g , s , ss , e
    with finish {isSimpleML} {liftedSuffix} lifting u z t (compat t qt)
  ... | v , p , k , sk , _ =
    ((u , v) , p) , restrictRun {x} {((u , v) , p)} (g S.B.⋆ k) ,
    (s ⋆⟨ C ⟩ S.concreteTransition k) , combine s _ ss sk ,
    (S.concreteLeg .F-seq g k ∙ cong (λ r → r ⋆⟨ C ⟩ S.concreteTransition k) e ∙
     C .⋆Assoc f s (S.concreteTransition k))

  -- Switching the starting point from R to O is idle. The upper
  -- recovery j can extend the abstract run, but finishing below
  -- adds no further abstract work.
  weaklyRealizableCompose {isSimpleMU} {isSimpleML} {isSimpleC}
      compat observe liftSuffix hi lo x h
    with K.realizabilityCompose {anyTransition A} hi lo (readPoint x) h
  ... | r , g , s , _ , e with catchUp {isSimpleMU} observe r
  ... | u , t , qt , j
    with finish {isSimpleML} {isSimpleC} liftSuffix u (r .fst) t (compat t qt)
  ... | v , p , k , _ , idle =
    let prefix = switch x S.B.⋆ g
        run = prefix S.B.⋆ j
    in ((u , v) , p) , restrictRun {x} {((u , v) , p)} (run S.B.⋆ k) ,
    (s ⋆⟨ A ⟩ S.abstractTransition j) , tt* ,
    (S.abstractLeg .F-seq run k ∙ cong (λ f → S.abstractTransition run ⋆⟨ A ⟩ f) idle ∙
     A .⋆IdR (S.abstractTransition run) ∙
     S.abstractLeg .F-seq prefix j ∙
     cong (λ f → f ⋆⟨ A ⟩ S.abstractTransition j)
       (cong VU.abstractTransition (VU.B.⋆IdL (g .fst .fst .fst)) ∙ e) ∙
     A .⋆Assoc h s (S.abstractTransition j))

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
