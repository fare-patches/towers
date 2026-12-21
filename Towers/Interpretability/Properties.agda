{-
  Interpret a machine transition as bytecode, then as source.
  Each layer may have several lifts. Agreement below fixes the
  bytecode transition, so agreement above fixes the source transition.

  Canonical interpretability also composes. A concrete safe point
  determines the lower witness, hence the middle state. That state
  in turn determines the upper witness.
-}
module Towers.Interpretability.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Functions.Embedding
  using (isEmbedding; isEmbedding→Inj; isEmbedding-∘; isEmbedding→hasPropFibers)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.PathPullback
  using (module PathPullback)
open import Cubical.Categories.Span.Bicategory using (Spans)
open import Cubical.WildCat.Bicategory.Decorated using (Decoration)
open import Towers.Implementation
open import Towers.Structural using
  (Injectivity; fullId; fullCompose; locallyInjectiveId; locallyInjectiveCompose
  ; forgetChoice; fullyFaithful→splitFull; fullyFaithful→faithful)
open import Towers.Structural public using (fullyFaithfulId; fullyFaithfulCompose)
open import Towers.Interpretation using (module Meaning)

open import Towers.Interpretability.Base

module _ {ℓ} where
  private variable
    A M C : Computation {ℓ}

  weakInterpretabilityId : WeakInterpretability (idImpl A)
  weakInterpretabilityId {A = A} = fullId {A = A}

  weakInterpretabilityCompose : (U : Implementation A M) (L : Implementation M C) →
    WeakInterpretability U → WeakInterpretability L → WeakInterpretability (U I⋆ L)
  weakInterpretabilityCompose = fullCompose

  interpretabilityId : Interpretability (idImpl A)
  interpretabilityId {A = A} = fullId {A = A} , locallyInjectiveId {A = A}

  interpretabilityCompose : (U : Implementation A M) (L : Implementation M C) →
    Interpretability U → Interpretability L → Interpretability (U I⋆ L)
  interpretabilityCompose U L (u , a) (l , b) =
    fullCompose U L u l , locallyInjectiveCompose U L a b

  strong→ordinary : (I : Implementation A C) →
    StrongInterpretability I → Interpretability I
  strong→ordinary I ff =
    forgetChoice I (fullyFaithful→splitFull I ff) ,
    Meaning.faithful→locallyInjective I (fullyFaithful→faithful I ff)

  fullEmbeddingId : isFullEmbedding (idImpl A)
  fullEmbeddingId .fst x y = idEquiv _ .snd
  fullEmbeddingId {A = A} .snd = fullyFaithfulId {A = A}

  fullEmbeddingCompose : (U : Implementation A M) (L : Implementation M C) →
    isFullEmbedding U → isFullEmbedding L → isFullEmbedding (U I⋆ L)
  fullEmbeddingCompose U L hi lo =
    isEmbedding-∘ (lo .fst) (P.embedding₂ (hi .fst)) ,
    fullyFaithfulCompose U L (hi .snd) (lo .snd)
    where module P = PathPullback (DirectionalView.concreteLeg U) (DirectionalView.abstractLeg L)

  canonical→strong : (I : Implementation A C) →
    CanonicalInterpretability I → StrongInterpretability I
  canonical→strong I = snd

  canonicalInterpretabilityId : CanonicalInterpretability (idImpl A)
  canonicalInterpretabilityId {A = A} = fullEmbeddingId {A = A}

  canonicalInterpretabilityCompose : (U : Implementation A M) (L : Implementation M C) →
    CanonicalInterpretability U → CanonicalInterpretability L →
    CanonicalInterpretability (U I⋆ L)
  canonicalInterpretabilityCompose = fullEmbeddingCompose

  strongInterpretabilityId : StrongInterpretability (idImpl A)
  strongInterpretabilityId {A = A} = fullyFaithfulId {A = A}

  strongInterpretabilityCompose : (U : Implementation A M) (L : Implementation M C) →
    StrongInterpretability U → StrongInterpretability L → StrongInterpretability (U I⋆ L)
  strongInterpretabilityCompose = fullyFaithfulCompose

  observationUnique : (I : Implementation A C) → isEmbedding (DirectionalView.concreteState I) →
    (c : Category.ob C) → isProp (DirectionalView.ConcreteWitness I c)
  observationUnique I h = isEmbedding→hasPropFibers h

  embedding→injective : (I : Implementation A C) → isEmbedding (DirectionalView.concreteState I) → Injectivity I
  embedding→injective I h x y e = cong (Functor.F-ob (DirectionalView.abstractLeg I))
    (isEmbedding→Inj h x y e)

module _ {ℓ} where
  interpretabilityDecoration : Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → Interpretability)
  interpretabilityDecoration .Decoration.id₁ᴰ A = interpretabilityId {A = A}
  interpretabilityDecoration .Decoration.comp₁ᴰ _ _ _ {U} {L} = interpretabilityCompose U L
