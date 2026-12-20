{-
  Stacking sound implementations preserves soundness. To interpret a
  machine transition, lift it first to bytecode and then to source.
  Each lift is unique once we fix the witnesses at both ends.

  If each layer also determines its witnesses from concrete states,
  so does the stack. Only this extra condition is needed for
  observationUnique and for agreement on the abstract state.
-}
module Towers.Soundness.Properties where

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
  (isFullyFaithful; fullyFaithfulId; fullyFaithfulCompose; Injectivity)

open import Towers.Soundness.Base

module _ {ℓ} where
  private variable
    A M C : Computation {ℓ}

  soundId : isSound (idImpl A)
  soundId {A = A} = fullyFaithfulId {A = A}

  soundCompose : (U : Implementation A M) (L : Implementation M C) →
    isSound U → isSound L → isSound (U I⋆ L)
  soundCompose = fullyFaithfulCompose

  fullEmbeddingId : isFullEmbedding (idImpl A)
  fullEmbeddingId .fst x y = idEquiv _ .snd
  fullEmbeddingId {A = A} .snd = soundId {A = A}

  fullEmbeddingCompose : (U : Implementation A M) (L : Implementation M C) →
    isFullEmbedding U → isFullEmbedding L → isFullEmbedding (U I⋆ L)
  fullEmbeddingCompose U L hi lo =
    isEmbedding-∘ (lo .fst) (P.embedding₂ (hi .fst)) ,
    soundCompose U L (hi .snd) (lo .snd)
    where module P = PathPullback (DirectionalView.concreteLeg U) (DirectionalView.abstractLeg L)

  observationUnique : (I : Implementation A C) → isEmbedding (DirectionalView.concreteState I) →
    (c : Category.ob C) → isProp (DirectionalView.ConcreteWitness I c)
  observationUnique I h = isEmbedding→hasPropFibers h

  embedding→injective : (I : Implementation A C) → isEmbedding (DirectionalView.concreteState I) → Injectivity I
  embedding→injective I h x y e = cong (Functor.F-ob (DirectionalView.abstractLeg I))
    (isEmbedding→Inj h x y e)

module _ {ℓ} where
  soundDecoration : Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → isSound)
  soundDecoration .Decoration.id₁ᴰ A = soundId {A = A}
  soundDecoration .Decoration.comp₁ᴰ _ _ _ {U} {L} = soundCompose U L
