{-
  A sound implementation presents its observable states as a full
  subcategory of the concrete system. Between fixed endpoints
  each concrete transition has a unique lift. Each concrete state
  has at most one observation witness.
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
    A M C : System {ℓ}

  soundId : isSound (idImpl A)
  soundId .fst x y = idEquiv _ .snd
  soundId {A = A} .snd = fullyFaithfulId {A = A}

  soundCompose : (U : Implementation A M) (L : Implementation M C) →
    isSound U → isSound L → isSound (U I⋆ L)
  soundCompose U L hi lo =
    isEmbedding-∘ (lo .fst) (P.embedding₂ (hi .fst)) ,
    fullyFaithfulCompose U L (hi .snd) (lo .snd)
    where module P = PathPullback (View.j U) (View.Φ L)

  observationUnique : (I : Implementation A C) → isSound I →
    (c : Category.ob C) → isProp (View.ObservationWitness I c)
  observationUnique I h = isEmbedding→hasPropFibers (h .fst)

  sound→injective : (I : Implementation A C) → isSound I → Injectivity I
  sound→injective I h x y e = cong (Functor.F-ob (View.Φ I))
    (isEmbedding→Inj (h .fst) x y e)

module _ {ℓ} where
  -- Soundness is a proposition, so comparisons preserve no extra data.
  soundDecoration : Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → isSound)
  soundDecoration .Decoration.id₁ᴰ A = soundId {A = A}
  soundDecoration .Decoration.comp₁ᴰ _ _ _ {U} {L} = soundCompose U L
