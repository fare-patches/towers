{-
  A sound implementation presents its observable states as a full
  subcategory of the concrete system. Between fixed endpoints
  each concrete transition has a unique lift. Each concrete state
  has at most one observation witness.
-}
module Towers.Soundness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Functions.Embedding
  using (isEmbedding; isEmbedding→Inj; isEmbedding-∘; isEmbedding→hasPropFibers)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.PathPullback
  using (module PathPullback)
open import Towers.Implementation
open import Towers.Structural using
  (IsFullyFaithful; fully-faithful-id; fully-faithful-compose; IsInjective)

module _ {ℓ} where
 private variable
  A M C : System {ℓ}

 IsSound : Implementation A C → Type ℓ
 IsSound I = isEmbedding (View.concrete I) × IsFullyFaithful I

 sound-id : IsSound (IdImpl A)
 sound-id .fst x y = idEquiv _ .snd
 sound-id {A = A} .snd = fully-faithful-id {A = A}

 sound-compose : (U : Implementation A M) (L : Implementation M C) →
   IsSound U → IsSound L → IsSound (U I⋆ L)
 sound-compose U L hi lo =
   isEmbedding-∘ (lo .fst) (P.embedding₂ (hi .fst)) ,
   fully-faithful-compose U L (hi .snd) (lo .snd)
   where module P = PathPullback (View.j U) (View.Φ L)

 observationUnique : (I : Implementation A C) → IsSound I →
   (c : Category.ob C) → isProp (View.ObservationWitness I c)
 observationUnique I h = isEmbedding→hasPropFibers (h .fst)

 sound→injective : (I : Implementation A C) → IsSound I → IsInjective I
 sound→injective I h x y e = cong (Functor.F-ob (View.Φ I))
   (isEmbedding→Inj (h .fst) x y e)
