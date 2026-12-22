{-
  Parallel composition uses pointwise transitions. Synchronizing a
  selected family of components leaves every other component idle.
-}
module Towers.Experiments.Parallel.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Towers.Implementation
open import Towers.Test

module _ {ℓ} where

  module Components {Index : Type ℓ} (A C : Index → Computation {ℓ})
    (I : (i : Index) → Implementation (A i) (C i)) where
    private module Part (i : Index) = Implementation (I i)

    product : (Index → Computation {ℓ}) → Computation {ℓ}
    product X .Category.ob = (i : Index) → Category.ob (X i)
    product X .Category.Hom[_,_] x y = (i : Index) → X i [ x i , y i ]
    product X .Category.id i = Category.id (X i)
    product X .Category._⋆_ f g i = f i ⋆⟨ X i ⟩ g i
    product X .Category.⋆IdL f = funExt λ i → Category.⋆IdL (X i) (f i)
    product X .Category.⋆IdR f = funExt λ i → Category.⋆IdR (X i) (f i)
    product X .Category.⋆Assoc f g h =
      funExt λ i → Category.⋆Assoc (X i) (f i) (g i) (h i)
    product X .Category.isSetHom = isSetΠ λ i → Category.isSetHom (X i)

    pointwise : (X : Index → Computation {ℓ}) →
      ((i : Index) → Test (X i)) → Test (product X)
    pointwise X P f = (i : Index) → P i (f i)

    productFunctor : (X Y : Index → Computation {ℓ}) →
      ((i : Index) → Functor (X i) (Y i)) → Functor (product X) (product Y)
    productFunctor X Y F .Functor.F-ob x i = F i ⟅ x i ⟆
    productFunctor X Y F .Functor.F-hom f i = Functor.F-hom (F i) (f i)
    productFunctor X Y F .Functor.F-id = funExt λ i → Functor.F-id (F i)
    productFunctor X Y F .Functor.F-seq f g =
      funExt λ i → Functor.F-seq (F i) (f i) (g i)

    independent : Implementation (product A) (product C)
    independent = S.span (product Part.B)
      (productFunctor Part.B A Part.abstractLeg) (productFunctor Part.B C Part.concreteLeg)

    Ready : (Index → Type ℓ) → Category.ob (product C) → Type ℓ
    Ready selected x = (i : Index) → selected i →
      Part.Interpretations i (x i)

    -- Compare the whole concrete transition along both observation paths.
    Observed : (i : Index) {x z : Category.ob (C i)} →
      Part.Interpretations i x → Part.Interpretations i z →
      C i [ x , z ] → Type ℓ
    Observed i (u , p) (v , q) f =
      Σ[ h ∈ Part.B i [ u , v ] ]
        PathP (λ t → C i [ p t , q t ]) (Part.concreteTransition i h) f
