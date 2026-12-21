{-
  A concrete transition can have several lifts. If every transition
  between witnessed states lifts and all its lifts agree on the
  abstract transition, we can interpret it without choosing a lift.
-}
module Towers.Interpretation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation as PT
  using (∣_∣₁; squash₁)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span.Relation as R
open import Towers.Implementation
open import Towers.Structural using (isLocallyInjective; isFull)

module _ {ℓ} {A C : Computation {ℓ}} where
  module Meaning (I : Implementation A C) where
    open DirectionalView I
    open Functor hiding (isFaithful; isFullyFaithful; isFull)

    faithful→locallyInjective : Functor.isFaithful concreteLeg → isLocallyInjective I
    faithful→locallyInjective = R.faithfulRight→locallyLeftUnique I

    -- Factor j through its full image. The first functor is the identity
    -- on objects and the second is fully faithful. Distinct witnesses
    -- over the same concrete state remain distinct.
    fullImage : Computation {ℓ}
    fullImage .Category.ob = Category.ob W
    fullImage .Category.Hom[_,_] x y = C [ concreteState x , concreteState y ]
    fullImage .Category.id = Category.id C
    fullImage .Category._⋆_ = Category._⋆_ C
    fullImage .Category.⋆IdL = Category.⋆IdL C
    fullImage .Category.⋆IdR = Category.⋆IdR C
    fullImage .Category.⋆Assoc = Category.⋆Assoc C
    fullImage .Category.isSetHom = Category.isSetHom C

    project : Functor W fullImage
    project .F-ob x = x
    project .F-hom = concreteTransition
    project .F-id = F-id concreteLeg
    project .F-seq = F-seq concreteLeg

    include : Functor fullImage C
    include .F-ob = F-ob concreteLeg
    include .F-hom f = f
    include .F-id = refl
    include .F-seq _ _ = refl

    factorization : include ∘F project ≡ concreteLeg
    factorization = Functor≡ (λ _ → refl) (λ _ → refl)

    includeFullyFaithful : Functor.isFullyFaithful include
    includeFullyFaithful _ _ = idEquiv _ .snd

    module Descent (full : isFull I) (agree : isLocallyInjective I) where
      module D = Category fullImage

      -- All lifts project to the same abstract transition. We can
      -- reconstruct that transition even after forgetting the lift.
      interpret : ∀ {x y} → D.Hom[ x , y ] → A [ abstractState x , abstractState y ]
      interpret {x} {y} f = PT.rec→Set (Category.isSetHom A)
        (λ w → abstractTransition (w .fst))
        (λ w v → agree (w .fst) (v .fst) (w .snd ∙ sym (v .snd))) (full x y f)

      computes : ∀ {x y} (u : W [ x , y ]) →
        interpret {x} {y} (concreteTransition u) ≡ abstractTransition u
      computes {x} {y} u = cong
        (PT.rec→Set (Category.isSetHom A) (λ w → abstractTransition (w .fst))
          (λ w v → agree (w .fst) (v .fst) (w .snd ∙ sym (v .snd))))
        (squash₁ (full x y (concreteTransition u)) ∣ u , refl ∣₁)

      -- Reconstructing the effect of a whole run agrees with composing
      -- the reconstructed effects of its parts. This law concerns the
      -- abstract transitions. It makes no choices of witness transitions.
      meaning : Functor fullImage A
      meaning .F-ob = F-ob abstractLeg
      meaning .F-hom {x} {y} = interpret {x} {y}
      meaning .F-id {x} = cong (interpret {x} {x}) (sym (F-id concreteLeg)) ∙
        computes (Category.id W) ∙ F-id abstractLeg
      meaning .F-seq {x} {y} {z} f g = PT.rec2 (Category.isSetHom A _ _)
        (λ { (u , p) (v , q) →
          cong (interpret {x} {z}) (sym (F-seq concreteLeg u v ∙
            cong₂ (Category._⋆_ C) p q)) ∙
          computes (u ⋆⟨ W ⟩ v) ∙ F-seq abstractLeg u v ∙
          cong₂ (Category._⋆_ A)
            (sym (computes u) ∙ cong (interpret {x} {y}) p)
            (sym (computes v) ∙ cong (interpret {y} {z}) q) })
        (full x y f) (full y z g)

      factor : meaning ∘F project ≡ abstractLeg
      factor = Functor≡ (λ _ → refl) computes

      unique : ∀ {x y} (k : D.Hom[ x , y ] → A [ abstractState x , abstractState y ]) →
        ((u : W [ x , y ]) → k (concreteTransition u) ≡ abstractTransition u) →
        k ≡ interpret {x} {y}
      unique {x} {y} k law = funExt λ f → PT.rec (Category.isSetHom A _ _)
        (λ { (u , p) → cong k (sym p) ∙ law u ∙ sym (computes u) ∙
           cong (interpret {x} {y}) p }) (full x y f)

    -- Agreement is also necessary for any such interpretation.
    necessary : (k : ∀ {x y} → fullImage [ x , y ] → A [ abstractState x , abstractState y ]) →
      (∀ {x y} (u : W [ x , y ]) → k {x} {y} (concreteTransition u) ≡ abstractTransition u) →
        isLocallyInjective I
    necessary k law {x} {y} u v p = sym (law u) ∙ cong (k {x} {y}) p ∙ law v
