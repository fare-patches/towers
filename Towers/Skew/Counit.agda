{-
  An observation, a realization and an abstract transition between
  their meanings form an object of the comma composite.
  Its outer legs give the concrete starting and finishing states.
  A natural transformation between them realizes each transition.

  In Baumann2025, §4.2, a lax map to the identity factors this
  transition through a chosen intermediate state. Here we use the
  starting state, so the first factor is the identity. This normalized
  counit needs neither a unit nor a choice of representatives.
-}
module Towers.Skew.Counit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Towers.Implementation
open import Towers.Comma
open import Towers.Skew.Base
open import Towers.Skew.Realization

open SkewImplementation
open TransitionRealization
open NatTrans

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module A = Category A
    module C = Category C
    module O = View (observe I)
    module R = View (realize I)
    module Q = View (commaCompose (observe I) (realize I))

  NormalizedCounit : Type ℓ
  NormalizedCounit = NatTrans Q.φ Q.j

  toCounit : TransitionRealization I → NormalizedCounit
  toCounit E .N-ob ((o , r) , h) = E .realizeTransition o r h
  toCounit E .N-hom {((o , r) , h)} {((o' , r') , k)} ((f , g) , square) =
    sym (E .before f r' k) ∙
    cong (E .realizeTransition o r') (sym square) ∙ E .after o g h

  fromCounit : NormalizedCounit → TransitionRealization I
  fromCounit ε .realizeTransition o r h = ε ⟦ (o , r) , h ⟧
  fromCounit ε .before {o} {o'} f r h =
    let k = O.effect f A.⋆ h
    in sym (C.⋆IdR _)
       ∙ cong (C._⋆_ (ε ⟦ (o , r) , k ⟧)) (sym (Functor.F-id R.j))
       ∙ sym (ε .N-hom {(o , r) , k} {(o' , r) , h}
         ((f , R.O.id) , cong (A._⋆_ k) (Functor.F-id R.φ) ∙ A.⋆IdR k))
  fromCounit ε .after o {r} {r'} g h =
    let k = h A.⋆ Functor.F-hom R.φ g
    in sym (C.⋆IdL _)
       ∙ cong (λ u → u C.⋆ ε ⟦ (o , r') , k ⟧) (sym (Functor.F-id O.φ))
       ∙ ε .N-hom {(o , r) , h} {(o , r') , k}
         ((O.O.id , g) , sym (cong (λ u → u A.⋆ k)
           (Functor.F-id O.j) ∙ A.⋆IdL k))

  realizationCounitEquiv : TransitionRealization I ≃ NormalizedCounit
  realizationCounitEquiv = isoToEquiv (iso toCounit fromCounit sec ret)
    where
    sec : ∀ ε → toCounit (fromCounit ε) ≡ ε
    sec ε i .N-ob = ε .N-ob
    sec ε i .N-hom f = C.isSetHom _ _
      (toCounit (fromCounit ε) .N-hom f) (ε .N-hom f) i

    ret : ∀ E → fromCounit (toCounit E) ≡ E
    ret E i .realizeTransition = E .realizeTransition
    ret E i .before f r h = C.isSetHom _ _
      (fromCounit (toCounit E) .before f r h) (E .before f r h) i
    ret E i .after o g h = C.isSetHom _ _
      (fromCounit (toCounit E) .after o g h) (E .after o g h) i
