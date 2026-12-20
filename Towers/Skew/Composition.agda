{-
  Match independently chosen safe points by forward middle transitions.
  Observation goes up, realization goes down. The lower layer realizes
  the transition supplied by the upper layer with a lag at each end.
-}
module Towers.Skew.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Comma using (commaCompose)
open import Towers.Skew.Base
open import Towers.Skew.Excursion

open SkewImplementation
open ExcursionThroughAbstract

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  private
    module M = Category M
    module OU = View (observe U)
    module RL = View (realize L)
    module OL = View (observe L)

  composeSkew : SkewImplementation A C
  composeSkew .realize = commaCompose (realize U) (realize L)
  composeSkew .observe = commaCompose (observe L) (observe U)

  module _ (E : ExcursionThroughAbstract U) (D : ExcursionThroughAbstract L) where
    realizationCompose : ExcursionThroughAbstract composeSkew
    realizationCompose .realizeTransition ((v , o) , s) ((r , w) , t) h =
      D .realizeTransition v w ((s M.⋆ E .realizeTransition o r h) M.⋆ t)
    realizationCompose .before {((v , o) , s)} {((v' , o') , s')}
      ((g , f) , square) ((r , w) , t) h =
      let k = E .realizeTransition o' r h
          u = Functor.F-hom OU.φ f
          p = OL.effect g
      in cong (D .realizeTransition v w) (
           cong (λ z → (s M.⋆ z) M.⋆ t) (E .before f r h) ∙
           cong (M._⋆ t) (sym (M.⋆Assoc s u k) ∙
             cong (M._⋆ k) square ∙ M.⋆Assoc p s' k) ∙
           M.⋆Assoc p (s' M.⋆ k) t) ∙
         D .before g w ((s' M.⋆ k) M.⋆ t)
    realizationCompose .after ((v , o) , s) {((r , w) , t)} {((r' , w') , t')}
      ((f , g) , square) h =
      let k = E .realizeTransition o r h
          u = View.effect (realize U) f
          p = Functor.F-hom RL.φ g
      in cong (D .realizeTransition v w') (
           cong (λ z → (s M.⋆ z) M.⋆ t') (E .after o f h) ∙
           cong (M._⋆ t') (sym (M.⋆Assoc s k u)) ∙
           M.⋆Assoc (s M.⋆ k) u t' ∙
           cong ((s M.⋆ k) M.⋆_) (sym square) ∙
           sym (M.⋆Assoc (s M.⋆ k) t p)) ∙
         D .after v g ((s M.⋆ k) M.⋆ t)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  -- Observe below first. The realization lag precedes the reported
  -- middle effect and the observation lag follows it.
  module _ (hi : ExcursionThroughConcrete U) (lo : ExcursionThroughConcrete L) where
    private both = realizationCompose (reverseSkew L) (reverseSkew U) lo hi

    observationCompose : ExcursionThroughConcrete (composeSkew U L)
    observationCompose .realizeTransition = both .realizeTransition
    observationCompose .before = both .before
    observationCompose .after = both .after
