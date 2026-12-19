{-
  Match independently chosen safe points by forward middle transitions.
  Observation goes up, realization goes down. The lower execution receives
  the upper execution with both middle transitions attached.
-}
module Towers.Skew.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Liveness.Staggered using (staggered)
open import Towers.Skew.Base
open import Towers.Skew.Execution

open SkewImplementation
open RequestExecution

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  private
    module M = Category M
    module OU = View (observe U)
    module RL = View (realize L)
    module OL = View (observe L)

  composeSkew : SkewImplementation A C
  composeSkew .realize = staggered (realize U) (realize L)
  composeSkew .observe = staggered (observe L) (observe U)

  module _ (E : RequestExecution U) (D : RequestExecution L) where
    executionCompose : RequestExecution composeSkew
    executionCompose .run ((v , o) , s) ((r , w) , t) h =
      D .run v w ((s M.⋆ E .run o r h) M.⋆ t)
    executionCompose .before {((v , o) , s)} {((v' , o') , s')}
      ((g , f) , square) ((r , w) , t) h =
      let k = E .run o' r h
          u = Functor.F-hom OU.φ f
          p = OL.effect g
      in cong (D .run v w) (
           cong (λ z → (s M.⋆ z) M.⋆ t) (E .before f r h) ∙
           cong (M._⋆ t) (sym (M.⋆Assoc s u k) ∙
             cong (M._⋆ k) square ∙ M.⋆Assoc p s' k) ∙
           M.⋆Assoc p (s' M.⋆ k) t) ∙
         D .before g w ((s' M.⋆ k) M.⋆ t)
    executionCompose .after ((v , o) , s) {((r , w) , t)} {((r' , w') , t')}
      ((f , g) , square) h =
      let k = E .run o r h
          u = View.effect (realize U) f
          p = Functor.F-hom RL.φ g
      in cong (D .run v w') (
           cong (λ z → (s M.⋆ z) M.⋆ t') (E .after o f h) ∙
           cong (M._⋆ t') (sym (M.⋆Assoc s k u)) ∙
           M.⋆Assoc (s M.⋆ k) u t' ∙
           cong ((s M.⋆ k) M.⋆_) (sym square) ∙
           sym (M.⋆Assoc (s M.⋆ k) t p)) ∙
         D .after v g ((s M.⋆ k) M.⋆ t)
