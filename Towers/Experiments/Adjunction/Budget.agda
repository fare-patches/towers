-- The adjunction experiments supply an independent translation in
-- each layer. Compose their realizations including both slack transitions.
module Towers.Experiments.Adjunction.Budget where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test
open import Towers.Experiments.Independent.Pair
open import Towers.Experiments.Adjunction.Excursion

open Excursion

module Budgeted {ℓ} {A M C : Computation {ℓ}}
                (U : JourneyPair A M) (L : JourneyPair M C)
                (up down : Test M) where
  open BudgetedPair U L up down public
  private
    module M = Category M
    module Near = SkewView (reverseSkew L)
    module Far = SkewView (reverseSkew U)

  module _ (E : ExcursionThroughAbstract U) (D : ExcursionThroughAbstract L) where
    -- Cross the near layer at v. The slack s in M takes us to o,
    -- where we cross the far layer. E translates h back to M,
    -- ending at r. The slack t takes us to w for the last crossing.
    -- D translates all three parts together. Read ⋆ left to right.
    realization : ExcursionThroughAbstract composite
    realization .takeHome (((v , o) , s) , _) (((r , w) , t) , _) h =
      D .takeHome v w ((s M.⋆ E .takeHome o r h) M.⋆ t)

    -- Move the going. The far departure changes by f, the near
    -- by g. In M, we can follow s by the far change u, or the near
    -- change p by the new slack s'. Either way we can continue with k,
    -- the transition E supplies from the new departure.
    realization .before {(((v , o) , s) , _)} {(((v' , o') , s') , _)}
      ((g , f) , square) (((r , w) , t) , _) h =
      let k = E .takeHome o' r h
          u = Far.Going.homeTransition f
          p = Near.Going.awayTransition g
      in cong (D .takeHome v w) (
           cong (λ z → (s M.⋆ z) M.⋆ t) (E .before f r h) ∙
           cong (M._⋆ t) (sym (M.⋆Assoc s u k) ∙
             cong (M._⋆ k) square ∙ M.⋆Assoc p s' k) ∙
           M.⋆Assoc p (s' M.⋆ k) t) ∙
         D .before g w ((s' M.⋆ k) M.⋆ t)

    -- Move the coming. After the middle transition k, we can follow the
    -- far change u (from f) by the new slack t', or the old slack t
    -- by the near change p (from g). The square equates these transitions.
    realization .after (((v , o) , s) , _) {(((r , w) , t) , _)} {(((r' , w') , t') , _)}
      ((f , g) , square) h =
      let k = E .takeHome o r h
          u = Far.Coming.homeTransition f
          p = Near.Coming.awayTransition g
      in cong (D .takeHome v w') (
           cong (λ z → (s M.⋆ z) M.⋆ t') (E .after o f h) ∙
           cong (M._⋆ t') (sym (M.⋆Assoc s k u)) ∙
           M.⋆Assoc (s M.⋆ k) u t' ∙
           cong ((s M.⋆ k) M.⋆_) (sym square) ∙
           sym (M.⋆Assoc (s M.⋆ k) t p)) ∙
         D .after v g ((s M.⋆ k) M.⋆ t)
