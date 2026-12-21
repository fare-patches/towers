{-
  Excursions compose even when adjacent layers have different
  safe points. We include the work needed to reach the next safe
  point on the way out and again on the way home. We prove that
  if each layer lets us move either switch without changing the
  resulting transition, so does the composite.

  Suppose we implement a source language in bytecode and bytecode
  on a machine. We pause the machine halfway through a source
  statement, at a bytecode boundary. In the bytecode interpreter
  we finish the statement. We then use the source interpreter to
  execute a loop. Back in bytecode, we advance to a point where the
  machine can resume. To account for the whole pause, we must
  include both stretches of bytecode as well as the loop.

  We compose the spans by comma composition (Baumann2025, §4.2).
  The two stretches are the middle arrows of the observation and
  realization comma categories. Their commuting squares let us
  carry the before and after laws through the composition.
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
open Excursion

module _ {ℓ} {Home M Away : Computation {ℓ}}
         (U : SkewImplementation Home M) (L : SkewImplementation M Away) where
  private
    module M = Category M
    module Near = SkewView U
    module Far = SkewView L

  -- Leave through U then L. Return through L then U.
  composeSkew : SkewImplementation Home Away
  composeSkew .going = commaCompose (going U) (going L)
  composeSkew .coming = commaCompose (coming L) (coming U)

  module _ (D : Excursion U) (E : Excursion L) where
    -- Cross the near layer at v. The slack s in M takes us to o,
    -- where we cross the far layer. E translates h back to M,
    -- ending at r. The slack t takes us to w for the last crossing.
    -- D translates all three parts together. Read ⋆ left to right.
    excursionCompose : Excursion composeSkew
    excursionCompose .takeHome ((v , o) , s) ((r , w) , t) h =
      D .takeHome v w ((s M.⋆ E .takeHome o r h) M.⋆ t)

    -- Move the going. The far departure changes by f, the near
    -- by g. In M, we can follow s by the far change u, or the near
    -- change p by the new slack s'. Either way we can continue with k,
    -- the transition E supplies from the new departure.
    excursionCompose .before {((v , o) , s)} {((v' , o') , s')}
      ((g , f) , square) ((r , w) , t) h =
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
    excursionCompose .after ((v , o) , s) {((r , w) , t)} {((r' , w') , t')}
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

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  -- Observing takes us home to A. Realizing takes us home to C.
  observationCompose : ExcursionThroughConcrete U → ExcursionThroughConcrete L →
    ExcursionThroughConcrete (composeSkew U L)
  observationCompose = excursionCompose U L

  realizationCompose : ExcursionThroughAbstract U → ExcursionThroughAbstract L →
    ExcursionThroughAbstract (composeSkew U L)
  realizationCompose hi lo = excursionCompose (reverseSkew L) (reverseSkew U) lo hi
