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

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  private
    module M = Category M
    module OU = View (observe U)
    module RL = View (realize L)
    module OL = View (observe L)

  -- U implements A in M and L implements M in C. We realize from
  -- A through M to C and observe from C through M to A.
  composeSkew : SkewImplementation A C
  composeSkew .realize = commaCompose (realize U) (realize L)
  composeSkew .observe = commaCompose (observe L) (observe U)

  module _ (E : ExcursionThroughAbstract U) (D : ExcursionThroughAbstract L) where
    -- Starting from C, v observes a state of M. The lag s takes us
    -- to the state where o observes the start of h in A. At the end
    -- of h, r gives a state of M. The lag t takes us to the state
    -- that w realizes in C. E accounts for h in M, then D accounts
    -- for the composite transition in C. Read ⋆ from left to right.
    realizationCompose : ExcursionThroughAbstract composeSkew
    realizationCompose .takeHome ((v , o) , s) ((r , w) , t) h =
      D .takeHome v w ((s M.⋆ E .takeHome o r h) M.⋆ t)

    -- Move the going. The upper observation changes by f, the lower
    -- by g. In M, we can follow s by the upper change u, or the lower
    -- change p by the new lag s'. Either way we can continue with k,
    -- the transition E supplies from the new observation.
    realizationCompose .before {((v , o) , s)} {((v' , o') , s')}
      ((g , f) , square) ((r , w) , t) h =
      let k = E .takeHome o' r h
          u = Functor.F-hom OU.φ f
          p = OL.effect g
      in cong (D .takeHome v w) (
           cong (λ z → (s M.⋆ z) M.⋆ t) (E .before f r h) ∙
           cong (M._⋆ t) (sym (M.⋆Assoc s u k) ∙
             cong (M._⋆ k) square ∙ M.⋆Assoc p s' k) ∙
           M.⋆Assoc p (s' M.⋆ k) t) ∙
         D .before g w ((s' M.⋆ k) M.⋆ t)

    -- Move the coming. After the middle transition k, we can follow the
    -- upper change u (from f) by the new lag t', or the old lag t
    -- by the lower change p (from g). The square equates these transitions.
    realizationCompose .after ((v , o) , s) {((r , w) , t)} {((r' , w') , t')}
      ((f , g) , square) h =
      let k = E .takeHome o r h
          u = View.effect (realize U) f
          p = Functor.F-hom RL.φ g
      in cong (D .takeHome v w') (
           cong (λ z → (s M.⋆ z) M.⋆ t') (E .after o f h) ∙
           cong (M._⋆ t') (sym (M.⋆Assoc s k u)) ∙
           M.⋆Assoc (s M.⋆ k) u t' ∙
           cong ((s M.⋆ k) M.⋆_) (sym square) ∙
           sym (M.⋆Assoc (s M.⋆ k) t p)) ∙
         D .after v g ((s M.⋆ k) M.⋆ t)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  -- For a transition in C, lo reports a transition in M. Now the realization
  -- lag comes first and the observation lag comes last. We use hi to
  -- report the whole transition in A, reusing the proof with layers reversed.
  module _ (hi : ExcursionThroughConcrete U) (lo : ExcursionThroughConcrete L) where
    private both = realizationCompose (reverseSkew L) (reverseSkew U) lo hi

    observationCompose : ExcursionThroughConcrete (composeSkew U L)
    observationCompose .takeHome = both .takeHome
    observationCompose .before = both .before
    observationCompose .after = both .after
