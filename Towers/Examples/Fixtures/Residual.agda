{-
  Reaching a safe point for one request may already have done
  part of the next. What work remains? A residual tells us how
  to continue from the current state and account for the request
  made from the earlier state, up to an allowed overshoot.

  Suppose the next request is to send ten bytes. If the first
  three have already gone out, send the remaining seven. If all
  ten have gone out, do nothing. If they went to the wrong client,
  there may be no residual.

  The two ways forward must give the same transition, including
  observable side effects. This is a commuting square. Given such
  a square, continueAfterSlack uses Returnability to reach a return
  safe point and translate the work done since the previous advance.
  Returnability alone cannot supply the square. See Examples.Residual
  and Examples.BranchChoice.
-}
module Towers.Examples.Fixtures.Residual where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Bridge
open import Towers.Test
open import Towers.Experiments.Independent.Pair
open import Towers.Experiments.Independent.Trips

open JourneyPair

open import Towers.Appendix.SlackSpan public using (Residual; residualId)

-- The square lives entirely in Away. Exchange the spans to use
-- the same argument for an abstract request instead of a concrete one.
module _ {ℓ} {Home Away : Computation {ℓ}} (I : JourneyPair Home Away) where
  private
    open SkewView I
    module Away = Category Away

  -- The previous advance p left us at the Away state of x.
  -- The residual gives p ⋆ g ≡ f ⋆ q. The trip appends k to reach y.
  -- We bring home an answer for g ⋆ k, since p was already done.
  -- Relative to the request f, the extra work is q ⋆ k. The proof
  -- join combines the overshoot budget Q and recovery budget S into T.
  continueAfterSlack : {rel : TransitionCorrespondence I} {Q S T : Test Away} →
    ComposableTests {C = Away} Q S T → Returnability I rel S →
    (x : Going.ob) {a b : Away.ob} (p : Away [ a , Going.awayState x ]) (f : Away [ a , b ]) →
    Residual Away Q p f →
    Σ[ y ∈ Coming.ob ] Σ[ work ∈ Away [ Going.awayState x , Coming.awayState y ] ]
    Σ[ extra ∈ Away [ b , Coming.awayState y ] ] T extra ×
      (p Away.⋆ work ≡ f Away.⋆ extra) × Answer I rel x y work
  -- Continue with g from the actual endpoint of p. The residual equation
  -- accounts for the original request, and join combines the two suffixes.
  continueAfterSlack join travel x p f (_ , g , q , sq , e) with travel x g
  ... | y , k , sk , answer =
    y , g Away.⋆ k , q Away.⋆ k , join q k sq sk ,
    (sym (Away.⋆Assoc p g k) ∙ cong (Away._⋆ k) e ∙ Away.⋆Assoc f q k) , answer
