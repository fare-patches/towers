{-
  When we stack two layers, how much work may the middle computation
  do between their safe points? We can set separate limits for
  observation and realization.

  For example, allow two bytecode instructions to finish a statement
  before reporting the source state, and three to reach a safe point
  where the machine can resume. Skew.BoundedExcursions shows how
  both allowances enter the cost of translating a transition.

  Two observations and the transition between them (the slack)
  form an object of the comma category. Testing the slack tells us
  which objects to keep. We keep all morphisms between those
  objects, so we get a full subcategory. Likewise for realizations.

  We compose the commuting squares, not their slack. Each square
  describes how both observations advance from one pair of safe
  points to the next. When we compose two squares, the shared slack
  becomes an internal edge. The initial and final slack transitions still meet
  their budgets, even though two instructions followed by two more
  could exceed a budget of two.
-}
module Towers.Skew.Budget where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test
open import Towers.Comma using (restrictedCommaCompose)
open import Towers.Skew.Base
open import Towers.Skew.Excursion
open import Towers.Skew.Composition

open SkewImplementation
open Excursion

-- N is the near layer, F the far one. At the interface we test
-- the slack on the way out and the slack on the way home separately.
module WithSlack {ℓ} {Home M Away : Computation {ℓ}}
                (N : SkewImplementation Home M) (F : SkewImplementation M Away)
                (out back : Test M) where
  composite : SkewImplementation Home Away
  composite .going = restrictedCommaCompose (going N) (going F) out
  composite .coming = restrictedCommaCompose (coming F) (coming N) back

  -- Each crossing pairs the original witness with evidence for its
  -- slack. Forget that evidence to reuse the unrestricted excursion.
  module _ (near : Excursion N) (far : Excursion F) where
    private both = excursionCompose N F near far

    excursion : Excursion composite
    excursion .takeHome x y = both .takeHome (x .fst) (y .fst)
    excursion .before {x} {x′} g y =
      both .before {x .fst} {x′ .fst} g (y .fst)
    excursion .after x {y} {y′} g =
      both .after (x .fst) {y .fst} {y′ .fst} g

-- At home in A we leave by realization. At home in C we leave
-- by observation. Keep the public budgets in observation, realization order.
module Budgeted {ℓ} {A M C : Computation {ℓ}}
                (U : SkewImplementation A M) (L : SkewImplementation M C)
                (observationSlack realizationSlack : Test M) where
  private
    module FromA = WithSlack U L realizationSlack observationSlack
    module FromC = WithSlack (reverseSkew L) (reverseSkew U) observationSlack realizationSlack

  open FromA public using (composite)

  observation : ExcursionThroughConcrete U → ExcursionThroughConcrete L →
    ExcursionThroughConcrete composite
  observation = FromA.excursion

  realization : ExcursionThroughAbstract U → ExcursionThroughAbstract L →
    ExcursionThroughAbstract composite
  realization hi lo = FromC.excursion lo hi
