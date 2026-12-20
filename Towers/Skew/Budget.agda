{-
  When we stack two layers, how much work may the middle computation
  do between their safe points? We can set separate limits for
  observation and realization.

  For example, allow two bytecode instructions to finish a statement
  before reporting the source state, and three to reach a safe point
  where the machine can resume. Skew.BoundedExcursions shows how
  both allowances enter the cost of translating a transition.

  Two observations and the transition between them (the lag)
  form an object of the comma category. Testing the lag tells us
  which objects to keep. We keep all morphisms between those
  objects, so we get a full subcategory. Likewise for realizations.

  We compose the commuting squares, not their lags. Each square
  describes how both observations advance from one pair of safe
  points to the next. When we compose two squares, the shared lag
  becomes an internal edge. The initial and final lags still meet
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

module Budgeted {ℓ} {A M C : Computation {ℓ}}
                (U : SkewImplementation A M) (L : SkewImplementation M C)
                (observationLag realizationLag : Test M) where

  -- U implements A in M and L implements M in C. Test the lag in M
  -- separately on the way up (observation) and down (realization).
  composite : SkewImplementation A C
  composite .observe =
    restrictedCommaCompose (observe L) (observe U) observationLag
  composite .realize =
    restrictedCommaCompose (realize U) (realize L) realizationLag

  -- Each endpoint pairs the old witness (.fst) with evidence that
  -- its lag passed the test (.snd). Forgetting the evidence lets us
  -- reuse both excursions and their laws from Skew.Composition.
  module _ (hi : ExcursionThroughConcrete U) (lo : ExcursionThroughConcrete L) where
    private both = observationCompose U L hi lo

    observation : ExcursionThroughConcrete composite
    observation .takeHome r o =
      both .takeHome (r .fst) (o .fst)
    observation .before {r} {r'} g o =
      both .before {r .fst} {r' .fst} g (o .fst)
    observation .after r {o} {o'} g =
      both .after (r .fst) {o .fst} {o' .fst} g

  module _ (E : ExcursionThroughAbstract U) (D : ExcursionThroughAbstract L) where
    private ED = realizationCompose U L E D

    realization : ExcursionThroughAbstract composite
    realization .takeHome o r = ED .takeHome (o .fst) (r .fst)
    realization .before {o} {o'} f r =
      ED .before {o .fst} {o' .fst} f (r .fst)
    realization .after o {r} {r'} g =
      ED .after (o .fst) {r .fst} {r' .fst} g
