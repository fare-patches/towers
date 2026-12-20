{-
  Observation and realization spend separate parts of the middle
  simplicity budget. The tests restrict objects of the two comma
  categories. A square between admitted objects needs no further
  evidence, so neither test has to be closed under composition.
-}
module Towers.Skew.Budget where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Comma using (commaComposeWithLag)
open import Towers.Skew.Base
open import Towers.Skew.Excursion
open import Towers.Skew.Composition

open SkewImplementation
open ExcursionThroughAbstract

module _ {ℓ} {A C : Computation {ℓ}} {I : SkewImplementation A C} where
  private
    module O = View (observe I)
    module R = View (realize I)

  SimpleRealization : ExcursionThroughAbstract I → Test A → Test C → Type ℓ
  SimpleRealization E abstractTest concreteTest =
    ∀ o r (h : A [ O.concrete o , R.φ ⟅ r ⟆ ]) →
      abstractTest h → concreteTest (E .realizeTransition o r h)

module _ {ℓ} (C : Computation {ℓ}) (S : Test C) where
  simpleRealizationId : SimpleRealization (realizationId C) S S
  simpleRealizationId _ _ _ p = p

module Budgeted {ℓ} {A M C : Computation {ℓ}}
                (U : SkewImplementation A M) (L : SkewImplementation M C)
                (observationLag realizationLag : Test M) where
  private
    module M = Category M

  composite : SkewImplementation A C
  composite .observe =
    commaComposeWithLag (observe L) (observe U) observationLag
  composite .realize =
    commaComposeWithLag (realize U) (realize L) realizationLag

  module _ (hi : ExcursionThroughConcrete U) (lo : ExcursionThroughConcrete L) where
    private both = observationCompose U L hi lo

    observation : ExcursionThroughConcrete composite
    observation .realizeTransition r o =
      both .realizeTransition (r .fst) (o .fst)
    observation .before {r} {r'} g o =
      both .before {r .fst} {r' .fst} g (o .fst)
    observation .after r {o} {o'} g =
      both .after (r .fst) {o .fst} {o' .fst} g

  module _ (E : ExcursionThroughAbstract U) (D : ExcursionThroughAbstract L) where
    private ED = realizationCompose U L E D

    realization : ExcursionThroughAbstract composite
    realization .realizeTransition o r = ED .realizeTransition (o .fst) (r .fst)
    realization .before {o} {o'} f r =
      ED .before {o .fst} {o' .fst} f (r .fst)
    realization .after o {r} {r'} g =
      ED .after (o .fst) {r .fst} {r' .fst} g

    -- The lower layer receives the observation lag, the actual work
    -- and the realization lag, in that order.
    simpleRealizationCompose :
      {input : Test A} {work subtotal overall : Test M} {result : Test C} →
      ComposableTests {C = M} observationLag work subtotal →
      ComposableTests {C = M} subtotal realizationLag overall →
      SimpleRealization E input work → SimpleRealization D overall result →
      SimpleRealization realization input result
    simpleRealizationCompose addWork addLag hi lo
      (((v , o) , s) , ps) (((r , w) , t) , pt) h ph =
      let k = E .realizeTransition o r h
      in lo v w ((s M.⋆ k) M.⋆ t)
           (addLag (s M.⋆ k) t (addWork s k ps (hi o r h ph)) pt)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (cost : ∀ {x y} → M [ x , y ] → ℕ)
         (subadditive : ∀ {x y z} (s : M [ x , y ]) (t : M [ y , z ]) →
           cost (s ⋆⟨ M ⟩ t) ≤ cost s + cost t)
         (up work down : ℕ) where
  private
    budget = within {C = M} cost
    add = withinCompose {C = M} cost subadditive
    module B = Budgeted U L (budget up) (budget down)

  boundedRealizationCompose :
    (E : ExcursionThroughAbstract U) (D : ExcursionThroughAbstract L)
    {input : Test A} {result : Test C} →
    SimpleRealization E input (budget work) →
    SimpleRealization D (budget ((up + work) + down)) result →
    SimpleRealization (B.realization E D) input result
  boundedRealizationCompose E D {input} {result} =
    B.simpleRealizationCompose E D {input} {budget work} {budget (up + work)}
      {budget ((up + work) + down)} {result}
      (add up work) (add (up + work) down)
