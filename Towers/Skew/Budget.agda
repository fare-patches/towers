{-
  How much work must the lower layer handle to realize a source
  transition? We prove that it suffices to cover the upper layer's
  work plus two allowances for reaching safe points, one to observe
  the source state and one to resume the machine.

  Suppose a source step takes at most 10 bytecode instructions.
  Allow 2 more to finish the current statement before observing
  the source state and 3 to reach a point where the machine can
  resume. If the lower layer can realize any such transition of at most
  15 instructions within a millisecond, the whole step, including
  both switches, fits in that millisecond.

  The simplicity budget limits which observations and realizations
  we admit for the composite. Here we accept a pair of observations
  only if the bytecode transition connecting them takes at most
  two instructions.

  The two observations together with that transition (the lag)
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
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Comma using (restrictedCommaCompose)
open import Towers.Skew.Base
open import Towers.Skew.Excursion
open import Towers.Skew.Composition

open SkewImplementation
open Excursion

module _ {ℓ} {A C : Computation {ℓ}} {I : SkewImplementation A C} where
  private
    module O = View (observe I)
    module R = View (realize I)

  -- For any starting observation o and final realization r, if the
  -- source transition h passes abstractTest, the concrete transition that
  -- E assigns to it must pass concreteTest.
  SimpleRealization : ExcursionThroughAbstract I → Test A → Test C → Type ℓ
  SimpleRealization E abstractTest concreteTest =
    ∀ o r (h : A [ O.concrete o , R.φ ⟅ r ⟆ ]) →
      abstractTest h → concreteTest (E .takeHome o r h)

module _ {ℓ} (C : Computation {ℓ}) (S : Test C) where
  simpleRealizationId : SimpleRealization (realizationId C) S S
  simpleRealizationId _ _ _ p = p

module Budgeted {ℓ} {A M C : Computation {ℓ}}
                (U : SkewImplementation A M) (L : SkewImplementation M C)
                (observationLag realizationLag : Test M) where
  private
    module M = Category M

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

    -- The upper layer E turns h into the middle transition k.
    -- Given ph that h passes input, hi shows that k passes work.
    -- The observation pair (v , o) supplies lag s with evidence ps.
    -- The realization pair (r , w) supplies lag t with evidence pt.
    -- addWork checks s ⋆ k against subtotal, then addLag checks
    -- (s ⋆ k) ⋆ t against overall. Now lo gives the result guarantee
    -- for the concrete transition D supplies between v and w.
    simpleRealizationCompose :
      {input : Test A} {work subtotal overall : Test M} {result : Test C} →
      ComposableTests {C = M} observationLag work subtotal →
      ComposableTests {C = M} subtotal realizationLag overall →
      SimpleRealization E input work → SimpleRealization D overall result →
      SimpleRealization realization input result
    simpleRealizationCompose addWork addLag hi lo
      (((v , o) , s) , ps) (((r , w) , t) , pt) h ph =
      let k = E .takeHome o r h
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

  -- Only the middle computation uses numerical bounds here.
  -- Subadditivity lets us add the three allowances even if executing
  -- the parts together costs less. The input and result tests are free
  -- to use different measures.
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
