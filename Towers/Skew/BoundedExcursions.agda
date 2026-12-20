{-
  If we limit the work in one computation, how much work can its
  translation require in the other? Here we fix both safe points
  and the transition between them. We can bound the cost of realizing
  an abstract transition and the size of the abstract change reported
  for a concrete transition independently.

  Suppose a source step takes at most 10 bytecode instructions.
  Allow 2 more to finish the current statement before observing
  the source state and 3 to reach a point where the machine can
  resume. If the lower layer can realize any such transition of at most
  15 instructions within a millisecond, the whole step, including
  both switches, fits in that millisecond.

  Add the two lags and the work between them in bytecode units.
  Then translate that total into machine time. Charging separately
  for the source step and the instructions that implement it would
  count the same work twice. A shared consumable budget would charge
  only distinct expenses measured in common units.

  In the other direction, the machine transition is given. Start
  where we realized, account for the machine work, and finish where
  we observe. The same two lags now occur in the opposite order.

  Exchanging the spans and reversing the order of the layers gives
  both composition laws from one proof. No soundness is required.
-}
module Towers.Skew.BoundedExcursions where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Excursion

open import Towers.Skew.Budget using (module Budgeted)

open Excursion

module _ {ℓ} {A C : Computation {ℓ}} {I : SkewImplementation A C} where
  open SkewView I

  -- Observe at o, perform h in A, then resume at r. What work in C
  -- does E assign to the whole excursion?
  SimpleRealization : ExcursionThroughAbstract I → Test A → Test C → Type ℓ
  SimpleRealization E input result =
    ∀ o r (h : A [ O.abstractState o , R.abstractState r ]) →
      input h → result (E .takeHome o r h)

module _ {ℓ} {A C : Computation {ℓ}} {I : SkewImplementation A C} where
  -- Realize at r, perform a transition in C, then observe at o.
  -- What change in A does the observer report?
  SimpleObservation : ExcursionThroughConcrete I → Test C → Test A → Type ℓ
  SimpleObservation = SimpleRealization {I = reverseSkew I}

-- Each direction takes its input test first and its result test second.
BoundedExcursions : ∀ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) →
  ExcursionThroughAbstract I → ExcursionThroughConcrete I →
  Test A → Test C → Test C → Test A → Type ℓ
BoundedExcursions I down up inputA resultC inputC resultA =
  SimpleRealization down inputA resultC × SimpleObservation {I = I} up inputC resultA

module _ {ℓ} (C : Computation {ℓ}) (S : Test C) where
  simpleRealizationId : SimpleRealization (realizationId C) S S
  simpleRealizationId _ _ _ p = p

  simpleObservationId : SimpleObservation {I = aligned (idImpl C)} (observationId C) S S
  simpleObservationId = simpleRealizationId

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (observationLag realizationLag : Test M) where
  private
    module B = Budgeted U L observationLag realizationLag
    module M = Category M

  module _ (E : ExcursionThroughAbstract U) (D : ExcursionThroughAbstract L) where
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
      SimpleRealization (B.realization E D) input result
    simpleRealizationCompose addWork addLag hi lo
      (((v , o) , s) , ps) (((r , w) , t) , pt) h ph =
      let k = E .takeHome o r h
      in lo v w ((s M.⋆ k) M.⋆ t)
           (addLag (s M.⋆ k) t (addWork s k ps (hi o r h ph)) pt)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (observationLag realizationLag : Test M) where
  private
    module B = Budgeted U L observationLag realizationLag

  -- The lower layer reports the work in M. Prepend the realization
  -- lag and append the observation lag before asking the upper layer
  -- to explain the whole transition.
  simpleObservationCompose :
    (hi : ExcursionThroughConcrete U) (lo : ExcursionThroughConcrete L)
    {input : Test C} {work subtotal overall : Test M} {result : Test A} →
    ComposableTests {C = M} realizationLag work subtotal →
    ComposableTests {C = M} subtotal observationLag overall →
    SimpleObservation {I = L} lo input work → SimpleObservation {I = U} hi overall result →
    SimpleObservation {I = B.composite} (B.observation hi lo) input result
  simpleObservationCompose hi lo {input} {work} {subtotal} {overall} {result} =
    simpleRealizationCompose (reverseSkew L) (reverseSkew U) realizationLag observationLag
      lo hi {input} {work} {subtotal} {overall} {result}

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
    simpleRealizationCompose U L (budget up) (budget down) E D
      {input} {budget work} {budget (up + work)}
      {budget ((up + work) + down)} {result}
      (add up work) (add (up + work) down)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (cost : ∀ {x y} → M [ x , y ] → ℕ)
         (subadditive : ∀ {x y z} (s : M [ x , y ]) (t : M [ y , z ]) →
           cost (s ⋆⟨ M ⟩ t) ≤ cost s + cost t)
         (up work down : ℕ) where
  private
    budget = within {C = M} cost
    module B = Budgeted U L (budget up) (budget down)

  boundedObservationCompose :
    (hi : ExcursionThroughConcrete U) (lo : ExcursionThroughConcrete L)
    {input : Test C} {result : Test A} →
    SimpleObservation {I = L} lo input (budget work) →
    SimpleObservation {I = U} hi (budget ((down + work) + up)) result →
    SimpleObservation {I = B.composite} (B.observation hi lo) input result
  boundedObservationCompose hi lo {input} {result} =
    boundedRealizationCompose (reverseSkew L) (reverseSkew U)
      cost subadditive down work up lo hi {input} {result}
