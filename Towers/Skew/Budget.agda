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
open import Cubical.Categories.Instances.FullSubcategory
import Cubical.Categories.Span.Base as S
open import Towers.Implementation
open import Towers.Test
open import Towers.Liveness.Staggered using (staggered)
open import Towers.Skew.Base
open import Towers.Skew.RoundTrip
open import Towers.Skew.Composition

open SkewImplementation
open RequestExecution
open RoundTrip
open Triangles
open RoundTripStructure

module _ {ℓ} {A C : Computation {ℓ}} {I : SkewImplementation A C} where
  private
    module O = View (observe I)
    module R = View (realize I)

  SimpleExecution : RequestExecution I → Test A → Test C → Type ℓ
  SimpleExecution E abstractTest concreteTest =
    ∀ o r (h : A [ O.concrete o , R.φ ⟅ r ⟆ ]) →
      abstractTest h → concreteTest (E .run o r h)

module _ {ℓ} (C : Computation {ℓ}) (S : Test C) where
  simpleExecutionId : SimpleExecution (executionId C) S S
  simpleExecutionId _ _ _ p = p

private
  restrict : ∀ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) →
    (View.O.ob I → Type ℓ) → Implementation A C
  restrict I P = S.span (FullSubcategory O P) (φ ∘F incl) (j ∘F incl)
    where
    open View I
    incl = FullInclusion O P

-- A single directed span composition, shared by both directions.
withLag : ∀ {ℓ} {A M C : Computation {ℓ}} →
  Implementation A M → Implementation M C → Test M → Implementation A C
withLag U L S = restrict (staggered U L) (λ z → S (z .snd))

module Budgeted {ℓ} {A M C : Computation {ℓ}}
                (U : SkewImplementation A M) (L : SkewImplementation M C)
                (observationLag realizationLag : Test M) where
  private
    module M = Category M
    module RU = View (realize U)

  composite : SkewImplementation A C
  composite .observe = withLag (observe L) (observe U) observationLag
  composite .realize = withLag (realize U) (realize L) realizationLag

  module _ (E : RequestExecution U) (D : RequestExecution L) where
    private ED = executionCompose U L E D

    execute : RequestExecution composite
    execute .run o r = ED .run (o .fst) (r .fst)
    execute .before {o} {o'} f r =
      ED .before {o .fst} {o' .fst} f (r .fst)
    execute .after o {r} {r'} g =
      ED .after (o .fst) {r .fst} {r' .fst} g

    -- The lower layer receives the observation lag, the actual work
    -- and the realization lag, in that order.
    simpleExecutionCompose :
      {request : Test A} {work subtotal overall : Test M} {result : Test C} →
      ComposableTests {C = M} observationLag work subtotal →
      ComposableTests {C = M} subtotal realizationLag overall →
      SimpleExecution E request work → SimpleExecution D overall result →
      SimpleExecution execute request result
    simpleExecutionCompose addWork addLag hi lo
      (((v , o) , s) , ps) (((r , w) , t) , pt) h ph =
      let k = E .run o r h
      in lo v w ((s M.⋆ k) M.⋆ t)
           (addLag (s M.⋆ k) t (addWork s k ps (hi o r h ph)) pt)

  module _ (hi : RoundTripStructure U) (lo : RoundTripStructure L) where
    private
      unrestricted = composeRoundTrips U L hi lo
      top = hi .unit
      bottom : ∀ a → RoundTrip L (RU.concrete (top a .start))
      bottom a = lo .unit (RU.concrete (top a .start))

    -- The lower prefix is the whole realization lag. The observation
    -- allowance must also pay for the upper delay.
    roundTrips :
      (∀ a → realizationLag (bottom a .prefix)) →
      (∀ a → observationLag (bottom a .suffix M.⋆ top a .delay)) →
      RoundTripStructure composite
    roundTrips down up .unit a .start = unrestricted .unit a .start , down a
    roundTrips down up .unit a .finish = unrestricted .unit a .finish , up a
    roundTrips down up .unit a .prefix = top a .prefix
    roundTrips down up .unit a .suffix = top a .suffix
    roundTrips down up .unit a .delay = bottom a .delay
    roundTrips down up .counit = execute (hi .counit) (lo .counit)
    roundTrips down up .triangles a .realization r =
      unrestricted .triangles a .realization (r .fst)
    roundTrips down up .triangles a .observation o =
      unrestricted .triangles a .observation (o .fst)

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

  boundedExecutionCompose :
    (E : RequestExecution U) (D : RequestExecution L)
    {request : Test A} {result : Test C} →
    SimpleExecution E request (budget work) →
    SimpleExecution D (budget ((up + work) + down)) result →
    SimpleExecution (B.execute E D) request result
  boundedExecutionCompose E D {request} {result} =
    B.simpleExecutionCompose E D {request} {budget work} {budget (up + work)}
      {budget ((up + work) + down)} {result}
      (add up work) (add (up + work) down)
