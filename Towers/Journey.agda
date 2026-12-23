{-
  A Journey lets us define properties once and use them
  in both directions.

  Home is where we start and return. Away is where we do the work.
  Either the abstract or the concrete computation can be Home,
  the other Away.

  In Home ← B → Away, each state of the bridge B pairs a state
  at Home with a state Away.
  Each transition in B tells us what happened on both sides.
-}
module Towers.Journey where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span.Base as S

module _ {ℓ} where
  -- Use one level so that stacking any two layers stays in Computation.
  Computation : Type (ℓ-suc ℓ)
  Computation = Category ℓ ℓ

  -- A span of functors records both views of the same bridge run.
  Journey : Computation → Computation → Type (ℓ-suc ℓ)
  Journey Home Away = S.Span Home Away ℓ ℓ

  module Journey {Home Away : Computation} (J : Journey Home Away) where
    open S.Span J public renaming (apex to B; left to homeLeg; right to awayLeg)
    module B = Category B

    -- The Home state represented by a bridge state.
    homeState : B.ob → Category.ob Home
    homeState = Functor.F-ob homeLeg

    -- The Away state paired with it by this particular crossing.
    awayState : B.ob → Category.ob Away
    awayState = Functor.F-ob awayLeg

    -- Read the bridge run as a transition at Home.
    homeTransition : ∀ {x y} → B [ x , y ] → Home [ homeState x , homeState y ]
    homeTransition = Functor.F-hom homeLeg

    -- Read the same run as the work done Away.
    awayTransition : ∀ {x y} → B [ x , y ] → Away [ awayState x , awayState y ]
    awayTransition = Functor.F-hom awayLeg

    -- From home state h, where can we go? For (w , _) in Destinations h,
    -- the destination is awayState w. Different choices may lead there.
    Destinations : Category.ob Home → Type ℓ
    Destinations = fiber homeState

    -- At away state a, where could we have come from? For (w , _) in
    -- Origins a, the origin is homeState w.
    Origins : Category.ob Away → Type ℓ
    Origins = fiber awayState
