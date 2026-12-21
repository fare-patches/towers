{-
  By default we start in the abstract computation (Home) and do
  the work in the concrete computation (Away). A witness w in W
  pairs the abstract state homeState w with the concrete state
  awayState w. A transition in W pairs a transition on each side.

  To realize a source state on a machine, put the source on the
  left and the machine on the right. To start at the machine and
  observe, exchange the legs. For an aligned implementation the
  same witnesses serve in both directions.

  In Home ← W → Away, homeLeg and awayLeg are functors. In the
  usual abstract-to-concrete orientation these are φ and j.
  Stacking spans matches states and transitions in the middle
  computation by a path pullback. Neither leg is constrained.
-}
module Towers.Implementation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Cubical.Categories.Span.Base using (converseSpan)

module _ {ℓ} where
  -- Use one level so that stacking any two layers stays in Computation.
  Computation : Type (ℓ-suc ℓ)
  Computation = Category ℓ ℓ

  Implementation : Computation → Computation → Type (ℓ-suc ℓ)
  Implementation Home Away = S.Span Home Away ℓ ℓ

  private variable
    A M C : Computation

  idImpl : (A : Computation) → Implementation A A
  idImpl = S.idSpan

  _I⋆_ : Implementation A M → Implementation M C → Implementation A C
  _I⋆_ = S.composeSpan

  -- Home is where we start. Away is where we do the work before
  -- returning. In the usual orientation Home is abstract and Away
  -- concrete. Take the converse span to exchange their roles.
  module View {Home Away : Computation} (I : Implementation Home Away) where
    open S.Span I public renaming (apex to W; left to homeLeg; right to awayLeg)
    module W = Category W

    homeState : W.ob → Category.ob Home
    homeState = Functor.F-ob homeLeg

    awayState : W.ob → Category.ob Away
    awayState = Functor.F-ob awayLeg

    homeTransition : ∀ {x y} → W [ x , y ] → Home [ homeState x , homeState y ]
    homeTransition = Functor.F-hom homeLeg

    awayTransition : ∀ {x y} → W [ x , y ] → Away [ awayState x , awayState y ]
    awayTransition = Functor.F-hom awayLeg

    -- Keep the witness and the path identifying its state on the given side.
    HomeWitness : Category.ob Home → Type ℓ
    HomeWitness = fiber homeState

    AwayWitness : Category.ob Away → Type ℓ
    AwayWitness = fiber awayState

  -- When the question fixes the roles, A is abstract and C concrete.
  -- These are the same projections, with names that say which computation
  -- supplies the transition or state.
  module DirectionalView {A C : Computation} (I : Implementation A C) where
    open View I public renaming
      ( homeLeg to abstractLeg; awayLeg to concreteLeg
      ; homeState to abstractState; awayState to concreteState
      ; homeTransition to abstractTransition; awayTransition to concreteTransition
      ; HomeWitness to AbstractWitness; AwayWitness to ConcreteWitness )

-- Both views name states and transitions from the same traveller's
-- perspective. The return span points back, so swap its legs once.
-- This changes no transition and makes no inverse assumption.
private
  module Crossing {ℓ} {Home Away : Computation {ℓ}} (J : Implementation Home Away) where
    open Category (View.W J) public
    open View J public using (homeLeg; awayLeg; homeState; awayState;
      homeTransition; awayTransition; HomeWitness; AwayWitness)

module Crossings {ℓ} {Home Away : Computation {ℓ}}
                 (out : Implementation Home Away) (back : Implementation Away Home) where
  Going : Computation {ℓ}
  Going = View.W out
  Coming : Computation {ℓ}
  Coming = View.W back

  module Going = Crossing out
  module Coming = Crossing (converseSpan back)
