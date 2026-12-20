{-
  An excursion through the abstract computation begins with an
  observation and ends with a realization. In between, all the
  changes take place in the abstract computation. What concrete
  transition accounts for the whole excursion?

  Suppose we pause a machine and read its registers and stack to
  reconstruct the state of the source program. We use a source
  interpreter to advance the program through a loop. The machine
  stays paused. Only when we leave the interpreter do we put the
  resulting state back into the machine, ready to resume. We never
  had to decide where to keep the loop counter in the machine
  during any of those iterations.

  An excursion through the concrete computation goes the other way.
  We begin with a realization, let the machine run through the next
  loop, and end with an observation. What source transition accounts
  for that run? We need no source state at each machine instruction.

  In this example A is the source program and C is the machine.
  Two further computations O and R keep track of how they correspond.
  A state o of O records how we read a source state from a machine
  state. A state r of R records how we represent a source state in
  the machine. We call o and r witnesses. Each relates two states
  at the same instant. Neither advances the program.

  Think of time running to the right, with the source program above
  the machine. Observing goes up and realizing goes down. A diagonal
  advances time and changes level. For example, can we switch to
  the interpreter just before a loop iteration or just after it
  and get the same machine run?

  A transition in O relates two observations. It records both what
  changed in the source program and what changed in the machine
  between those observations. A transition in R does the same for
  two realizations. An excursion uses one endpoint of each kind.

  In either direction, takeHome brings back the transition made
  during the excursion. The laws before and after let us move the
  departure and return across a transition. The theorem commute
  combines the two laws when both boundaries move.

    ExcursionThroughAbstract   O to R   source transition in, machine run out
    ExcursionThroughConcrete   R to O   machine run in, source transition out
-}
module Towers.Skew.Excursion where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Skew.Base

open SkewImplementation

module _ {ℓ} {Abroad Home : Computation {ℓ}} (I : SkewImplementation Abroad Home) where
  private
    open SkewView I
    module Abroad = Category Abroad
    module Home = Category Home

  -- We leave Home at o, make a transition in Abroad and return
  -- Home at r. In SkewView the abstract leg leads to Abroad and
  -- the concrete leg to Home. Read ⋆ from left to right.
  --
  -- For the example below, Home is the machine and Abroad the source
  -- program. Reversing I exchanges their roles.
  record Excursion : Type ℓ where
    no-eta-equality
    field
      -- Given a transition h abroad, takeHome returns the transition
      -- at home between the states specified by o and r.
      takeHome : (o : O.ob) (r : R.ob) →
        Abroad [ O.abstractState o , R.abstractState r ] →
        Home [ O.concreteState o , R.concreteState r ]

      -- The upward diagonal of f goes from the machine state at o
      -- to the source state at o'. We can observe at o and take
      -- the source part of f, or run its machine part and observe
      -- at o'. Continuing with h to r must give the same machine
      -- transition either way.
      before : ∀ {o o'} (f : O [ o , o' ]) r h →
        takeHome o r (O.abstractTransition f Abroad.⋆ h) ≡
          O.concreteTransition f Home.⋆ takeHome o' r h

      -- The downward diagonal of g goes from the source state at r
      -- to the machine state at r'. We can realize at r and run
      -- the machine part of g, or take its source part and realize
      -- at r'. After h from o, both choices must give the same
      -- machine transition.
      after : ∀ o {r r'} (g : R [ r , r' ]) h →
        takeHome o r' (h Abroad.⋆ R.abstractTransition g) ≡
          takeHome o r h Home.⋆ R.concreteTransition g

    -- Move both boundaries. The transitions h and k abroad go
    -- from o to r and from o' to r', respectively. If taking f
    -- then k agrees with taking h then g abroad, the corresponding
    -- runs at home agree too.
    commute : ∀ {o o' r r'} (f : O [ o , o' ]) (g : R [ r , r' ])
      (h : Abroad [ O.abstractState o , R.abstractState r ])
      (k : Abroad [ O.abstractState o' , R.abstractState r' ]) →
      O.abstractTransition f Abroad.⋆ k ≡ h Abroad.⋆ R.abstractTransition g →
      O.concreteTransition f Home.⋆ takeHome o' r' k ≡
        takeHome o r h Home.⋆ R.concreteTransition g
    commute {o} {o'} {r} {r'} f g h k square =
      sym (before f r' k) ∙
      cong (takeHome o r') square ∙ after o g h

  -- Skew.Composition uses before and after to account for the extra
  -- execution needed to reach the next layer's observation or
  -- realization point. Even a source identity may require work,
  -- e.g. restoring registers before resumption.

module _ {ℓ} {A C : Computation {ℓ}} where
  -- From observation to realization, take a source transition home
  -- to the machine. We leave along the upward diagonal and return
  -- along the downward one.
  ExcursionThroughAbstract : SkewImplementation A C → Type ℓ
  ExcursionThroughAbstract I = Excursion I

  -- From realization to observation, take a machine run home to
  -- the source program. The diagonals exchange roles. Time still
  -- runs forward.
  ExcursionThroughConcrete : SkewImplementation A C → Type ℓ
  ExcursionThroughConcrete I = Excursion (reverseSkew I)

module _ {ℓ} (C : Computation {ℓ}) where
  -- With C implementing itself by the identity span, both witnesses
  -- are just states of C. The endpoints are already in the types of
  -- the transitions, so we can ignore the two witness arguments.
  -- Pass the requested h down and the executed f up unchanged.
  -- Both sides of each law then compute to the same composite.
  private identity = aligned (idImpl C)
  open Excursion

  realizationId : ExcursionThroughAbstract identity
  realizationId .takeHome _ _ h = h
  realizationId .before _ _ _ = refl
  realizationId .after _ _ _ = refl

  observationId : ExcursionThroughConcrete identity
  observationId .takeHome _ _ f = f
  observationId .before _ _ _ = refl
  observationId .after _ _ _ = refl

{-
  Categorical description

  Take X and Y to be O and R in either order. For a witness x in X,
  φ_X x is its source state and j_X x its machine state. Applying the
  same projections to y in Y gives two sets of possible runs.

    AbstractTransitions[X,Y](x,y) = A(φ_X x, φ_Y y)
    ConcreteTransitions[X,Y](x,y) = C(j_X x, j_Y y)

  A transition into x extends a run at the beginning. A transition
  out of y extends it at the end. This makes each assignment a
  profunctor Xᵒᵖ × Y → Set. The laws before and after say that
  translation commutes with these extensions. In other words, the
  translations are natural transformations.

    takeHome for ExcursionThroughAbstract
      AbstractTransitions[O,R] ⇒ ConcreteTransitions[O,R]
    takeHome for ExcursionThroughConcrete
      ConcreteTransitions[R,O] ⇒ AbstractTransitions[R,O]

  When both spans are graphs of functors, these two operations
  correspond to the two forward units of Grandis2005, §2.1.
  See Skew.Graphs for the correspondence. Here either excursion
  can be given independently, even for spans with many possible
  observations or realizations of a state.

  Skew.Excursion.Properties gives the equivalent formulation on the
  comma composite.
-}
