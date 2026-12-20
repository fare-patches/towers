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

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    open SkewView I
    module A = Category A
    module C = Category C

  -- I implements A in C. We go from C through A back to C.
  -- Observation o tells us where the source transition starts.
  -- Realization r tells us where the machine run must end.
  -- Read ⋆ from left to right.
  record ExcursionThroughAbstract : Type ℓ where
    no-eta-equality
    field
      -- At o we know what the machine state means. Given a source
      -- transition h from that meaning to the meaning of r, produce
      -- a machine transition ending at the exact state chosen by r.
      takeHome : (o : O.ob) (r : R.ob) →
        A [ O.abstractState o , R.abstractState r ] →
        C [ O.concreteState o , R.concreteState r ]

      -- The upward diagonal of f goes from the machine state at o
      -- to the source state at o'. We can observe at o and take
      -- the source part of f, or run its machine part and observe
      -- at o'. Continuing with h to r must give the same machine
      -- transition either way.
      before : ∀ {o o'} (f : O [ o , o' ]) r h →
        takeHome o r (O.abstractTransition f A.⋆ h) ≡
          O.concreteTransition f C.⋆ takeHome o' r h

      -- The downward diagonal of g goes from the source state at r
      -- to the machine state at r'. We can realize at r and run
      -- the machine part of g, or take its source part and realize
      -- at r'. After h from o, both choices must give the same
      -- machine transition.
      after : ∀ o {r r'} (g : R [ r , r' ]) h →
        takeHome o r' (h A.⋆ R.abstractTransition g) ≡
          takeHome o r h C.⋆ R.concreteTransition g

    -- Move both boundaries. The source transitions h and k go
    -- from o to r and from o' to r', respectively. If taking f
    -- then k agrees with taking h then g at the source level,
    -- the corresponding machine runs agree too.
    commute : ∀ {o o' r r'} (f : O [ o , o' ]) (g : R [ r , r' ])
      (h : A [ O.abstractState o , R.abstractState r ])
      (k : A [ O.abstractState o' , R.abstractState r' ]) →
      O.abstractTransition f A.⋆ k ≡ h A.⋆ R.abstractTransition g →
      O.concreteTransition f C.⋆ takeHome o' r' k ≡
        takeHome o r h C.⋆ R.concreteTransition g
    commute {o} {o'} {r} {r'} f g h k square =
      sym (before f r' k) ∙
      cong (takeHome o r') square ∙ after o g h

  -- Skew.Composition uses before and after to account for the extra
  -- execution needed to reach the next layer's observation or
  -- realization point. Even a source identity may require work,
  -- e.g. restoring registers before resumption.

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  -- We go from A through C back to A. Start the machine at r and
  -- inspect it later at o. Exchanging the two levels with reverseSkew
  -- puts the downward diagonal at the start (before, between
  -- realizations) and the upward diagonal at the end (after, between
  -- observations). Time still runs forward.
  ExcursionThroughConcrete : Type ℓ
  ExcursionThroughConcrete = ExcursionThroughAbstract (reverseSkew I)

-- For a concrete excursion E, takeHome takes a realization r,
-- an observation o and the machine run from r to o. It brings back
-- the source transition. The same laws and proof of commute apply
-- with realizations at departure and observations at return.
module ExcursionThroughConcrete {ℓ} {A C : Computation {ℓ}}
    {I : SkewImplementation A C} (E : ExcursionThroughConcrete I) =
  ExcursionThroughAbstract E

module _ {ℓ} (C : Computation {ℓ}) where
  -- With C implementing itself by the identity span, both witnesses
  -- are just states of C. The endpoints are already in the types of
  -- the transitions, so we can ignore the two witness arguments.
  -- Pass the requested h down and the executed f up unchanged.
  -- Both sides of each law then compute to the same composite.
  private identity = aligned (idImpl C)
  open ExcursionThroughAbstract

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

    ExcursionThroughAbstract.takeHome
      AbstractTransitions[O,R] ⇒ ConcreteTransitions[O,R]
    ExcursionThroughConcrete.takeHome
      ConcreteTransitions[R,O] ⇒ AbstractTransitions[R,O]

  Skew.Excursion.Properties gives the equivalent formulation on the
  comma composite.
-}
