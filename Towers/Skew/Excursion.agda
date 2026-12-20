{-
  An excursion goes through the level where the caller supplies a
  transition. Through the abstract level, we use a source step to
  produce a machine run. Through the concrete level, we use a machine
  run to report a source transition.

  For an excursion through the abstract level, suppose we stop with
  3 in register 5. The debugger shows x = 3. We request
  the source step x := x + 1 and specify that x must be in register 7
  on resumption. The result is a machine run from the stopped state
  to the chosen state with 4 in register 7.

  For an excursion through the concrete level, we
  resume with x = 4, let the machine run and observe x = 9 at the
  next stop. Given that machine run, the debugger reports the source
  transition that took us from x = 4 to x = 9.

  We keep track of four computations. A is the source program and C
  is the machine. O and R each keep track of both levels at once.

  A state of O records an observation, such as reading x from
  register 5 at the first stop. A state of R records a realization,
  such as keeping x in register 7 when we resume. We call these
  records witnesses. Each tells us which source state goes with
  which machine state, and how we know they go together.

  A transition in O or R records a source transition and a machine
  transition that go together. For example, a single transition in O
  might relate two stops, recording both the change from x = 3 to
  x = 4 and the instructions that made the change.

  Each excursion uses one witness of each kind. Together they give
  both endpoints at both levels. Their order tells us which trip
  we are making.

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
      realizeTransition : (o : O.ob) (r : R.ob) →
        A [ O.abstractState o , R.abstractState r ] →
        C [ O.concreteState o , R.concreteState r ]

      -- f takes us from observation o to observation o'. The source
      -- transition h starts at the meaning of o' and ends at that of r.
      -- We can include the source effect of f in the request, or first
      -- run the machine part of f and realize h from o'. Both ways
      -- must give the same machine transition.
      before : ∀ {o o'} (f : O [ o , o' ]) r h →
        realizeTransition o r (O.abstractTransition f A.⋆ h) ≡
          O.concreteTransition f C.⋆ realizeTransition o' r h

      -- h takes us from the meaning of o to that of r. The transition
      -- g continues from realization r to r'. We can ask to realize
      -- the extended source transition directly to r', or realize h
      -- to r and then run the machine part of g.
      after : ∀ o {r r'} (g : R [ r , r' ]) h →
        realizeTransition o r' (h A.⋆ R.abstractTransition g) ≡
          realizeTransition o r h C.⋆ R.concreteTransition g

    -- Move both endpoints at once. Starting at o, we can follow f
    -- then k, or h then g, to reach the meaning of r'. If the two
    -- abstract runs agree, the corresponding machine runs agree too.
    translateSquare : ∀ {o o' r r'} (f : O [ o , o' ]) (g : R [ r , r' ])
      (h : A [ O.abstractState o , R.abstractState r ])
      (k : A [ O.abstractState o' , R.abstractState r' ]) →
      O.abstractTransition f A.⋆ k ≡ h A.⋆ R.abstractTransition g →
      O.concreteTransition f C.⋆ realizeTransition o' r' k ≡
        realizeTransition o r h C.⋆ R.concreteTransition g
    translateSquare {o} {o'} {r} {r'} f g h k square =
      sym (before f r' k) ∙
      cong (realizeTransition o r') square ∙ after o g h

  -- Skew.Composition uses before and after to account for the extra
  -- execution needed to reach the next layer's observation or
  -- realization point. Even a source identity may require work,
  -- e.g. restoring registers before resumption.

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    open SkewView I

  -- We go from A through C back to A. Start the machine at r and
  -- inspect it later at o. Exchanging
  -- the roles of source and machine with reverseSkew lets us reuse
  -- the same definition. Now before moves between two resumptions
  -- and after moves between two stops. Time still runs forward.
  ExcursionThroughConcrete : Type ℓ
  ExcursionThroughConcrete = ExcursionThroughAbstract (reverseSkew I)

  -- Given the observation operation and the actual machine run
  -- f from r to o, report the source transition from the state we
  -- resumed to the state the debugger now displays.
  observeTransition : ExcursionThroughConcrete → (r : R.ob) (o : O.ob) →
    C [ R.concreteState r , O.concreteState o ] →
    A [ R.abstractState r , O.abstractState o ]
  observeTransition = ExcursionThroughAbstract.realizeTransition

module _ {ℓ} (C : Computation {ℓ}) where
  -- With C implementing itself by the identity span, both witnesses
  -- are just states of C. The endpoints are already in the types of
  -- the transitions, so we can ignore the two witness arguments.
  -- Pass the requested h down and the executed f up unchanged.
  -- Both sides of each law then compute to the same composite.
  private identity = aligned (idImpl C)
  open ExcursionThroughAbstract

  realizationId : ExcursionThroughAbstract identity
  realizationId .realizeTransition _ _ h = h
  realizationId .before _ _ _ = refl
  realizationId .after _ _ _ = refl

  observationId : ExcursionThroughConcrete identity
  observationId .realizeTransition _ _ f = f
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

    realizeTransition : AbstractTransitions[O,R] ⇒ ConcreteTransitions[O,R]
    observeTransition : ConcreteTransitions[R,O] ⇒ AbstractTransitions[R,O]

  Skew.Excursion.Properties gives the equivalent formulation on the
  comma composite.
-}
