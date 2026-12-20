{-
  A roundtrip starts and ends in the same computation, possibly at
  different states. A concrete roundtrip observes, takes an abstract
  transition and realizes the result. An abstract roundtrip realizes,
  takes a concrete transition and observes the result.

  For example, a debugger implements a source step from a breakpoint
  to a chosen machine state ready to resume. It then reports
  the source transition from resumption to the next breakpoint.

  For witness categories X and Y (O for observations, R for
  realizations), the span legs give two ways to ask which transitions
  connect x in X to y in Y. Project both witnesses to A or both to C.

    AbstractTransitions[X,Y](x,y) = A(φ_X x, φ_Y y)
    ConcreteTransitions[X,Y](x,y) = C(j_X x, j_Y y)

  These are profunctors, i.e. functors Xᵒᵖ × Y → Set. Each roundtrip
  supplies a natural transformation between them.

    realizeTransition : AbstractTransitions[O,R] ⇒ ConcreteTransitions[O,R]
    observeTransition : ConcreteTransitions[R,O] ⇒ AbstractTransitions[R,O]

  The law before expresses naturality under precomposition at x,
  and after under postcomposition at y. Skew.Roundtrip.Properties
  gives the equivalent formulation on the comma composite.
-}
module Towers.Skew.Roundtrip where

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

  -- I implements A in C. An object o of O witnesses an observation,
  -- and an object r of R witnesses a realization. Each relates a
  -- source state in A to a machine state in C. Read ⋆ left to right.
  record ConcreteRoundtrip : Type ℓ where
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

  -- Now start the machine at r and inspect it later at o.
  -- reverseSkew exchanges A with C and R with O. Thus before now
  -- handles a prefix between realizations and after a suffix between
  -- observations. The run itself still goes forward from r to o.
  -- In general we cannot feed the output of realizeTransition to
  -- observeTransition directly. Realization goes from o to r, while
  -- observation expects a run from a realization to an observation.
  AbstractRoundtrip : Type ℓ
  AbstractRoundtrip = ConcreteRoundtrip (reverseSkew I)

  -- Given the observation operation and the actual machine run
  -- f from r to o, report its source effect from the state we
  -- resumed to the state the debugger now displays.
  observeTransition : AbstractRoundtrip → (r : R.ob) (o : O.ob) →
    C [ R.concreteState r , O.concreteState o ] →
    A [ R.abstractState r , O.abstractState o ]
  observeTransition = ConcreteRoundtrip.realizeTransition

module _ {ℓ} (C : Computation {ℓ}) where
  -- With C implementing itself by the identity span, both witnesses
  -- are just states of C. The endpoints are already in the types of
  -- the transitions, so we can ignore the two witness arguments.
  -- Pass the requested h down and the executed f up unchanged.
  -- Both sides of each law then compute to the same composite.
  private identity = aligned (idImpl C)
  open ConcreteRoundtrip

  realizationId : ConcreteRoundtrip identity
  realizationId .realizeTransition _ _ h = h
  realizationId .before _ _ _ = refl
  realizationId .after _ _ _ = refl

  observationId : AbstractRoundtrip identity
  observationId .realizeTransition _ _ f = f
  observationId .before _ _ _ = refl
  observationId .after _ _ _ = refl
