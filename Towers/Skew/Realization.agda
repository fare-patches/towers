{-
  From observation to realization, we translate abstract transitions
  into concrete ones. From realization to observation, we translate
  concrete transitions into abstract ones. Both translations are
  natural in the two supplied endpoint witnesses.

  For example, a debugger implements a source step from a breakpoint
  to a chosen machine state ready to resume. It then reports
  the source effect of the run from resumption to the next breakpoint.
-}
module Towers.Skew.Realization where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Skew.Base

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module R = View (realize I)
    module O = View (observe I)
    module A = Category A
    module C = Category C

  -- I implements A in C. In each span φ is the left leg and j the
  -- right leg. The spans face opposite ways.
  --
  --   witness                 abstract state   concrete state
  --   o in O.O (observe I)    O.j ⟅ o ⟆        O.φ ⟅ o ⟆
  --   r in R.O (realize I)    R.φ ⟅ r ⟆        R.j ⟅ r ⟆
  --
  -- A transition in either apex records a pair of related transitions,
  -- one in A and one in C. Read ⋆ in execution order, left to right.
  record TransitionRealization : Type ℓ where
    no-eta-equality
    field
      -- At o we know what the machine state means. Given a source
      -- transition h from that meaning to the meaning of r, produce
      -- a machine transition ending at the exact state chosen by r.
      realizeTransition : (o : O.O.ob) (r : R.O.ob) →
        A [ O.j ⟅ o ⟆ , R.φ ⟅ r ⟆ ] → C [ O.φ ⟅ o ⟆ , R.j ⟅ r ⟆ ]

      -- f takes us from observation o to observation o'. The source
      -- transition h starts at the meaning of o' and ends at that of r.
      -- We can include the source effect of f in the request, or first
      -- run the machine part of f and realize h from o'. Both ways
      -- must give the same machine transition.
      before : ∀ {o o'} (f : O.O [ o , o' ]) r h →
        realizeTransition o r (Functor.F-hom O.j f A.⋆ h) ≡
          Functor.F-hom O.φ f C.⋆ realizeTransition o' r h

      -- h takes us from the meaning of o to that of r. The transition
      -- g continues from realization r to r'. We can ask to realize
      -- the extended source transition directly to r', or realize h
      -- to r and then run the machine part of g.
      after : ∀ o {r r'} (g : R.O [ r , r' ]) h →
        realizeTransition o r' (h A.⋆ Functor.F-hom R.φ g) ≡
          realizeTransition o r h C.⋆ Functor.F-hom R.j g

  -- Skew.Composition uses before and after to account for the extra
  -- execution needed to reach the next layer's observation or
  -- realization point. Even a source identity may require work,
  -- e.g. restoring registers before resumption.

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module R = View (realize I)
    module O = View (observe I)

  -- Now start the machine at r and inspect it later at o.
  -- reverseSkew exchanges A with C and R with O. Thus before now
  -- handles a prefix between realizations and after a suffix between
  -- observations. The run itself still goes forward from r to o.
  -- In general we cannot feed the output of realizeTransition to
  -- observeTransition directly. Realization goes from o to r, while
  -- observation expects a run from a realization to an observation.
  TransitionObservation : Type ℓ
  TransitionObservation = TransitionRealization (reverseSkew I)

  -- Given the observation operation and the actual machine run
  -- f from r to o, report its source effect from the state we
  -- resumed to the state the debugger now displays.
  observeTransition : TransitionObservation → (r : R.O.ob) (o : O.O.ob) →
    C [ R.j ⟅ r ⟆ , O.φ ⟅ o ⟆ ] → A [ R.φ ⟅ r ⟆ , O.j ⟅ o ⟆ ]
  observeTransition = TransitionRealization.realizeTransition

module _ {ℓ} (C : Computation {ℓ}) where
  -- With C implementing itself by the identity span, both witnesses
  -- are just states of C. The endpoints are already in the types of
  -- the transitions, so we can ignore the two witness arguments.
  -- Pass the requested h down and the executed f up unchanged.
  -- Both sides of each law then compute to the same composite.
  private identity = aligned (idImpl C)
  open TransitionRealization

  realizationId : TransitionRealization identity
  realizationId .realizeTransition _ _ h = h
  realizationId .before _ _ _ = refl
  realizationId .after _ _ _ = refl

  observationId : TransitionObservation identity
  observationId .realizeTransition _ _ f = f
  observationId .before _ _ _ = refl
  observationId .after _ _ _ = refl
