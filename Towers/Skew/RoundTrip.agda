{-
  A round trip at a starts with an abstract prefix, realizes a state,
  runs concretely to an observation, then finishes with an abstract suffix.
  In the other direction, execution takes an observation, a request and
  a specified realization of its destination.

  These are constructive candidates for the unit and counit. We ask for
  each triangle to be witnessed by a single apex morphism. This is a
  strong condition. There is no quotient of witnesses, no bound on the
  transitions and no assumption that round trips are natural in a.
-}
module Towers.Skew.RoundTrip where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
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

  record RoundTrip (a : A.ob) : Type ℓ where
    no-eta-equality
    field
      start : R.O.ob
      finish : O.O.ob
      prefix : A [ a , R.φ ⟅ start ⟆ ]
      delay : C [ R.concrete start , O.φ ⟅ finish ⟆ ]
      suffix : A [ O.concrete finish , a ]

  record Execution : Type ℓ where
    no-eta-equality
    field
      run : (o : O.O.ob) (r : R.O.ob) →
        A [ O.concrete o , R.φ ⟅ r ⟆ ] → C [ O.φ ⟅ o ⟆ , R.concrete r ]
      before : ∀ {o o'} (f : O.O [ o , o' ]) r h →
        run o r (O.effect f A.⋆ h) ≡ Functor.F-hom O.φ f C.⋆ run o' r h
      after : ∀ o {r r'} (g : R.O [ r , r' ]) h →
        run o r' (h A.⋆ Functor.F-hom R.φ g) ≡ run o r h C.⋆ R.effect g

  open Execution

  record Triangles (E : Execution) {a : A.ob} (t : RoundTrip a) : Type ℓ where
    no-eta-equality
    open RoundTrip t
    field
      -- The detour through finish implements the requested realization.
      realization : ∀ r (h : A [ a , R.φ ⟅ r ⟆ ]) →
        Σ[ g ∈ R.O [ start , r ] ]
          (prefix A.⋆ Functor.F-hom R.φ g ≡ h) ×
          (R.effect g ≡ delay C.⋆ run E finish r (suffix A.⋆ h))
      -- Dually, the detour through start implements the observation.
      observation : ∀ o (h : A [ O.concrete o , a ]) →
        Σ[ f ∈ O.O [ o , finish ] ]
          (O.effect f A.⋆ suffix ≡ h) ×
          (Functor.F-hom O.φ f ≡ run E o start (h A.⋆ prefix) C.⋆ delay)

module _ {ℓ} (C : Computation {ℓ}) where
  private
    identity = aligned (idImpl C)
    module C = Category C

  open RoundTrip
  open Execution
  open Triangles

  roundTripId : ∀ a → RoundTrip identity a
  roundTripId a .start = a
  roundTripId a .finish = a
  roundTripId a .prefix = C.id
  roundTripId a .delay = C.id
  roundTripId a .suffix = C.id

  executionId : Execution identity
  executionId .run _ _ h = h
  executionId .before _ _ _ = refl
  executionId .after _ _ _ = refl

  trianglesId : ∀ a → Triangles identity executionId (roundTripId a)
  trianglesId a .realization r h =
    h , C.⋆IdL h , sym (C.⋆IdL _ ∙ C.⋆IdL h)
  trianglesId a .observation o h =
    h , C.⋆IdR h , sym (C.⋆IdR _ ∙ C.⋆IdR h)

-- A witness-level analogue of an adjunction for two spans. The unit
-- chooses a representative round trip at every abstract state. The
-- counit executes requests between specified endpoints. The two
-- triangles move requests across the chosen trips in the apexes.
-- This does not assert an adjunction for path pullback composition.
record CommaAdjunction {ℓ} {A C : Computation {ℓ}}
       (I : SkewImplementation A C) : Type ℓ where
  no-eta-equality
  field
    unit : (a : Category.ob A) → RoundTrip I a
    counit : Execution I
    triangles : ∀ a → Triangles I counit (unit a)

open CommaAdjunction

identityAdjunction : ∀ {ℓ} (C : Computation {ℓ}) →
  CommaAdjunction (aligned (idImpl C))
identityAdjunction C .unit = roundTripId C
identityAdjunction C .counit = executionId C
identityAdjunction C .triangles = trianglesId C
