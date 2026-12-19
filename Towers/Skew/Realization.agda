{-
  Given an observation and a chosen destination representative, realize
  the abstract transition as a concrete transition between them. Moving
  either endpoint along an apex morphism composes its concrete effect
  before or after that transition.
  Thus a change of representation can be made on either side of
  translation with the same overall effect.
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

  record TransitionRealization : Type ℓ where
    no-eta-equality
    field
      realizeTransition : (o : O.O.ob) (r : R.O.ob) →
        A [ O.concrete o , R.φ ⟅ r ⟆ ] → C [ O.φ ⟅ o ⟆ , R.concrete r ]
      before : ∀ {o o'} (f : O.O [ o , o' ]) r h →
        realizeTransition o r (O.effect f A.⋆ h) ≡
          Functor.F-hom O.φ f C.⋆ realizeTransition o' r h
      after : ∀ o {r r'} (g : R.O [ r , r' ]) h →
        realizeTransition o r' (h A.⋆ Functor.F-hom R.φ g) ≡
          realizeTransition o r h C.⋆ R.effect g

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module R = View (realize I)
    module O = View (observe I)

  -- From a realization to an observation, translate the whole
  -- concrete run into an abstract effect. Exchanging the spans
  -- gives exactly the two naturality laws at these endpoints.
  TransitionObservation : Type ℓ
  TransitionObservation = TransitionRealization (reverseSkew I)

  observeTransition : TransitionObservation → (r : R.O.ob) (o : O.O.ob) →
    C [ R.concrete r , O.φ ⟅ o ⟆ ] → A [ R.φ ⟅ r ⟆ , O.concrete o ]
  observeTransition = TransitionRealization.realizeTransition

module _ {ℓ} (C : Computation {ℓ}) where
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
