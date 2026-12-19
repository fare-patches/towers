{-
  Execute an abstract request from an observation to a specified
  realization. Moving either endpoint along an apex morphism agrees
  with composing its concrete effect before or after the execution.
-}
module Towers.Skew.Execution where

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

  record RequestExecution : Type ℓ where
    no-eta-equality
    field
      run : (o : O.O.ob) (r : R.O.ob) →
        A [ O.concrete o , R.φ ⟅ r ⟆ ] → C [ O.φ ⟅ o ⟆ , R.concrete r ]
      before : ∀ {o o'} (f : O.O [ o , o' ]) r h →
        run o r (O.effect f A.⋆ h) ≡ Functor.F-hom O.φ f C.⋆ run o' r h
      after : ∀ o {r r'} (g : R.O [ r , r' ]) h →
        run o r' (h A.⋆ Functor.F-hom R.φ g) ≡ run o r h C.⋆ R.effect g

module _ {ℓ} (C : Computation {ℓ}) where
  private identity = aligned (idImpl C)
  open RequestExecution

  executionId : RequestExecution identity
  executionId .run _ _ h = h
  executionId .before _ _ _ = refl
  executionId .after _ _ _ = refl
