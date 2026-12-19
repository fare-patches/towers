{-
  Two one-state computations. Effects admits an idempotent event besides
  the identity. Silent admits only the identity.
-}
module Towers.Counterexamples.Fixtures.Effects where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; isSetBool)
open import Cubical.Data.Unit using (Unit; tt; isSetUnit)
open import Cubical.Categories.Category

_∙ₑ_ : Bool → Bool → Bool
true ∙ₑ b = b
false ∙ₑ b = false

Effects : Category ℓ-zero ℓ-zero
Effects .Category.ob = Unit
Effects .Category.Hom[_,_] _ _ = Bool
Effects .Category.id = true
Effects .Category._⋆_ = _∙ₑ_
Effects .Category.⋆IdL _ = refl
Effects .Category.⋆IdR true = refl
Effects .Category.⋆IdR false = refl
Effects .Category.⋆Assoc true _ _ = refl
Effects .Category.⋆Assoc false _ _ = refl
Effects .Category.isSetHom = isSetBool

Silent : Category ℓ-zero ℓ-zero
Silent .Category.ob = Unit
Silent .Category.Hom[_,_] _ _ = Unit
Silent .Category.id = tt
Silent .Category._⋆_ _ _ = tt
Silent .Category.⋆IdL _ = refl
Silent .Category.⋆IdR _ = refl
Silent .Category.⋆Assoc _ _ _ = refl
Silent .Category.isSetHom = isSetUnit
