{-
  Two one-state computations. Events admits an idempotent event besides
  the identity. Silent admits only the identity.
-}
module Towers.Examples.Fixtures.Events where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; isSetBool)
open import Cubical.Data.Unit using (Unit; tt; isSetUnit)
open import Cubical.Categories.Category

-- false records that the event happened at least once.
_∙ₑ_ : Bool → Bool → Bool
true ∙ₑ b = b
false ∙ₑ b = false

-- A second occurrence has the same effect as the first.
Events : Category ℓ-zero ℓ-zero
Events .Category.ob = Unit
Events .Category.Hom[_,_] _ _ = Bool
Events .Category.id = true
Events .Category._⋆_ = _∙ₑ_
Events .Category.⋆IdL _ = refl
Events .Category.⋆IdR true = refl
Events .Category.⋆IdR false = refl
Events .Category.⋆Assoc true _ _ = refl
Events .Category.⋆Assoc false _ _ = refl
Events .Category.isSetHom = isSetBool

-- Erasing even the occurrence leaves a single possible run.
Silent : Category ℓ-zero ℓ-zero
Silent .Category.ob = Unit
Silent .Category.Hom[_,_] _ _ = Unit
Silent .Category.id = tt
Silent .Category._⋆_ _ _ = tt
Silent .Category.⋆IdL _ = refl
Silent .Category.⋆IdR _ = refl
Silent .Category.⋆Assoc _ _ _ = refl
Silent .Category.isSetHom = isSetUnit
