{-
  The chain a → b → c with only a and b visible to the upper layer.
-}
module Towers.Counterexamples.Fixtures.Chain where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Categories.Category

chain : {X : Type₀} → (X → ℕ) → Category ℓ-zero ℓ-zero
chain {X} rank .Category.ob = X
chain rank .Category.Hom[_,_] a b = rank a ≤ rank b
chain rank .Category.id = ≤-refl
chain rank .Category._⋆_ = ≤-trans
chain rank .Category.⋆IdL _ = isProp≤ _ _
chain rank .Category.⋆IdR _ = isProp≤ _ _
chain rank .Category.⋆Assoc _ _ _ = isProp≤ _ _
chain rank .Category.isSetHom = isProp→isSet isProp≤

data Point : Type₀ where
  a b c : Point

height : Point → ℕ
height a = 0
height b = 1
height c = 2

M : Category ℓ-zero ℓ-zero
M = chain height

visible : Point → Type₀
visible a = Unit
visible b = Unit
visible c = ⊥
