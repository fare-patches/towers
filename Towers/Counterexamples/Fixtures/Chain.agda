{-
  The chain a → b → c with only a and b visible to the upper layer.
-}
module Towers.Counterexamples.Fixtures.Chain where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Categories.Category
open import Towers.Progress.Base using (Progress)

chain : {X : Type₀} → (X → ℕ) → Category ℓ-zero ℓ-zero
chain {X} rank .Category.ob = X
chain rank .Category.Hom[_,_] a b = rank a ≤ rank b
chain rank .Category.id = ≤-refl
chain rank .Category._⋆_ = ≤-trans
chain rank .Category.⋆IdL _ = isProp≤ _ _
chain rank .Category.⋆IdR _ = isProp≤ _ _
chain rank .Category.⋆Assoc _ _ _ = isProp≤ _ _
chain rank .Category.isSetHom = isProp→isSet isProp≤

-- The threshold is one plus the supplied index.
rankProgress : (X : Category ℓ-zero ℓ-zero) (rank : Category.ob X → ℕ) →
  (∀ {x y} → X [ x , y ] → rank x ≤ rank y) → ℕ → Progress X ℓ-zero
rankProgress X rank mono n .Progress.isProgress {x} {y} _ =
  suc n + rank x ≤ rank y
rankProgress X rank mono n .Progress.idIsNotProgress p =
  <-irrefl (≤-trans (suc-≤-suc (≤SumRight {k = n})) p)
rankProgress X rank mono n .Progress.transˡ f g p =
  ≤-trans (≤-+ˡ {k = suc n} (mono f)) p
rankProgress X rank mono n .Progress.transʳ f g p = ≤-trans p (mono g)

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
