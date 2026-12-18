{-
  An abstract factorization determines a requested prefix. Realize it
  inside the given concrete transition, with no constraint on the
  meaning of the remaining suffix.
-}
module Towers.Cuts.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation

module _ {ℓ} where
  module _ {A C : System {ℓ}} (I : Implementation A C) where
    open View I
    AdmitsCuts : Type ℓ
    AdmitsCuts = ∀ (x y : O.ob) (g : O.Hom[ x , y ]) {a}
      (u : A [ Φ ⟅ x ⟆ , a ]) (v : A [ a , Φ ⟅ y ⟆ ]) →
      (u ⋆⟨ A ⟩ v) ≡ Functor.F-hom Φ {x} {y} g →
      Σ[ w ∈ O.ob ] Σ[ k ∈ O.Hom[ x , w ] ]
        Σ[ t ∈ C [ concrete w , concrete y ] ]
        ((effect k ⋆⟨ C ⟩ t) ≡ effect g) ×
        (Σ[ p ∈ Φ ⟅ w ⟆ ≡ a ]
          PathP (λ i → A [ Φ ⟅ x ⟆ , p i ]) (Functor.F-hom Φ {x} {w} k) u)
