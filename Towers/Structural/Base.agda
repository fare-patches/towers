{-
  This module defines structural properties of spans A ← O → C read
  from A to C. Each existence property and its laws are parameterized
  by a modality applied separately to each fiber.
-}
module Towers.Structural.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Cubical.Categories.Functor.Modal using (◯SurjectiveOb; ◯Full)
open import Cubical.Modalities.Family
  using (ModalFamily; propTruncFamily; identityFamily)
open import Towers.Implementation

module Modal (D : ModalFamily) {ℓ} where
  private variable
    A C : System {ℓ}

  Total : Implementation A C → Type ℓ
  Total I = ◯SurjectiveOb D (View.Φ I)

  Surjective : Implementation A C → Type ℓ
  Surjective I = ◯SurjectiveOb D (View.j I)

  LocallyTotal : Implementation A C → Type ℓ
  LocallyTotal I = ◯Full D (View.Φ I)

  Full : Implementation A C → Type ℓ
  Full I = ◯Full D (View.j I)

open Modal propTruncFamily public renaming
  ( Total to isTotal
  ; Surjective to isSurjective
  ; LocallyTotal to isLocallyTotal
  ; Full to isFull
  )
open Modal identityFamily public renaming
  ( Total to SplitTotal
  ; Surjective to SplitSurjective
  ; LocallyTotal to SplitLocallyTotal
  ; Full to SplitFull
  )

module _ {ℓ} where
  private variable
    A C : System {ℓ}

  isFullyFaithful : Implementation A C → Type ℓ
  isFullyFaithful I = Functor.isFullyFaithful (View.j I)

  isFaithful : Implementation A C → Type ℓ
  isFaithful I = Functor.isFaithful (View.j I)

  module _ (I : Implementation A C) where
    open View I using (O; Φ; j)
    open Functor hiding (isFaithful; isFullyFaithful; isFull)

    -- Fullness guarantees existence. The abstract meaning may still depend
    -- on which lift we use. Only agreement after applying Φ is needed.
    isLocallyInjective : Type ℓ
    isLocallyInjective = ∀ {x y} (f g : O [ x , y ]) →
      F-hom j f ≡ F-hom j g → F-hom Φ f ≡ F-hom Φ g

  -- Agreement of images ignores multiplicity in the apex.
  module _ (I : Implementation A C) where
    open View I using (O; Φ; j)
    Injectivity : Type ℓ
    Injectivity = (x y : Category.ob O) → j ⟅ x ⟆ ≡ j ⟅ y ⟆ → Φ ⟅ x ⟆ ≡ Φ ⟅ y ⟆
    Functionality : Type ℓ
    Functionality = (x y : Category.ob O) →
      Φ ⟅ x ⟆ ≡ Φ ⟅ y ⟆ → j ⟅ x ⟆ ≡ j ⟅ y ⟆
    isLocallyFunctional : Type ℓ
    isLocallyFunctional = isLocallyInjective (S.converseSpan I)
