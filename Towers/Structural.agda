{-
  Read the span from abstract to concrete. Totality concerns the
  abstract leg and surjectivity the concrete leg. Agreement on the
  concrete side determines an abstract meaning under injectivity.
-}
module Towers.Structural where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv; equivCtr)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Cubical.Categories.Functor.Base using (Functor)
open import Cubical.Categories.Functor.Properties
  using (isFullyFaithful→Faithful)
import Cubical.Categories.Span.Relation as R
import Cubical.Categories.Span.Split as L
open import Cubical.Categories.Span.Bicategory using (Spans)
open import Cubical.Modalities.Family
open import Cubical.WildCat.Bicategory.Decorated using (Decoration)
open import Towers.Implementation

module Modal (D : ModalFamily) where
  open R.Totality D public renaming
    ( LeftTotal to Total
    ; RightTotal to Surjective
    ; LocallyLeftTotal to LocallyTotal
    ; LocallyRightTotal to Full
    )

module ModalLaws (D : ModalFamily) where
  open R.TotalityLaws D public renaming
    ( leftTotalId to totalId
    ; leftTotalCompose to totalCompose
    ; rightTotalId to surjectiveId
    ; rightTotalCompose to surjectiveCompose
    ; locallyLeftTotalId to locallyTotalId
    ; locallyLeftTotalCompose to locallyTotalCompose
    ; locallyRightTotalId to fullId
    ; locallyRightTotalCompose to fullCompose
    )

open ModalLaws propTruncFamily public
open ModalLaws identityFamily public renaming
  ( totalId to splitTotalId
  ; totalCompose to splitTotalCompose
  ; surjectiveId to splitSurjectiveId
  ; surjectiveCompose to splitSurjectiveCompose
  ; locallyTotalId to splitLocallyTotalId
  ; locallyTotalCompose to splitLocallyTotalCompose
  ; fullId to splitFullId
  ; fullCompose to splitFullCompose
  )

open R public using () renaming
  ( isLeftTotal to isTotal
  ; isRightTotal to isSurjective
  ; isLocallyLeftTotal to isLocallyTotal
  ; isLocallyRightTotal to isFull
  ; SplitLeftTotal to SplitTotal
  ; SplitRightTotal to SplitSurjective
  ; SplitLocallyLeftTotal to SplitLocallyTotal
  ; SplitLocallyRightTotal to SplitFull
  ; LeftUnique to Injectivity
  ; RightUnique to Functionality
  ; isLocallyLeftUnique to isLocallyInjective
  ; isLocallyRightUnique to isLocallyFunctional
  ; leftUniqueId to injectiveId
  ; rightUniqueId to functionalId
  ; locallyLeftUniqueId to locallyInjectiveId
  ; locallyRightUniqueId to locallyFunctionalId
  ; leftUniqueCompose to injectiveCompose
  ; rightUniqueCompose to functionalCompose
  ; locallyLeftUniqueCompose to locallyInjectiveCompose
  ; locallyRightUniqueCompose to locallyFunctionalCompose
  ; faithfulRightCompose to faithfulCompose
  ; fullyFaithfulRightCompose to fullyFaithfulCompose
  )

module _ {ℓ} where
  private variable
    A C : System {ℓ}

  isFullyFaithful : Implementation A C → Type ℓ
  isFullyFaithful I = Functor.isFullyFaithful (View.j I)

  isFaithful : Implementation A C → Type ℓ
  isFaithful I = Functor.isFaithful (View.j I)

  fullyFaithfulId : isFullyFaithful (idImpl A)
  fullyFaithfulId x y = idEquiv _ .snd

  faithfulId : isFaithful (idImpl A)
  faithfulId _ _ _ _ e = e

  fullyFaithful→splitFull : (I : Implementation A C) → isFullyFaithful I →
    SplitFull I
  fullyFaithful→splitFull I h x y = equivCtr (_ , h x y)

  fullyFaithful→faithful : (I : Implementation A C) →
    isFullyFaithful I → isFaithful I
  fullyFaithful→faithful I h = isFullyFaithful→Faithful {F = View.j I} h

  forgetChoice : (I : Implementation A C) → SplitFull I → isFull I
  forgetChoice I choose x y f = ∣ choose x y f ∣₁

module _ {ℓ} where
  splitTotalDecoration :
    Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → SplitTotal)
  splitTotalDecoration .Decoration.id₁ᴰ A = splitTotalId {A = A}
  splitTotalDecoration .Decoration.comp₁ᴰ _ _ _ {U} {L} =
    splitTotalCompose U L

  splitLocallyTotalDecoration :
    Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → SplitLocallyTotal)
  splitLocallyTotalDecoration = L.choices
