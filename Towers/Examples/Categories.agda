{-
  Suppose two loaders choose different machine states for the same
  program state. Should replacing one loader with the other count
  as changing the implementation? What if they choose different
  machine runs between the same states?

  TotalLocallyTotalCategory forgets both choices.
  PreservingLocallyTotalCategory requires comparisons to preserve
  the chosen runs between fixed endpoints. In
  PreservingTotalLocallyTotalCategory they must also preserve
  the chosen states. In each case we identify implementations
  related by invertible comparisons.

  Choosing a run for each request imposes no requirement that
  the choice for a sequence agree with the individual choices.
-}
module Towers.Examples.Categories where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.HITs.SetQuotients as SQ
open import Cubical.Categories.Category.Base using (Category)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Bicategory using (Spans; SpanCategory)
open import Cubical.Categories.Span.Map using (idSpanMap; ⋆MapIdL)
open import Cubical.WildCat.Base using (WildCatIso; wildiso)
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Decorated
open import Cubical.WildCat.Bicategory.Homotopy
open import Towers.Straight.Base

import Cubical.Categories.Span.Split as L
open import Cubical.Categories.Span.Choices using (SpansWithChoices)
open import Towers.Interpretability.Properties using (interpretabilityDecoration)
open import Cubical.Categories.Span.Relation using (SplitLeftTotal; module TotalityLaws)
open import Cubical.Modalities.Family using (identityFamily)
open import Towers.Test using (SimpleComputation)
open import Towers.Straight.Composition using (observableCompose)
open import Towers.Straight.Observability using (Observability)
open import Towers.Straight.Realizability using (StrongRealizability; stronglyRealizableId; stronglyRealizableCompose)
open import Towers.Return using (returnableId)

open Functor

module _ {ℓ : Level} where
  private variable
    A B C : Computation {ℓ}

  module Forgetful {P : (X Y : Computation {ℓ}) → StraightImplementation X Y → Type ℓ}
    (D : Decoration (Spans ℓ ℓ) (λ X → X) P) where
    open Decoration D

    bicategory : WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
    bicategory = decorated (Spans ℓ ℓ) (λ X → X) D

    category : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
    category = homotopyCategory bicategory

    arrow : (f : StraightImplementation A B) → P A B f →
      Category.Hom[_,_] category A B
    arrow f p = SQ.[ f , p ]

    -- The identity span map works in both directions between any two
    -- decorations of the same implementation, even when p and q differ.
    forgetWitnesses : (f : StraightImplementation A B) (p q : P A B f) →
      arrow f p ≡ arrow f q
    forgetWitnesses f p q = SQ.eq/ _ _ (wildiso i i law law)
      where
      i = idSpanMap f
      law = ⋆MapIdL i

    arrowId : (A : Computation {ℓ}) →
      arrow (idImpl A) (id₁ᴰ A) ≡ Category.id category {A}
    arrowId A = refl

    arrowSeq : (f : StraightImplementation A B) (g : StraightImplementation B C)
                (p : P A B f) (q : P B C g) →
      arrow (f I⋆ g) (comp₁ᴰ A B C {f} {g} p q) ≡
      Category._⋆_ category (arrow f p) (arrow g q)
    arrowSeq f g p q = refl

    forgetToSpans : Functor category (SpanCategory ℓ ℓ)
    forgetToSpans .F-ob = (λ X → X)
    forgetToSpans .F-hom = SQ.rec SQ.squash/ (λ t → SQ.[ t .fst ])
      (λ t u e → SQ.eq/ _ _ (wildiso (WildCatIso.mor e) (WildCatIso.inv e)
        (WildCatIso.sec e) (WildCatIso.ret e)))
    forgetToSpans .F-id = refl
    forgetToSpans .F-seq = SQ.elimProp2 (λ _ _ → SQ.squash/ _ _) (λ _ _ → refl)

module _ {ℓ : Level} where
  -- Interpretability is a proposition. Forgetful and preserving comparisons
  -- therefore coincide on interpretable implementations.
  InterpretableBicategory :
    WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
  InterpretableBicategory =
    Forgetful.bicategory interpretabilityDecoration

  InterpretableCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  InterpretableCategory =
    homotopyCategory InterpretableBicategory

  private
    open SimpleComputation

    ObservabilityAndStrongRealizability : (A C : SimpleComputation {ℓ}) →
      StraightImplementation (base A) (base C) → Type ℓ
    ObservabilityAndStrongRealizability A C I =
      Observability I (simple C) × StrongRealizability I (simple A) (simple C)

    observableAndStronglyRealizableDecoration :
      Decoration (Spans ℓ ℓ) base ObservabilityAndStrongRealizability
    observableAndStronglyRealizableDecoration .Decoration.id₁ᴰ A =
      returnableId (base A) (simple A) (idSimple A) ,
      stronglyRealizableId (base A) (simple A)

    -- Strong realizability below lifts the simple suffix requested by the upper
    -- layer. Closure lets us append that lift to the lower recovery.
    observableAndStronglyRealizableDecoration .Decoration.comp₁ᴰ A M C {U} {L}
      (ou , cu) (ol , cl) =
      observableCompose U L {simple M} {simple M}
        {simple C} {simple C} {simple C} (λ _ s → s) (composeSimple C) ou ol cl ,
      stronglyRealizableCompose U L {simple A} {simple M} {simple M}
        {simple C} (λ _ s → s) cu cl

  -- Comparisons may ignore the chosen recoveries and lifts.
  ObservableAndStronglyRealizableBicategory :
    WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
  ObservableAndStronglyRealizableBicategory =
    decorated (Spans ℓ ℓ) SimpleComputation.base observableAndStronglyRealizableDecoration

  ObservableAndStronglyRealizableCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  ObservableAndStronglyRealizableCategory =
    homotopyCategory ObservableAndStronglyRealizableBicategory

  private
    open TotalityLaws identityFamily
    -- Choose a representative for each abstract state. Only this
    -- example combines these choices with the library's chosen lifts.
    representatives : Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → SplitLeftTotal)
    representatives .Decoration.id₁ᴰ A = leftTotalId {A = A}
    representatives .Decoration.comp₁ᴰ _ _ _ {U} {L} = leftTotalCompose U L

  TotalLocallyTotalBicategory :
    WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
  TotalLocallyTotalBicategory =
    Forgetful.bicategory (representatives ×ᴰ L.liftsDecoration)

  TotalLocallyTotalCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  TotalLocallyTotalCategory =
    homotopyCategory TotalLocallyTotalBicategory

  PreservingLocallyTotalBicategory :
    WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
  PreservingLocallyTotalBicategory =
    L.SplitSpans {ℓ} {ℓ}

  PreservingLocallyTotalCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  PreservingLocallyTotalCategory =
    homotopyCategory PreservingLocallyTotalBicategory

  PreservingTotalLocallyTotalBicategory :
    WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
  PreservingTotalLocallyTotalBicategory =
    SpansWithChoices {ℓ} {ℓ}

  PreservingTotalLocallyTotalCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  PreservingTotalLocallyTotalCategory =
    homotopyCategory PreservingTotalLocallyTotalBicategory
