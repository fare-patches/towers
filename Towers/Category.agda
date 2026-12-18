{-
  Assemble the implementation bicategories and their homotopy categories.
  Forgetful comparisons allow every span map. Preserving comparisons
  carry the specified choices along the map.
-}
module Towers.Category where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Sigma
import Cubical.HITs.SetQuotients as SQ
open import Cubical.Categories.Category.Base using (Category)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Bicategory using (Spans; SpanCategory)
open import Cubical.Categories.Span.Map using (idSpanMap; ⋆MapIdL)
import Cubical.Categories.Span.Marked.Equivalence as E
import Cubical.Categories.Span.Split as L
import Cubical.Categories.Span.Marked as M
open import Cubical.WildCat.Base using (WildCatIso; wildiso)
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Decorated
open import Cubical.WildCat.Bicategory.HomProperty₂
import Cubical.WildCat.Base as W
open import Cubical.WildCat.Bicategory.Homotopy
open import Towers.Implementation
open import Towers.Soundness.Properties using (soundDecoration)
open import Towers.Structural.Properties
  using (splitTotalDecoration; splitLocallyTotalDecoration)
open import Towers.Test using (SimpleSystem)
open import Towers.Suffix.Properties using (observableAndCompleteDecoration)
open import Towers.TotalLocallyTotal

open Functor

module _ {ℓ : Level} where
  private variable
    A B C : System {ℓ}

  module Forgetful {P : (X Y : System {ℓ}) → Implementation X Y → Type ℓ}
    (D : Decoration (Spans ℓ ℓ) (λ X → X) P) where
    open Decoration D

    bicategory : WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
    bicategory = decorated (Spans ℓ ℓ) (λ X → X) D

    category : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
    category = homotopyCategory bicategory

    arrow : (f : Implementation A B) → P A B f →
      Category.Hom[_,_] category A B
    arrow f p = SQ.[ f , p ]

    -- The identity span map works in both directions between any two
    -- decorations of the same implementation, even when p and q differ.
    forgetWitnesses : (f : Implementation A B) (p q : P A B f) →
      arrow f p ≡ arrow f q
    forgetWitnesses f p q = SQ.eq/ _ _ (wildiso i i law law)
      where
      i = idSpanMap f
      law = ⋆MapIdL i

    arrowId : (A : System {ℓ}) →
      arrow (idImpl A) (id₁ᴰ A) ≡ Category.id category {A}
    arrowId A = refl

    arrowSeq : (f : Implementation A B) (g : Implementation B C)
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

  SoundBicategory :
    WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
  SoundBicategory =
    Forgetful.bicategory soundDecoration

  SoundCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  SoundCategory =
    homotopyCategory SoundBicategory

  ForgetfulObservableAndCompleteBicategory :
    WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
  ForgetfulObservableAndCompleteBicategory =
    decorated (Spans ℓ ℓ) SimpleSystem.base observableAndCompleteDecoration

  ForgetfulObservableAndCompleteCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  ForgetfulObservableAndCompleteCategory =
    homotopyCategory ForgetfulObservableAndCompleteBicategory

  ForgetfulTotalLocallyTotalBicategory :
    WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
  ForgetfulTotalLocallyTotalBicategory =
    Forgetful.bicategory (splitTotalDecoration ×ᴰ splitLocallyTotalDecoration)

  ForgetfulTotalLocallyTotalCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  ForgetfulTotalLocallyTotalCategory =
    homotopyCategory ForgetfulTotalLocallyTotalBicategory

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
    restrict (decorated M.MarkedSpans (λ X → X) presentationDecoration)
      preserving

  PreservingTotalLocallyTotalCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  PreservingTotalLocallyTotalCategory =
    homotopyCategory PreservingTotalLocallyTotalBicategory

  open Presentation using (choice)

  module _ {X Y : System {ℓ}} (F G : Presented X Y) where
    private
      Cells = WildBicategory.hom PreservingTotalLocallyTotalBicategory
        X Y W.[ F , G ]
      Keeps = E.PreservesChoice (choice (F .snd)) (choice (G .snd))

    -- Changing the description of the state action leaves the span
    -- map and its proof of preservation of selected transitions intact.
    comparisons : Cells ≃
      (Σ[ p ∈ Σ _ Keeps ]
        L.preservesLifts (underlying F) (underlying G) (p .fst))
    comparisons = Σ-cong-equiv-fst
      {B = λ p → L.preservesLifts (underlying F) (underlying G) (p .fst)}
      (E.markedMapEquiv (choice (F .snd)) (choice (G .snd)))

    representatives : (u : Cells) → Keeps (u .fst .fst)
    representatives u = comparisons .fst u .fst .snd
