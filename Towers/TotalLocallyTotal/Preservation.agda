{-
  Combine chosen representatives with lifts of morphisms. Comparisons
  act on the marks and preserve the chosen lifts.
-}
module Towers.TotalLocallyTotal.Preservation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
import Cubical.Categories.Span.Marked as M
import Cubical.Categories.Span.Marked.Equivalence as E
import Cubical.Categories.Span.Split as L
open import Cubical.WildCat.Bicategory.Decorated
open import Cubical.WildCat.Bicategory.HomProperty₂
open import Towers.Implementation
open import Towers.Structural.Properties using (splitTotalId; splitTotalCompose)
open import Towers.TotalLocallyTotal.Base

open M.Marked
open Functor

module _ {ℓ} where
  open Presentation
  open E.Choice

  presentationDecoration :
    Decoration (M.MarkedSpans {ℓ} {ℓ}) (λ X → X) Presentation
  presentationDecoration .Decoration.id₁ᴰ X =
    presents (L.choices .Decoration.id₁ᴰ X)
      (E.choice (splitTotalId {A = X}) (λ _ → tt*) (M.uniqueId X))
  presentationDecoration .Decoration.comp₁ᴰ X Y Z {U} {V} p q =
    presents (L.choices .Decoration.comp₁ᴰ X Y Z
      {U .unmarked} {V .unmarked} (p .lifts) (q .lifts))
      (E.choice (splitTotalCompose (U .unmarked) (V .unmarked)
        (s .rep) (t .rep))
        (λ a → s .pick a ,
          t .pick (S.Span.right (U .unmarked) ⟅ s .rep a .fst ⟆))
        (M.uniqueCompose U V (s .unique) (t .unique)))
    where
    s = p .choice
    t = q .choice

  private module R = HomProperty₂ (L.preserving {ℓ} {ℓ})

  preserving : HomProperty₂ {r = ℓ}
    (decorated M.MarkedSpans (λ X → X) presentationDecoration)
  preserving .HomProperty₂.over F G m =
    R.over (underlying F) (underlying G) (m .fst)
  preserving .HomProperty₂.isPropOver F G m =
    R.isPropOver (underlying F) (underlying G) (m .fst)
  preserving .HomProperty₂.id₂ᴰ F = R.id₂ᴰ (underlying F)
  preserving .HomProperty₂.verticalᴰ F G K {u} {v} =
    R.verticalᴰ (underlying F) (underlying G) (underlying K) {u .fst} {v .fst}
  preserving .HomProperty₂.horizontalᴰ F F' G G' {u} {v} =
    R.horizontalᴰ (underlying F) (underlying F') (underlying G) (underlying G')
      {u .fst} {v .fst}
  preserving .HomProperty₂.unitorLᴰ F = R.unitorLᴰ (underlying F)
  preserving .HomProperty₂.unitorRᴰ F = R.unitorRᴰ (underlying F)
  preserving .HomProperty₂.associatorᴰ F G K =
    R.associatorᴰ (underlying F) (underlying G) (underlying K)
