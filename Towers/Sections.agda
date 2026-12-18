{-
  A functorial choice of representations gives totality. Its lifting
  law concerns just those representations, whereas cofullness ranges
  over all observable endpoints.
-}
module Towers.Sections where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Categories.Span.Section
open import Cubical.Categories.Span.Section.Properties
open import Cubical.Categories.Span.Section.Bicategory
  using (Hom; present; SectionCat) renaming (seq to pair)
open import Cubical.Categories.Span.Section.Equivalence
open import Cubical.Categories.Span.Inverse using (spanMapIso)
open import Cubical.WildCat.Base using (WildCat; WildCatIso)
open import Towers.Laws
open import Towers.Category
open import Towers.Spans

open Closed
open System
open WildCatIso

module _ {ℓ} where
  private variable
    X Y Z : System {ℓ}

  sectioned : Closed {ℓ}
  sectioned .holds f = Section (canonical f)
  sectioned .onId X =
    push (identitySection (cat X)) (spanMapIso (identityIso X) .inv)
  sectioned .onSeq f g s t = push (composeSection s t)
    (Bridge.comparisonMapIso (realize f) (realize g) .inv)

  totalFromSection : (f : Span X Y) → sectioned .holds f → total .holds f
  totalFromSection f = Section.objects

  -- The forward comparison recovers the section used before
  -- normalization of the middle observation witness.
  comparison : (f : Span X Y) (g : Span Y Z)
    (s : sectioned .holds f) (t : sectioned .holds g) →
    Hom (present (sectioned .onSeq f g s t)) (present (composeSection s t))
  comparison f g s t =
    invEq (comparisons (present (sectioned .onSeq f g s t))
                       (present (composeSection s t)))
      (e .mor , recover (composeSection s t) e)
    where
    e = Bridge.comparisonMapIso (realize f) (realize g)

  -- Target the actual bicategorical composite, whose marks are pairs.
  pairedComparison : (f : Span X Y) (g : Span Y Z)
    (s : sectioned .holds f) (t : sectioned .holds g) →
    Hom (present (sectioned .onSeq f g s t)) (pair (present s) (present t))
  pairedComparison {X} {Y} {Z} f g s t =
    SectionCat (cat X) (cat Z) .WildCat._⋆_
      {present (sectioned .onSeq f g s t)} {present (composeSection s t)}
      {pair (present s) (present t)}
      (comparison f g s t) (canonicalComposite s t .inv)
