{-
  A functorial choice of representations gives totality. Its lifting
  law concerns just those representations, whereas local totality ranges
  over all observable endpoints.
-}
module Towers.Sections where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Categories.Span.Section
open import Cubical.Categories.Span.Section.Properties
open import Cubical.Categories.Span.Section.Bicategory
  using (Hom; present; SectionCat; Sectioned; SectionedSpans; compare; tensor)
  renaming (seq to pair)
open import Cubical.Categories.Span.Section.Equivalence
open import Cubical.Categories.Span.Inverse using (spanMapIso)
open import Cubical.WildCat.Base using (WildCat; WildCatIso; idIso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Span.Map using (SpanCat)
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Displayed
open import Cubical.WildCat.Properties using (composeIso; pairIso)
open import Cubical.WildCat.Bicategory.Homotopy
import Cubical.Categories.Span.Bicategory as Plain
import Cubical.Categories.Span.Section.Bicategory as Sec
open import Towers.Laws
open import Towers.Category
open import Towers.Spans

open Composable
open System
open WildCatIso

module _ {ℓ} where
  private variable
    X Y Z : System {ℓ}

  sectioned : Composable {ℓ}
  sectioned .holds f = SpanSection (canonical f)
  sectioned .onId X =
    push (identitySection (cat X)) (spanMapIso (identityIso X) .inv)
  sectioned .onSeq f g s t = push (composeSection s t)
    (Bridge.comparisonMapIso (realize f) (realize g) .inv)

  totalFromSection : (f : Span X Y) → sectioned .holds f → total .holds f
  totalFromSection f = SpanSection.objects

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

  -- The presenting isomorphism must carry the specialized section to
  -- the displayed one. Comparisons act on the displayed sections.
  record Presentation (X Y : System {ℓ}) (T : Sectioned (cat X) (cat Y))
    : Type (ℓ-suc ℓ) where
    constructor presents
    field
      f : Span X Y
      s : sectioned .holds f
      e : WildCatIso (SpanCat (cat X) (cat Y) ℓ ℓ) (canonical f)
            (Sec.Sectioned.base T)
      respects : PreservesSection s (Sec.Sectioned.choice T) (e .mor)

  closed : Decoration SectionedSpans cat Presentation
  closed .Decoration.one X = presents identity (sectioned .onId X) e
    (recover (identitySection (cat X)) e)
    where
    e = spanMapIso (identityIso X)
  closed .Decoration.seq X Y Z {U} {V}
    (presents f s i p) (presents g t j q) =
    presents (seq f g) (sectioned .onSeq f g s t)
      (composeIso e (pairIso
        (WildBicategory.comp₁ (Plain.Spans ℓ ℓ) (cat X) (cat Y) (cat Z)) i j))
      (Sec.commutes {X = R} {pair U V}
        (SectionCat (cat X) (cat Z) .WildCat._⋆_ {R} {P} {pair U V}
          (compare {X = R} {P} (e .mor) (recover (composeSection s t) e))
          (tensor {X = present s} {U} {present t} {V}
            (compare {X = present s} {U} (i .mor) p)
            (compare {X = present t} {V} (j .mor) q))))
    where
    R = present (sectioned .onSeq f g s t)
    P = pair (present s) (present t)
    e = Bridge.comparisonMapIso (realize f) (realize g)

  SectionedBicategory = decorated SectionedSpans cat closed
  SectionedCategory = homotopyCategory SectionedBicategory

  presentImplementation : (f : Span X Y) (s : sectioned .holds f) →
    WildBicategory.hom SectionedBicategory X Y .WildCat.ob
  presentImplementation {X} {Y} f s = present s , presents f s idIso
    (Sec.commutes {X = present s} {present s}
      (SectionCat (cat X) (cat Y) .WildCat.id {present s}))
