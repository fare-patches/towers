{-
  Choose representatives for all states and lifts between all
  observable endpoints. These choices are independent. A comparison
  acts on state marks and preserves selected transitions.
-}
module Towers.TotalLocallyTotal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
import Cubical.Categories.Span.Marked as M
import Cubical.Categories.Span.Marked.Equivalence as E
import Cubical.Categories.Span.Split as L
open import Cubical.WildCat.Bicategory using (WildBicategory)
import Cubical.WildCat.Base as W
open import Cubical.WildCat.Bicategory.Displayed
open import Cubical.WildCat.Bicategory.HomProperty₂
open import Towers.Implementation
open import Towers.Category

open Composable
open M.Marked
open Functor

module _ {ℓ} where
  private variable
    X Y Z : System {ℓ}

  record Presentation (X Y : System {ℓ}) (T : M.Marked X Y) : Type ℓ where
    constructor presents
    field
      lifts : L.Chosen X Y (T .base)
      choice : E.Choice T

  open Presentation
  open E.Choice

  operations : Decoration M.MarkedSpans (λ X → X) Presentation
  operations .Decoration.one X = presents (L.choices .Decoration.one X)
    (E.choice (total .onId X) (λ _ → tt*) (M.uniqueOne X))
  operations .Decoration.seq X Y Z {U} {V} p q =
    presents (L.choices .Decoration.seq X Y Z
      {U .base} {V .base} (p .lifts) (q .lifts))
      (E.choice (total .onSeq (U .base) (V .base) (s .rep) (t .rep))
        (λ a → s .pick a , t .pick (S.Span.right (U .base) ⟅ s .rep a .fst ⟆))
        (M.uniqueSeq U V (s .unique) (t .unique)))
    where
    s = p .choice
    t = q .choice

  private
    Arrow = λ (X Y : System {ℓ}) →
      Σ (M.Marked X Y) (Presentation X Y)

    underlying : Arrow X Y →
      Σ (Implementation X Y) (L.Chosen X Y)
    underlying (T , p) = T .base , p .lifts

    module R = HomProperty₂ (L.preserving {ℓ} {ℓ})

  preserving : HomProperty₂ {r = ℓ}
    (decorated M.MarkedSpans (λ X → X) operations)
  preserving .HomProperty₂.over F G m =
    R.over (underlying F) (underlying G) (m .fst)
  preserving .HomProperty₂.prop F G m =
    R.prop (underlying F) (underlying G) (m .fst)
  preserving .HomProperty₂.ids F = R.ids (underlying F)
  preserving .HomProperty₂.vertical F G K {u} {v} =
    R.vertical (underlying F) (underlying G) (underlying K) {u .fst} {v .fst}
  preserving .HomProperty₂.compose₂ F F' G G' {u} {v} =
    R.compose₂ (underlying F) (underlying F') (underlying G) (underlying G')
      {u .fst} {v .fst}
  preserving .HomProperty₂.left F = R.left (underlying F)
  preserving .HomProperty₂.right F = R.right (underlying F)
  preserving .HomProperty₂.assoc F G K =
    R.assoc (underlying F) (underlying G) (underlying K)

  both : Closed M.MarkedSpans (λ X → X)
  both .Closed.evidence = Presentation
  both .Closed.operations = operations
  both .Closed.preserves = preserving

  TotalLocallyTotalBicategory = Closed.bicategory both
  TotalLocallyTotalCategory = Closed.category both

  present : (f : Implementation X Y) →
    (total and locallyTotal) .holds f → Arrow X Y
  present f (s , l) = M.graph f s ,
    presents l (E.choice s (λ a → a , refl) (M.uniqueGraph f s))

  module _ {X Y : System {ℓ}} (F G : Arrow X Y) where
    private
      Cells = WildBicategory.hom TotalLocallyTotalBicategory X Y W.[ F , G ]
      Keeps = E.PreservesChoice (choice (F .snd)) (choice (G .snd))

    -- Changing the description of the state action leaves the span
    -- map and its proof of preservation of selected transitions intact.
    comparisons : Cells ≃
      (Σ[ p ∈ Σ _ Keeps ] L.Preserves (underlying F) (underlying G) (p .fst))
    comparisons = Σ-cong-equiv-fst
      {B = λ p → L.Preserves (underlying F) (underlying G) (p .fst)}
      (E.comparisons (choice (F .snd)) (choice (G .snd)))

    representatives : (u : Cells) → Keeps (u .fst .fst)
    representatives u = comparisons .fst u .fst .snd
