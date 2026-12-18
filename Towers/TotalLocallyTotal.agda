{-
  Choose representatives for all states and lifts between all
  observable endpoints. These choices are independent. A comparison
  acts on state marks and preserves selected arrows.
-}
module Towers.TotalLocallyTotal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
import Cubical.Categories.Span.Marked as M
import Cubical.Categories.Span.Marked.Equivalence as E
import Cubical.Categories.Span.Split as L
open import Cubical.Categories.Span.Map using (SpanMap)
open import Cubical.WildCat.Base using (WildCatIso; idIso)
open import Cubical.WildCat.Bicategory using (WildBicategory)
import Cubical.WildCat.Base as W
open import Cubical.WildCat.Bicategory.Displayed
open import Cubical.WildCat.Bicategory.HomProperty₂
open import Towers.Laws
open import Towers.Category
open import Towers.Spans
import Towers.Split as Split

open System
open Composable
open M.Marked
open Functor
open WildCatIso
open SpanMap

module _ {ℓ} where
  private variable
    X Y Z : System {ℓ}

  record Presentation (X Y : System {ℓ}) (T : M.Marked (cat X) (cat Y))
    : Type (ℓ-suc ℓ) where
    constructor presents
    field
      lifts : L.Chosen (cat X) (cat Y) (T .base)
      split : Split.Presentation X Y (T .base , lifts)

    realized = split .fst
    presenting = split .snd .snd
    forward = presenting .mor .fst

    field
      states : total .holds realized
      unique : M.Unique T
      pick : ∀ a → T .Mark (forward .map ⟅ states a .fst ⟆)

    choice : E.Choice T
    choice = E.choice
      (λ a → forward .map ⟅ states a .fst ⟆ ,
        (λ i → forward .leg₁ i ⟅ states a .fst ⟆) ∙ states a .snd)
      pick unique

  open Presentation

  operations : Decoration M.MarkedSpans cat Presentation
  operations .Decoration.one X = presents (L.choices .Decoration.one (cat X))
    (Split.closed .Decoration.one X) (total .onId X)
    (M.uniqueOne (cat X)) (λ _ → tt*)
  operations .Decoration.seq X Y Z {U} {V} p q =
    presents (L.choices .Decoration.seq (cat X) (cat Y) (cat Z)
      {U .base} {V .base} (p .lifts) (q .lifts))
      (Split.closed .Decoration.seq X Y Z
        {U .base , p .lifts} {V .base , q .lifts} (p .split) (q .split))
      (total .onSeq f g (p .states) (q .states))
      (M.uniqueSeq U V (p .unique) (q .unique)) marks
    where
    f = realized p
    g = realized q
    module D = Bridge (realize f) (realize g)
    i = forward p .map
    j = forward q .map
    F : D.P.Obj → Type ℓ
    F ((x , y) , _) = U .Mark (i ⟅ x ⟆) × V .Mark (j ⟅ y ⟆)
    marks = λ a → subst F
      (sym (Iso.sec D.objects
        (D.Generic.covers₁ (p .states) (q .states) a .fst)))
      (p .pick a , q .pick (S.Span.right (canonical f) ⟅ p .states a .fst ⟆))

  private
    Arrow = λ (X Y : System {ℓ}) →
      Σ (M.Marked (cat X) (cat Y)) (Presentation X Y)

    underlying : Arrow X Y →
      Σ (S.Span (cat X) (cat Y) ℓ ℓ) (L.Chosen (cat X) (cat Y))
    underlying (T , p) = T .base , p .lifts

    module R = HomProperty₂ (L.preserving {ℓ} {ℓ})

  preserving : HomProperty₂ {r = ℓ} (decorated M.MarkedSpans cat operations)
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

  both : Closed M.MarkedSpans cat
  both .Closed.evidence = Presentation
  both .Closed.operations = operations
  both .Closed.preserves = preserving

  TotalLocallyTotalBicategory = Closed.bicategory both
  TotalLocallyTotalCategory = Closed.category both

  present : (f : Span X Y) → (total and locallyTotal) .holds f → Arrow X Y
  present f (s , l) = M.graph (canonical f) s ,
    presents l (f , l , idIso) s (M.uniqueGraph (canonical f) s)
      (λ a → a , refl)

  module _ {X Y : System {ℓ}} (F G : Arrow X Y) where
    private
      Cells = WildBicategory.hom TotalLocallyTotalBicategory X Y W.[ F , G ]
      Keeps = E.PreservesChoice (choice (F .snd)) (choice (G .snd))

    -- Changing the description of the state action leaves the span
    -- map and its proof of preservation of selected arrows intact.
    comparisons : Cells ≃
      (Σ[ p ∈ Σ _ Keeps ] L.Preserves (underlying F) (underlying G) (p .fst))
    comparisons = Σ-cong-equiv-fst
      {B = λ p → L.Preserves (underlying F) (underlying G) (p .fst)}
      (E.comparisons (choice (F .snd)) (choice (G .snd)))

    representatives : (u : Cells) → Keeps (u .fst .fst)
    representatives u = comparisons .fst u .fst .snd
