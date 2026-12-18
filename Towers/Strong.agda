{-
  Strong completeness chooses representatives and lifts between all
  observable endpoints. These choices are independent. A comparison
  acts on state marks and preserves selected arrows.
-}
module Towers.Strong where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
import Cubical.Categories.Span.Marked as M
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
      states : total .holds (split .fst)
      unique : M.Unique T
      pick : ∀ a → T .Mark
        (split .snd .snd .mor .fst .map ⟅ states a .fst ⟆)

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
    f = p .split .fst
    g = q .split .fst
    module D = Bridge (realize f) (realize g)
    i = p .split .snd .snd .mor .fst .map
    j = q .split .snd .snd .mor .fst .map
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

  strong : Closed M.MarkedSpans cat
  strong .Closed.evidence = Presentation
  strong .Closed.operations = operations
  strong .Closed.preserves = preserving

  StronglyCompleteBicategory = Closed.bicategory strong
  StronglyCompleteCategory = Closed.category strong

  present : (f : Span X Y) → (total and cofull) .holds f → Arrow X Y
  present f (s , l) = M.graph (canonical f) s ,
    presents l (f , l , idIso) s (M.uniqueGraph (canonical f) s)
      (λ a → a , refl)

  -- Every comparison carries the chosen object, including its proof
  -- of meaning, to the target choice in the same fiber.
  representatives : {X Y : System {ℓ}} (F G : Arrow X Y)
    (u : WildBicategory.hom StronglyCompleteBicategory X Y W.[ F , G ])
    (a : Category.ob (cat X)) →
    let m = u .fst .fst
        x = F .snd .states a
        y = G .snd .states a
        i = F .snd .split .snd .snd .mor .fst
        j = G .snd .split .snd .snd .mor .fst
        L = G .fst .base .S.Span.left
    in _≡_ {A = Σ[ z ∈ Category.ob (G .fst .base .S.Span.apex) ] L ⟅ z ⟆ ≡ a}
      (m .map ⟅ i .map ⟅ x .fst ⟆ ⟆ ,
        (λ r → m .leg₁ r ⟅ i .map ⟅ x .fst ⟆ ⟆) ∙
        (λ r → i .leg₁ r ⟅ x .fst ⟆) ∙ x .snd)
      (j .map ⟅ y .fst ⟆ , (λ r → j .leg₁ r ⟅ y .fst ⟆) ∙ y .snd)
  representatives F G u a r = path r .fst , path r .snd .snd
    where
    m = u .fst .fst
    x = F .snd .states a
    y = G .snd .states a
    i = F .snd .split .snd .snd .mor .fst
    j = G .snd .split .snd .snd .mor .fst
    path = G .snd .unique a
      (_ , u .fst .snd _ (F .snd .pick a) ,
        (λ r → m .leg₁ r ⟅ i .map ⟅ x .fst ⟆ ⟆) ∙
        (λ r → i .leg₁ r ⟅ x .fst ⟆) ∙ x .snd)
      (_ , G .snd .pick a , (λ r → j .leg₁ r ⟅ y .fst ⟆) ∙ y .snd)
