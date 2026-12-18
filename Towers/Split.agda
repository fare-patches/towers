{-
  Locally total implementations with comparisons preserving the chosen effects.
  The comparison between specialized composition and the path pullback
  preserves these choices in both directions.
-}
module Towers.Split where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category.Base using (Category)
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Cubical.Categories.Span.Properties using (SpanIso)
open import Cubical.Categories.Span.Split
open import Cubical.WildCat.Base using (WildCatIso; WildCat)
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Displayed
open import Cubical.WildCat.Properties using (composeIso; pairIso)
open import Cubical.WildCat.Bicategory.Homotopy
open import Towers.Spans
open import Towers.Laws
open import Towers.Category

open System
open Functor
open Composable

module _ {ℓ} where
  private
    B = SplitSpans {ℓ} {ℓ}
    open WildBicategory B
    H = λ (X Y : System {ℓ}) → hom (cat X) (cat Y)
    variable
      X Y Z : System {ℓ}

  chosen : (f : Span X Y) → locallyTotal .holds f → WildCat.ob (H X Y)
  chosen f p = canonical f , p

  module Composition (f : Span X Y) (g : Span Y Z)
    (p : locallyTotal .holds f) (q : locallyTotal .holds g) where
    open Bridge (realize f) (realize g)
      hiding (locallyTotal; comparison; module H; module B)
    private
      specialized = chosen (seq f g) (locallyTotal .onSeq f g p q)
      general : WildCat.ob (H X Z)
      general = S.composeSpan (canonical f) (canonical g) , Generic.lifts₁ p q
      open Selection general

    -- The two projections determine a matching arrow. Its upper
    -- component is forced by the lower one and the matching path.
    comparison : WildCatIso (H X Z) specialized general
    comparison = splitIso specialized general comparisonIso
      (λ x y h s → sym (Iso.sec (effects x y)
        (Generic.lifts₁ p q (point x) (point y) (D.Φ .F-hom h) .fst))
        ∙ cong (embed .F-hom {x} {y}) s)
      (λ x y h s → cong (λ k → k .fst .snd)
        (subst (λ K → Selected (K ⟅ x ⟆) (K ⟅ y ⟆) (K .F-hom h))
          (sym (comparisonIso .SpanIso.section)) s))

  Presentation : (X Y : System {ℓ}) → WildCat.ob (H X Y) → Type (ℓ-suc ℓ)
  Presentation X Y T = Σ[ f ∈ Span X Y ] Σ[ p ∈ locallyTotal .holds f ]
    WildCatIso (H X Y) (chosen f p) T

  closed : Decoration B cat Presentation
  closed .Decoration.one X = identity , locallyTotal .onId X ,
    splitIso (chosen (identity {X = X}) (locallyTotal .onId X)) (unit (cat X))
      (identityIso X) (λ _ _ _ _ → refl) (λ _ _ _ _ → refl)
  closed .Decoration.seq X Y Z (f , p , i) (g , q , j) =
    seq f g , locallyTotal .onSeq f g p q ,
    composeIso (Composition.comparison f g p q)
      (pairIso (comp₁ (cat X) (cat Y) (cat Z)) i j)

  LocallyTotalBicategory : WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
  LocallyTotalBicategory = decorated B cat closed

  LocallyTotalCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  LocallyTotalCategory = homotopyCategory LocallyTotalBicategory
