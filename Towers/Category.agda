{-
  Systems fix both endpoint policies. A 1-cell is an implementation
  presented by a span isomorphic to its canonical span. This lets path
  pullbacks compose the presentations while seq composes implementations.

  Comparisons are maps between presenting spans. They need not preserve
  chosen witnesses of extra properties. The ordinary category identifies
  presentations related by invertible comparisons.
-}
module Towers.Category where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Categories.Category.Base using (Category)
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Cubical.Categories.Span.Map using (SpanCat)
open import Cubical.Categories.Span.Properties using (SpanIso; spanIso)
open import Cubical.Categories.Span.Inverse using (spanMapIso)
open import Cubical.Categories.Span.Bicategory using (Spans; SpanCategory)
open import Cubical.WildCat.Base using (WildCatIso; wildiso; idIso)
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Displayed
open import Cubical.WildCat.Bicategory.Homotopy
import Cubical.HITs.SetQuotients as Q
open import Towers.Laws
open import Towers.Spans
open import Towers.Identity
open import Towers.Lifting
open import Towers.Climbing

open System
open Functor

module _ {ℓ : Level} where
  private variable
    A B C : System {ℓ}

  -- Evidence may be data. No proposition or uniqueness hypothesis.
  record Closed : Type (ℓ-suc ℓ) where
    field
      holds : {A B : System {ℓ}} → Span A B → Type ℓ
      onId : (A : System {ℓ}) → holds (identity {X = A})
      onSeq : {A B C : System {ℓ}} (f : Span A B) (g : Span B C) →
        holds f → holds g → holds (seq f g)

  open Closed

  unrestricted : Closed
  unrestricted .holds _ = Unit*
  unrestricted .onId _ = tt*
  unrestricted .onSeq _ _ _ _ = tt*

  _and_ : Closed → Closed → Closed
  (P and R) .holds f = P .holds f × R .holds f
  (P and R) .onId A = P .onId A , R .onId A
  (P and R) .onSeq f g (u , v) (w , z) =
    P .onSeq f g u w , R .onSeq f g v z

  total : Closed
  total .holds f = Lifting.IsTotal (realize f)
  total .onId = Identity.total
  total .onSeq f g = Compose.total-compose (realize f) (realize g)

  cofull : Closed
  cofull .holds f = Lifting.IsCofull (realize f)
  cofull .onId = Identity.cofull
  cofull .onSeq f g = LiftingComposition.cofull-compose (realize f) (realize g)

  canonical : Span A B → S.Span (cat A) (cat B) ℓ ℓ
  canonical f = asSpan (realize f)

  identityIso : (A : System {ℓ}) →
    SpanIso (canonical (identity {X = A})) (S.idSpan (cat A))
  identityIso A = spanIso (S.Span.right (canonical (identity {X = A}))) insert
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))
    where
    insert : Functor (cat A) (S.Span.apex (canonical (identity {X = A})))
    insert .F-ob x = x , tt*
    insert .F-hom f = f
    insert .F-id = refl
    insert .F-seq _ _ = refl

  module With (P : Closed) where
    Presentation : (A B : System {ℓ}) → S.Span (cat A) (cat B) ℓ ℓ →
      Type (ℓ-suc ℓ)
    Presentation A B T = Σ[ f ∈ Span A B ] P .holds f ×
      WildCatIso (SpanCat (cat A) (cat B) ℓ ℓ) (canonical f) T

    closed : Decoration (Spans ℓ ℓ) cat Presentation
    closed .Decoration.one A = identity , P .onId A , spanMapIso (identityIso A)
    closed .Decoration.seq A B C (f , p , i) (g , q , j) =
      seq f g , P .onSeq f g p q ,
      composeIso (Bridge.comparisonMapIso (realize f) (realize g))
        (pairIso (WildBicategory.comp₁ (Spans ℓ ℓ) (cat A) (cat B) (cat C)) i j)

    bicategory : WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
    bicategory = decorated (Spans ℓ ℓ) cat closed

    category : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
    category = homotopyCategory bicategory

    arrow : (f : Span A B) → P .holds f → Category.Hom[_,_] category A B
    arrow f p = Q.[ canonical f , f , p , idIso ]

    -- Every presentation denotes its underlying implementation.
    represents : {T : S.Span (cat A) (cat B) ℓ ℓ} (w : Presentation A B T) →
      arrow (w .fst) (w .snd .fst) ≡ Q.[ T , w ]
    represents (f , p , e) = Q.eq/ _ _
      (wildiso (WildCatIso.mor e) (WildCatIso.inv e)
               (WildCatIso.sec e) (WildCatIso.ret e))

    arrow-id : (A : System {ℓ}) →
      arrow identity (P .onId A) ≡ Category.id category {A}
    arrow-id A = represents (Decoration.one closed A)

    arrow-seq : (f : Span A B) (g : Span B C)
                (p : P .holds f) (q : P .holds g) →
      arrow (seq f g) (P .onSeq f g p q) ≡
      Category._⋆_ category (arrow f p) (arrow g q)
    arrow-seq {A} {B} {C} f g p q =
      represents (Decoration.seq closed A B C (f , p , idIso) (g , q , idIso))

    -- Forget the policies, implementation and extra evidence. An
    -- invertible comparison still identifies the two presenting spans.
    forgetToSpans : Functor category (SpanCategory ℓ ℓ)
    forgetToSpans .F-ob = cat
    forgetToSpans .F-hom = Q.rec Q.squash/ (λ t → Q.[ t .fst ])
      (λ t u e → Q.eq/ _ _ (wildiso (WildCatIso.mor e) (WildCatIso.inv e)
        (WildCatIso.sec e) (WildCatIso.ret e)))
    forgetToSpans .F-id = refl
    forgetToSpans .F-seq = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ _ _ → refl)

  ImplementationBicategory = With.bicategory unrestricted
  ImplementationCategory = With.category unrestricted
  StronglyCompleteCategory = With.category (total and cofull)
