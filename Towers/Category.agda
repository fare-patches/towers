{-
  Systems fix both endpoint policies. A 1-cell is an implementation
  presented by a span isomorphic to its canonical span. This lets path
  pullbacks compose the presentations while seq composes implementations.

  Forgetful allows every span map. Closed specifies how comparisons
  preserve evidence. The ordinary category identifies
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
open import Cubical.WildCat.Bicategory.HomProperty₂
import Cubical.WildCat.Base as W
open import Cubical.WildCat.Properties using (composeIso; pairIso)
open import Cubical.WildCat.Bicategory.Homotopy
import Cubical.HITs.SetQuotients as Q
open import Towers.Structural using (IsSound; sound-id; sound-compose;
  IsFullyFaithful; fully-faithful-id; fully-faithful-compose)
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

  -- Both conditions are propositions, so a comparison has no
  -- additional choices to preserve.
  fullyFaithfulLeg : Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → IsFullyFaithful)
  fullyFaithfulLeg .Decoration.one A = fully-faithful-id {A = A}
  fullyFaithfulLeg .Decoration.seq _ _ _ {U} {L} = fully-faithful-compose U L

  soundLeg : Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → IsSound)
  soundLeg .Decoration.one A = sound-id {A = A}
  soundLeg .Decoration.seq _ _ _ {U} {L} = sound-compose U L

  SoundSpans = decorated (Spans ℓ ℓ) (λ X → X) soundLeg
  SoundSpanCategory = homotopyCategory SoundSpans

  -- Evidence may be data. No proposition or uniqueness hypothesis.
  record Composable : Type (ℓ-suc ℓ) where
    field
      holds : {A B : System {ℓ}} → Span A B → Type ℓ
      onId : (A : System {ℓ}) → holds (identity {X = A})
      onSeq : {A B C : System {ℓ}} (f : Span A B) (g : Span B C) →
        holds f → holds g → holds (seq f g)

  open Composable

  unrestricted : Composable
  unrestricted .holds _ = Unit*
  unrestricted .onId _ = tt*
  unrestricted .onSeq _ _ _ _ = tt*

  _and_ : Composable → Composable → Composable
  (P and R) .holds f = P .holds f × R .holds f
  (P and R) .onId A = P .onId A , R .onId A
  (P and R) .onSeq f g (u , v) (w , z) =
    P .onSeq f g u w , R .onSeq f g v z

  total : Composable
  total .holds f = Properties.SplitTotal (realize f)
  total .onId = Identity.total
  total .onSeq f g = Compose.total-compose (realize f) (realize g)

  locallyTotal : Composable
  locallyTotal .holds f = Lifting.SplitLocallyTotal (realize f)
  locallyTotal .onId = Identity.locallyTotal
  locallyTotal .onSeq f g =
    LiftingComposition.locally-total-compose (realize f) (realize g)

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

  module Forgetful (P : Composable) where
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

  ImplementationBicategory = Forgetful.bicategory unrestricted
  ImplementationCategory = Forgetful.category unrestricted

  -- The base carries proof-relevant comparisons, such as actions on
  -- state marks. Additional propositional obligations lift over them.
  record Closed (B : WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ)
    (base : System {ℓ} → WildBicategory.Obj B) : Type (ℓ-suc (ℓ-suc ℓ)) where
    field
      evidence : (X Y : System {ℓ}) →
        WildBicategory.hom B (base X) (base Y) .W.WildCat.ob → Type (ℓ-suc ℓ)
      operations : Decoration B base evidence
      preserves : HomProperty₂ {r = ℓ} (decorated B base operations)

    bicategory = restrict (decorated B base operations) preserves
    category = homotopyCategory bicategory

  -- The forgetful policy admits every comparison.
  allowAll : (P : Composable) → Closed (Spans ℓ ℓ) cat
  allowAll P .Closed.evidence = Forgetful.Presentation P
  allowAll P .Closed.operations = Forgetful.closed P
  allowAll P .Closed.preserves .HomProperty₂.over _ _ _ = Unit*
  allowAll P .Closed.preserves .HomProperty₂.prop _ _ _ = isPropUnit*
  allowAll P .Closed.preserves .HomProperty₂.ids _ = tt*
  allowAll P .Closed.preserves .HomProperty₂.vertical _ _ _ _ _ = tt*
  allowAll P .Closed.preserves .HomProperty₂.compose₂ _ _ _ _ _ _ = tt*
  allowAll P .Closed.preserves .HomProperty₂.left _ = tt* , tt*
  allowAll P .Closed.preserves .HomProperty₂.right _ = tt* , tt*
  allowAll P .Closed.preserves .HomProperty₂.assoc _ _ _ = tt* , tt*

  ForgetfulTotalLocallyTotalCategory =
    Closed.category (allowAll (total and locallyTotal))
