{-
  Forgetful allows every span map. Closed specifies how comparisons
  preserve evidence. The ordinary category identifies implementations
  related by invertible comparisons.
-}
module Towers.Category where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Categories.Category.Base using (Category)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Bicategory using (Spans; SpanCategory)
open import Cubical.WildCat.Base using (WildCatIso; wildiso)
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Displayed
open import Cubical.WildCat.Bicategory.HomProperty₂
import Cubical.WildCat.Base as W
open import Cubical.WildCat.Bicategory.Homotopy
import Cubical.HITs.SetQuotients as Q
open import Towers.Soundness using (IsSound; sound-id; sound-compose)
open import Towers.Structural using
  (IsFullyFaithful; fully-faithful-id; fully-faithful-compose)
open import Towers.Implementation
open import Towers.Structural using (SplitTotal; SplitLocallyTotal;
  split-total-id; split-locally-total-id; split-total-compose;
  split-locally-total-compose)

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
      holds : {A B : System {ℓ}} → Implementation A B → Type ℓ
      onId : (A : System {ℓ}) → holds (IdImpl A)
      onSeq : {A B C : System {ℓ}}
        (f : Implementation A B) (g : Implementation B C) →
        holds f → holds g → holds (f I⋆ g)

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
  total .holds = SplitTotal
  total .onId A = split-total-id {A = A}
  total .onSeq = split-total-compose

  locallyTotal : Composable
  locallyTotal .holds = SplitLocallyTotal
  locallyTotal .onId A = split-locally-total-id {A = A}
  locallyTotal .onSeq = split-locally-total-compose

  module Forgetful (P : Composable) where
    closed : Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → P .holds)
    closed .Decoration.one = P .onId
    closed .Decoration.seq _ _ _ {f} {g} = P .onSeq f g

    bicategory : WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
    bicategory = decorated (Spans ℓ ℓ) (λ X → X) closed

    category : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
    category = homotopyCategory bicategory

    arrow : (f : Implementation A B) → P .holds f →
      Category.Hom[_,_] category A B
    arrow f p = Q.[ f , p ]

    arrow-id : (A : System {ℓ}) →
      arrow (IdImpl A) (P .onId A) ≡ Category.id category {A}
    arrow-id A = refl

    arrow-seq : (f : Implementation A B) (g : Implementation B C)
                (p : P .holds f) (q : P .holds g) →
      arrow (f I⋆ g) (P .onSeq f g p q) ≡
      Category._⋆_ category (arrow f p) (arrow g q)
    arrow-seq f g p q = refl

    forgetToSpans : Functor category (SpanCategory ℓ ℓ)
    forgetToSpans .F-ob = (λ X → X)
    forgetToSpans .F-hom = Q.rec Q.squash/ (λ t → Q.[ t .fst ])
      (λ t u e → Q.eq/ _ _ (wildiso (WildCatIso.mor e) (WildCatIso.inv e)
        (WildCatIso.sec e) (WildCatIso.ret e)))
    forgetToSpans .F-id = refl
    forgetToSpans .F-seq = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ _ _ → refl)

  -- The base carries proof-relevant comparisons, such as actions on
  -- state marks. Additional propositional obligations lift over them.
  record Closed (B : WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ)
    (base : System {ℓ} → WildBicategory.Obj B) : Type (ℓ-suc (ℓ-suc ℓ)) where
    field
      evidence : (X Y : System {ℓ}) →
        WildBicategory.hom B (base X) (base Y) .W.WildCat.ob → Type ℓ
      operations : Decoration B base evidence
      preserves : HomProperty₂ {r = ℓ} (decorated B base operations)

    bicategory = restrict (decorated B base operations) preserves
    category = homotopyCategory bicategory

  -- The forgetful policy admits every comparison.
  allowAll : (P : Composable) → Closed (Spans ℓ ℓ) (λ X → X)
  allowAll P .Closed.evidence = λ _ _ → P .holds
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
