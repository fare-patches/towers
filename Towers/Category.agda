{-
  Forgetful allows every span map. Closed specifies how comparisons
  preserve evidence. The ordinary category identifies implementations
  related by invertible comparisons.
-}
module Towers.Category where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category.Base using (Category)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Bicategory using (Spans; SpanCategory)
open import Cubical.Categories.Span.Map using (idSpanMap; ⋆MapIdL)
open import Cubical.WildCat.Base using (WildCatIso; wildiso)
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Decorated
open import Cubical.WildCat.Bicategory.HomProperty₂
import Cubical.WildCat.Base as W
open import Cubical.WildCat.Bicategory.Homotopy
import Cubical.HITs.SetQuotients as SQ
open import Towers.Soundness using (isSound; soundId; soundCompose)
open import Towers.Implementation
open import Towers.Structural using (SplitTotal; SplitLocallyTotal;
  splitTotalId; splitLocallyTotalId; splitTotalCompose;
  splitLocallyTotalCompose)

open Functor

module _ {ℓ : Level} where
  private variable
    A B C : System {ℓ}

  -- Soundness is a proposition, so comparisons preserve no extra data.
  soundLeg : Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → isSound)
  soundLeg .Decoration.id₁ᴰ A = soundId {A = A}
  soundLeg .Decoration.comp₁ᴰ _ _ _ {U} {L} = soundCompose U L

  SoundSpans = decorated (Spans ℓ ℓ) (λ X → X) soundLeg
  SoundSpanCategory = homotopyCategory SoundSpans

  -- Evidence may be data. No proposition or uniqueness hypothesis.
  record Composable : Type (ℓ-suc ℓ) where
    no-eta-equality
    field
      holds : {A B : System {ℓ}} → Implementation A B → Type ℓ
      onId : (A : System {ℓ}) → holds (idImpl A)
      onSeq : {A B C : System {ℓ}}
        (f : Implementation A B) (g : Implementation B C) →
        holds f → holds g → holds (f I⋆ g)

  open Composable

  _and_ : Composable → Composable → Composable
  (P and R) .holds f = P .holds f × R .holds f
  (P and R) .onId A = P .onId A , R .onId A
  (P and R) .onSeq f g (u , v) (w , z) =
    P .onSeq f g u w , R .onSeq f g v z

  total : Composable
  total .holds = SplitTotal
  total .onId A = splitTotalId {A = A}
  total .onSeq = splitTotalCompose

  locallyTotal : Composable
  locallyTotal .holds = SplitLocallyTotal
  locallyTotal .onId A = splitLocallyTotalId {A = A}
  locallyTotal .onSeq = splitLocallyTotalCompose

  module Forgetful (P : Composable) where
    closed : Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → P .holds)
    closed .Decoration.id₁ᴰ = P .onId
    closed .Decoration.comp₁ᴰ _ _ _ {f} {g} = P .onSeq f g

    bicategory : WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
    bicategory = decorated (Spans ℓ ℓ) (λ X → X) closed

    category : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
    category = homotopyCategory bicategory

    arrow : (f : Implementation A B) → P .holds f →
      Category.Hom[_,_] category A B
    arrow f p = SQ.[ f , p ]

    -- The identity span map works in both directions between any two
    -- decorations of the same implementation, even when p and q differ.
    forgetWitnesses : (f : Implementation A B) (p q : P .holds f) →
      arrow f p ≡ arrow f q
    forgetWitnesses f p q = SQ.eq/ _ _ (wildiso i i law law)
      where
      i = idSpanMap f
      law = ⋆MapIdL i

    arrowId : (A : System {ℓ}) →
      arrow (idImpl A) (P .onId A) ≡ Category.id category {A}
    arrowId A = refl

    arrowSeq : (f : Implementation A B) (g : Implementation B C)
                (p : P .holds f) (q : P .holds g) →
      arrow (f I⋆ g) (P .onSeq f g p q) ≡
      Category._⋆_ category (arrow f p) (arrow g q)
    arrowSeq f g p q = refl

    forgetToSpans : Functor category (SpanCategory ℓ ℓ)
    forgetToSpans .F-ob = (λ X → X)
    forgetToSpans .F-hom = SQ.rec SQ.squash/ (λ t → SQ.[ t .fst ])
      (λ t u e → SQ.eq/ _ _ (wildiso (WildCatIso.mor e) (WildCatIso.inv e)
        (WildCatIso.sec e) (WildCatIso.ret e)))
    forgetToSpans .F-id = refl
    forgetToSpans .F-seq = SQ.elimProp2 (λ _ _ → SQ.squash/ _ _) (λ _ _ → refl)

  -- The base carries proof-relevant comparisons, such as actions on
  -- state marks. Additional propositional obligations lift over them.
  record Closed (B : WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ)
    (base : System {ℓ} → WildBicategory.ob B) : Type (ℓ-suc (ℓ-suc ℓ)) where
    no-eta-equality
    field
      evidence : (X Y : System {ℓ}) →
        WildBicategory.hom B (base X) (base Y) .W.WildCat.ob → Type ℓ
      operations : Decoration B base evidence
      preserves : HomProperty₂ {r = ℓ} (decorated B base operations)

    bicategory = restrict (decorated B base operations) preserves
    category = homotopyCategory bicategory

  ForgetfulTotalLocallyTotalCategory =
    Forgetful.category (total and locallyTotal)
