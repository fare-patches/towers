{-
  Do two implementations differ if they use the same bridge but
  choose different ways to carry out the same request?

  Here every map of spans is allowed to compare implementations.
  In particular, the identity compares either choice with the other.
  Once we identify isomorphic implementations, forgetWitnesses
  shows that the choices give the same arrow. Examples.Categories
  also considers comparisons required to preserve the choices.

  The caller supplies a property or extra data for each implementation
  and shows how to provide it for identities and composites.
-}
module Towers.Category where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.HITs.SetQuotients as SQ
open import Cubical.Categories.Category.Base using (Category)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Bicategory using (Spans; SpanCategory)
open import Cubical.Categories.Span.Map using (idSpanMap; ⋆MapIdL)
open import Cubical.WildCat.Base using (WildCatIso; wildiso)
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Decorated
open import Cubical.WildCat.Bicategory.Homotopy
open import Towers.Implementation

open Functor

module _ {ℓ : Level} where
  private variable
    A B C : Computation {ℓ}

  module Forgetful {P : (X Y : Computation {ℓ}) → Implementation X Y → Type ℓ}
    (D : Decoration (Spans ℓ ℓ) (λ X → X) P) where
    open Decoration D

    bicategory : WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
    bicategory = decorated (Spans ℓ ℓ) (λ X → X) D

    category : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
    category = homotopyCategory bicategory

    arrow : (f : Implementation A B) → P A B f →
      Category.Hom[_,_] category A B
    arrow f p = SQ.[ f , p ]

    -- The identity span map works in both directions between any two
    -- decorations of the same implementation, even when p and q differ.
    forgetWitnesses : (f : Implementation A B) (p q : P A B f) →
      arrow f p ≡ arrow f q
    forgetWitnesses f p q = SQ.eq/ _ _ (wildiso i i law law)
      where
      i = idSpanMap f
      law = ⋆MapIdL i

    arrowId : (A : Computation {ℓ}) →
      arrow (idImpl A) (id₁ᴰ A) ≡ Category.id category {A}
    arrowId A = refl

    arrowSeq : (f : Implementation A B) (g : Implementation B C)
                (p : P A B f) (q : P B C g) →
      arrow (f I⋆ g) (comp₁ᴰ A B C {f} {g} p q) ≡
      Category._⋆_ category (arrow f p) (arrow g q)
    arrowSeq f g p q = refl

    forgetToSpans : Functor category (SpanCategory ℓ ℓ)
    forgetToSpans .F-ob = (λ X → X)
    forgetToSpans .F-hom = SQ.rec SQ.squash/ (λ t → SQ.[ t .fst ])
      (λ t u e → SQ.eq/ _ _ (wildiso (WildCatIso.mor e) (WildCatIso.inv e)
        (WildCatIso.sec e) (WildCatIso.ret e)))
    forgetToSpans .F-id = refl
    forgetToSpans .F-seq = SQ.elimProp2 (λ _ _ → SQ.squash/ _ _) (λ _ _ → refl)
