{-
  Even a single concrete state suffices. Give every state two observation
  witnesses and interpret both by the same state. Exchanging the witnesses
  gives a loop of implementations distinct from the constant loop.
-}
module Towers.Counterexamples.ObservationWitnesses where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Data.Bool using (Bool; true; true≢false; false; notEquiv)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Instances.FullSubcategory using (FullInclusion)
open import Towers.Laws
open import Towers.Spans using (asSpan)
open import Towers.Structural using
  (IsSound; IsFullyFaithful; IsInjective; module FromImplementation)

module _ (X : System {ℓ-zero}) (x : Category.ob (System.cat X)) where
  private
    observe : Type₀ → Span X X
    observe D = span (λ _ → D) (FullInclusion (System.cat X) _)

    swap : observe Bool ≡ observe Bool
    swap = cong observe (ua notEquiv)

    act : observe Bool ≡ observe Bool → Bool
    act p = transport (λ i → Span.dom (p i) x) false

  -- The arrow condition alone cannot rule out duplicated states.
  fullyFaithful : IsFullyFaithful (asSpan (realize (observe Bool)))
  fullyFaithful = FromImplementation.fullyFaithful (realize (observe Bool))

  agrees : IsInjective (asSpan (realize (observe Bool)))
  agrees _ _ p = p

  notSound : IsSound (asSpan (realize (observe Bool))) → ⊥
  notSound h = true≢false
    (FromImplementation.unique (realize (observe Bool)) h x true false)

  notSetImplementations : isSet (Span X X) → ⊥
  notSetImplementations set = true≢false
    (sym (uaβ notEquiv false) ∙ cong act (set _ _ swap refl) ∙
     transportRefl false)

-- The same obstruction occurs one dimension higher. A comparison can
-- choose a type as its output witness, keeping every state and arrow fixed.
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Map using (SpanMap)
open import Cubical.Data.Sigma
open import Towers.Category using (canonical)

module _ (X : System {ℓ-suc ℓ-zero}) (x : Category.ob (System.cat X)) where
  private
    I₀ : Span X X
    I₀ = span (λ _ → Type₀) (FullInclusion (System.cat X) _)

    T = canonical I₀

    choose : Type₀ → SpanMap T T
    choose D .SpanMap.map .Functor.F-ob (y , _) = y , D
    choose D .SpanMap.map .Functor.F-hom f = f
    choose D .SpanMap.map .Functor.F-id = refl
    choose D .SpanMap.map .Functor.F-seq _ _ = refl
    choose D .SpanMap.leg₁ = Functor≡ (λ _ → refl) (λ _ → refl)
    choose D .SpanMap.leg₂ = Functor≡ (λ _ → refl) (λ _ → refl)

    swap : choose Bool ≡ choose Bool
    swap = cong choose (ua notEquiv)

    act : choose Bool ≡ choose Bool → Bool
    act p = transport (λ i → (SpanMap.map (p i) ⟅ x , Bool ⟆) .snd) false

  notSetComparisons : isSet (SpanMap T T) → ⊥
  notSetComparisons set = true≢false
    (sym (uaβ notEquiv false) ∙ cong act (set _ _ swap refl) ∙
     transportRefl false)
