{-
  Confusion of states violates embedding. Give every state two observation
  witnesses and interpret both by the same state. Exchanging the witnesses
  gives a loop of implementations distinct from the constant loop.
-}
module Towers.Counterexamples.ObservationWitnesses where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Data.Bool using (Bool; true; true≢false; false; notEquiv)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Instances.FullSubcategory
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Sigma
import Cubical.Categories.Span as S
open import Towers.Implementation using (Implementation; Computation)
open import Towers.Structural using (Injectivity; isFullyFaithful)
open import Towers.Soundness using (isSound; observationUnique)

private
  module _ {ℓ} (X : Computation {ℓ}) where
    observe : Type ℓ → Implementation X X
    observe D = S.span (FullSubcategory X (λ _ → D))
      (FullInclusion X _) (FullInclusion X _)

module _ (X : Computation {ℓ-zero}) (x : Category.ob X) where
  private
    swap : observe X Bool ≡ observe X Bool
    swap = cong (observe X) (ua notEquiv)

    act : observe X Bool ≡ observe X Bool → Bool
    act p = transport (λ i → Category.ob (S.Span.apex (p i))) (x , false) .snd

  -- Full faithfulness alone cannot rule out duplicated states.
  fullyFaithful : isFullyFaithful (observe X Bool)
  fullyFaithful _ _ = idEquiv _ .snd

  agrees : Injectivity (observe X Bool)
  agrees _ _ p = p

  notSound : isSound (observe X Bool) → ⊥
  notSound h = true≢false
    (λ i → observationUnique (observe X Bool) h x
      ((x , true) , refl) ((x , false) , refl) i .fst .snd)

  notSetImplementations : isSet (Implementation X X) → ⊥
  notSetImplementations set = true≢false
    (sym (uaβ notEquiv false) ∙ cong act (set _ _ swap refl) ∙
     transportRefl false)

-- The same obstruction occurs one dimension higher. A comparison can
-- choose a type as its output witness, keeping every state and effect fixed.
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Map using (SpanMap)
module _ (X : Computation {ℓ-suc ℓ-zero}) (x : Category.ob X) where
  private
    T = observe X Type₀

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
