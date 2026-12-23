{-
  Given totality, local totality amounts to lifting every transition
  and converting between representatives of the same abstract state.
  The two implications need not recover the original choices.
-}
module Towers.Experiments.Lifting where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*; Unit*)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Modalities.Family
  using (ModalFamily; identityFamily; propTruncFamily)
open import Cubical.Modalities.Modality using (Modality)
open import Towers.Implementation
open import Cubical.Categories.Functor.Modal using (◯SurjectiveOb; ◯Full)
open import Towers.Straight.Realizability
  using (Realization; module ModalStrongRealizability)

module Decomposition (D : ModalFamily) {ℓ} {A C : Computation {ℓ}}
                     (I : Implementation A C) where
  open Implementation I
  open ModalStrongRealizability D I
  open ModalFamily D using (bind; fmap)
  open Modality (ModalFamily.modalityAt D {ℓ}) using (◯)

  -- Can we change representations without doing any abstract work?
  -- Here the caller specifies both bridge states. A realization of
  -- the identity could simply keep the original representation.
  Convertibility : Type ℓ
  Convertibility = (x y : B.ob) (p : abstractState x ≡ abstractState y) →
    ◯ (Σ[ f ∈ B.Hom[ x , y ] ] abstractTransition {x} {y} f ≡
      subst (λ a → A [ abstractState x , a ]) p (Category.id A))

  locallyTotal→convertible : ◯Full D abstractLeg → Convertibility
  locallyTotal→convertible locallyTotal x y p =
    locallyTotal x y (subst (λ a → A [ abstractState x , a ]) p (Category.id A))

  private
    whisker : ∀ {a b c} (f : A [ a , b ]) (p : b ≡ c) →
      (f ⋆⟨ A ⟩ subst (λ d → A [ b , d ]) p (Category.id A)) ≡
        subst (λ d → A [ a , d ]) p f
    whisker {a} {b} f = J (λ c p →
      (f ⋆⟨ A ⟩ subst (λ d → A [ b , d ]) p (Category.id A)) ≡
        subst (λ d → A [ a , d ]) p f)
      (cong (λ t → f ⋆⟨ A ⟩ t)
        (substRefl {B = λ d → A [ b , d ]} (Category.id A)) ∙
       Category.⋆IdR A f ∙ sym (substRefl {B = λ d → A [ a , d ]} f))

  stronglyRealizableConvertible→locallyTotal :
    StrongRealizabilityForAllTransitions → Convertibility → ◯Full D abstractLeg
  stronglyRealizableConvertible→locallyTotal comp convert x y h =
    bind (comp x h tt*) λ { (z , f , _ , p , q) →
      fmap (λ { (g , r) → (f ⋆⟨ B ⟩ g) ,
        (Functor.F-seq abstractLeg {x} {z} {y} f g ∙
         cong (λ t → abstractTransition {x} {z} f ⋆⟨ A ⟩ t) r ∙
         whisker (abstractTransition {x} {z} f) p ∙ fromPathP q) })
        (convert z y p) }

  totalLocallyTotal→stronglyRealizableForAllTransitions :
    ◯SurjectiveOb D abstractLeg × ◯Full D abstractLeg → StrongRealizabilityForAllTransitions
  totalLocallyTotal→stronglyRealizableForAllTransitions (total , local) x {a} h _ =
    bind (total a) λ { (y , p) →
      subst (λ b → (u : A [ abstractState x , b ]) →
        ◯ (Realization I (λ _ → Unit* {ℓ}) x u))
        p (λ u → fmap (λ { (f , e) → y , f , tt* , refl , e })
                       (local x y u)) h }

  decomposition :
    ((◯SurjectiveOb D abstractLeg × ◯Full D abstractLeg) →
      ◯SurjectiveOb D abstractLeg × StrongRealizabilityForAllTransitions × Convertibility) ×
    ((◯SurjectiveOb D abstractLeg × StrongRealizabilityForAllTransitions × Convertibility) →
      ◯SurjectiveOb D abstractLeg × ◯Full D abstractLeg)
  decomposition .fst w = w .fst ,
    totalLocallyTotal→stronglyRealizableForAllTransitions w ,
    locallyTotal→convertible (w .snd)
  decomposition .snd (t , c , v) = t , stronglyRealizableConvertible→locallyTotal c v

open Decomposition identityFamily public
open Decomposition propTruncFamily public using () renaming
  (decomposition to mereDecomposition; Convertibility to isConvertible)
