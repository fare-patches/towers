{-
  This module defines structural properties of spans A ← O → C read
  from A to C. Each existence property and its laws are parameterized
  by a modality applied separately to each fiber.
-}
module Towers.Structural where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.Equiv
  using (idEquiv; equivCtr)
open import Cubical.HITs.PropositionalTruncation as PT
  using (∣_∣₁; squash₁; ∥_∥₁)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Properties
  using (isFaithfulG∘F; isFullyFaithfulG∘F; isFullyFaithful→Faithful)
open import Cubical.Categories.Instances.PathPullback
  using (module PathPullback)
import Cubical.Categories.Span as S
open import Cubical.Categories.Functor.Modal using (◯SurjectiveOb; ◯Full)
open import Cubical.Modalities.Family
  using (ModalFamily; propTruncFamily; identityFamily)
open import Cubical.Modalities.Modality using (Modality)
open import Towers.Implementation

module Modal (D : ModalFamily) {ℓ} where
  private variable
    A M C : System {ℓ}

  Total : Implementation A C → Type ℓ
  Total I = ◯SurjectiveOb D (View.Φ I)

  totalId : Total (idImpl A)
  totalId x = Modality.η (ModalFamily.modalityAt D) (x , refl)

  totalCompose : (U : Implementation A M) (L : Implementation M C) →
    Total U → Total L → Total (U I⋆ L)
  totalCompose = S.ComposeLegs.surjective₁ D

  Surjective : Implementation A C → Type ℓ
  Surjective I = ◯SurjectiveOb D (View.j I)

  surjectiveId : Surjective (idImpl A)
  surjectiveId x = Modality.η (ModalFamily.modalityAt D) (x , refl)

  surjectiveCompose : (U : Implementation A M) (L : Implementation M C) →
    Surjective U → Surjective L → Surjective (U I⋆ L)
  surjectiveCompose = S.ComposeLegs.surjective₂ D

  LocallyTotal : Implementation A C → Type ℓ
  LocallyTotal I = ◯Full D (View.Φ I)

  locallyTotalId : LocallyTotal (idImpl A)
  locallyTotalId x y f = Modality.η (ModalFamily.modalityAt D) (f , refl)

  locallyTotalCompose : (U : Implementation A M) (L : Implementation M C) →
    LocallyTotal U → LocallyTotal L → LocallyTotal (U I⋆ L)
  locallyTotalCompose = S.ComposeLegs.full₁ D

  Full : Implementation A C → Type ℓ
  Full I = ◯Full D (View.j I)

  fullId : Full (idImpl A)
  fullId x y f = Modality.η (ModalFamily.modalityAt D) (f , refl)

  fullCompose : (U : Implementation A M) (L : Implementation M C) →
    Full U → Full L → Full (U I⋆ L)
  fullCompose = S.ComposeLegs.full₂ D

open Modal propTruncFamily public renaming
  ( Total to isTotal
  ; Surjective to isSurjective
  ; LocallyTotal to isLocallyTotal
  ; Full to isFull
  )
open Modal identityFamily public renaming
  ( Total to SplitTotal
  ; totalId to splitTotalId
  ; totalCompose to splitTotalCompose
  ; Surjective to SplitSurjective
  ; surjectiveId to splitSurjectiveId
  ; surjectiveCompose to splitSurjectiveCompose
  ; LocallyTotal to SplitLocallyTotal
  ; locallyTotalId to splitLocallyTotalId
  ; locallyTotalCompose to splitLocallyTotalCompose
  ; Full to SplitFull
  ; fullId to splitFullId
  ; fullCompose to splitFullCompose
  )

module _ {ℓ} where
  private variable
    A M C : System {ℓ}

  isFullyFaithful : Implementation A C → Type ℓ
  isFullyFaithful I = Functor.isFullyFaithful (View.j I)

  fullyFaithfulId : isFullyFaithful (idImpl A)
  fullyFaithfulId x y = idEquiv _ .snd

  fullyFaithfulCompose : (U : Implementation A M) (L : Implementation M C) →
    isFullyFaithful U → isFullyFaithful L → isFullyFaithful (U I⋆ L)
  fullyFaithfulCompose U L hi lo =
    isFullyFaithfulG∘F {F = P.π₂} {G = View.j L}
      (P.fullyFaithful₂ hi) lo
    where module P = PathPullback (View.j U) (View.Φ L)

  isFaithful : Implementation A C → Type ℓ
  isFaithful I = Functor.isFaithful (View.j I)

  faithfulId : isFaithful (idImpl A)
  faithfulId _ _ _ _ e = e

  faithfulCompose : (U : Implementation A M) (L : Implementation M C) →
    isFaithful U → isFaithful L → isFaithful (U I⋆ L)
  faithfulCompose U L hi lo =
    isFaithfulG∘F {F = P.π₂} {G = View.j L} (P.faithful₂ hi) lo
    where module P = PathPullback (View.j U) (View.Φ L)

  fullyFaithful→splitFull : (I : Implementation A C) → isFullyFaithful I →
    SplitFull I
  fullyFaithful→splitFull I h x y = equivCtr (_ , h x y)

  fullyFaithful→faithful : (I : Implementation A C) →
    isFullyFaithful I → isFaithful I
  fullyFaithful→faithful I h = isFullyFaithful→Faithful {F = View.j I} h

  forgetChoice : (I : Implementation A C) → SplitFull I → isFull I
  forgetChoice I choose x y f = ∣ choose x y f ∣₁

  module Meaning (I : Implementation A C) where
    open View I using (O; Φ; j)
    open Functor hiding (isFaithful; isFullyFaithful; isFull)

    -- Fullness guarantees existence. The abstract meaning may still depend
    -- on which lift we use. Only agreement after applying Φ is needed.
    isLocallyInjective : Type ℓ
    isLocallyInjective = ∀ {x y} (f g : O [ x , y ]) →
      F-hom j f ≡ F-hom j g → F-hom Φ f ≡ F-hom Φ g

    faithful→locallyInjective : Functor.isFaithful j → isLocallyInjective
    faithful→locallyInjective faithful f g p =
      cong (F-hom Φ) (faithful _ _ f g p)

    -- Keep the observable objects and admit every concrete effect between
    -- their images. Distinct witnesses at the same state remain distinct.
    domain : System {ℓ}
    domain .Category.ob = Category.ob O
    domain .Category.Hom[_,_] x y = C [ j ⟅ x ⟆ , j ⟅ y ⟆ ]
    domain .Category.id = Category.id C
    domain .Category._⋆_ = Category._⋆_ C
    domain .Category.⋆IdL = Category.⋆IdL C
    domain .Category.⋆IdR = Category.⋆IdR C
    domain .Category.⋆Assoc = Category.⋆Assoc C
    domain .Category.isSetHom = Category.isSetHom C

    project : Functor O domain
    project .F-ob x = x
    project .F-hom = F-hom j
    project .F-id = F-id j
    project .F-seq = F-seq j

    module Descent (full : isFull I) (agree : isLocallyInjective) where
      module D = Category domain

      interpret : ∀ {x y} → D.Hom[ x , y ] → A [ Φ ⟅ x ⟆ , Φ ⟅ y ⟆ ]
      interpret {x} {y} f = PT.rec→Set (Category.isSetHom A)
        (λ w → F-hom Φ (w .fst))
        (λ w v → agree (w .fst) (v .fst) (w .snd ∙ sym (v .snd))) (full x y f)

      computes : ∀ {x y} (u : O [ x , y ]) →
        interpret {x} {y} (F-hom j u) ≡ F-hom Φ u
      computes {x} {y} u = cong
        (PT.rec→Set (Category.isSetHom A) (λ w → F-hom Φ (w .fst))
          (λ w v → agree (w .fst) (v .fst) (w .snd ∙ sym (v .snd))))
        (squash₁ (full x y (F-hom j u)) ∣ u , refl ∣₁)

      meaning : Functor domain A
      meaning .F-ob = F-ob Φ
      meaning .F-hom {x} {y} = interpret {x} {y}
      meaning .F-id {x} = cong (interpret {x} {x}) (sym (F-id j)) ∙
        computes (Category.id O) ∙ F-id Φ
      meaning .F-seq {x} {y} {z} f g = PT.rec2 (Category.isSetHom A _ _)
        (λ { (u , p) (v , q) →
          cong (interpret {x} {z}) (sym (F-seq j u v ∙
            cong₂ (Category._⋆_ C) p q)) ∙
          computes (u ⋆⟨ O ⟩ v) ∙ F-seq Φ u v ∙
          cong₂ (Category._⋆_ A)
            (sym (computes u) ∙ cong (interpret {x} {y}) p)
            (sym (computes v) ∙ cong (interpret {y} {z}) q) })
        (full x y f) (full y z g)

      factor : meaning ∘F project ≡ Φ
      factor = Functor≡ (λ _ → refl) computes

      unique : ∀ {x y} (k : D.Hom[ x , y ] → A [ Φ ⟅ x ⟆ , Φ ⟅ y ⟆ ]) →
        ((u : O [ x , y ]) → k (F-hom j u) ≡ F-hom Φ u) →
        k ≡ interpret {x} {y}
      unique {x} {y} k law = funExt λ f → PT.rec (Category.isSetHom A _ _)
        (λ { (u , p) → cong k (sym p) ∙ law u ∙ sym (computes u) ∙
           cong (interpret {x} {y}) p }) (full x y f)

    -- Agreement is also necessary for any such interpretation.
    necessary : (k : ∀ {x y} → domain [ x , y ] → A [ Φ ⟅ x ⟆ , Φ ⟅ y ⟆ ]) →
      (∀ {x y} (u : O [ x , y ]) → k {x} {y} (F-hom j u) ≡ F-hom Φ u) →
        isLocallyInjective
    necessary k law {x} {y} u v p = sym (law u) ∙ cong (k {x} {y}) p ∙ law v

  locallyInjectiveId : Meaning.isLocallyInjective (idImpl A)
  locallyInjectiveId f g e = e

  -- First use lower agreement, then transport back across the fixed
  -- middle endpoint paths before using upper agreement.
  locallyInjectiveCompose : (U : Implementation A M) (L : Implementation M C) →
    Meaning.isLocallyInjective U → Meaning.isLocallyInjective L →
    Meaning.isLocallyInjective (U I⋆ L)
  locallyInjectiveCompose {M = M} U L hi lo {x} {y}
    ((u , f) , p) ((v , g) , q) e =
    hi u v (sym (fromPathP {A = back} (λ i → p (~ i))) ∙
      cong (transport (λ i → back i)) (lo f g e) ∙
      fromPathP {A = back} (λ i → q (~ i)))
    where
    back = λ i → M [ x .snd (~ i) , y .snd (~ i) ]

  -- Agreement of images ignores multiplicity in the apex.
  module _ (I : Implementation A C) where
    open View I using (O; Φ; j)
    Injectivity : Type ℓ
    Injectivity = (x y : Category.ob O) → j ⟅ x ⟆ ≡ j ⟅ y ⟆ → Φ ⟅ x ⟆ ≡ Φ ⟅ y ⟆
    Functionality : Type ℓ
    Functionality = (x y : Category.ob O) →
      Φ ⟅ x ⟆ ≡ Φ ⟅ y ⟆ → j ⟅ x ⟆ ≡ j ⟅ y ⟆
    isLocallyFunctional : Type ℓ
    isLocallyFunctional = Meaning.isLocallyInjective (S.converseSpan I)

  injectiveId : Injectivity (idImpl A)
  injectiveId _ _ e = e

  functionalId : Functionality (idImpl A)
  functionalId _ _ e = e

  locallyFunctionalId : isLocallyFunctional (idImpl A)
  locallyFunctionalId _ _ e = e

  module _ (U : Implementation A M) (L : Implementation M C) where
    private UL = U I⋆ L

    injectiveCompose : Injectivity U → Injectivity L → Injectivity UL
    injectiveCompose hi lo ((x , u) , p) ((y , v) , q) e =
      hi x y (p ∙ lo u v e ∙ sym q)

    functionalCompose : Functionality U → Functionality L → Functionality UL
    functionalCompose hi lo ((x , u) , p) ((y , v) , q) e =
      lo u v (sym p ∙ hi x y e ∙ q)

    locallyFunctionalCompose : isLocallyFunctional U → isLocallyFunctional L →
      isLocallyFunctional UL
    locallyFunctionalCompose hi lo {x} {y} ((u , f) , p) ((v , g) , q) e =
      lo f g (sym (fromPathP {A = along} p) ∙
        cong (transport (λ i → along i)) (hi u v e) ∙ fromPathP {A = along} q)
      where along = λ i → M [ x .snd i , y .snd i ]
