{-
  Decompose local totality in the presence of totality. The chosen
  and pointwise truncated versions have separate proofs.
-}
module Towers.Lifting where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*; Unit*)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Structural.Base using (SplitTotal; SplitLocallyTotal)
open import Towers.Completeness.Base

module _ {ℓ} where

  module Lifting {A C : System {ℓ}} (I : Implementation A C) where
    open View I
    -- Identities between equal meanings require transport in Cubical Agda.
    Convertibility : Type ℓ
    Convertibility = (x y : O.ob) (p : Φ ⟅ x ⟆ ≡ Φ ⟅ y ⟆) →
      Σ[ f ∈ O.Hom[ x , y ] ] Functor.F-hom Φ {x} {y} f ≡
        subst (λ a → A [ Φ ⟅ x ⟆ , a ]) p (Category.id A)

    locallyTotal→convertible : SplitLocallyTotal I → Convertibility
    locallyTotal→convertible locallyTotal x y p =
      locallyTotal x y (subst (λ a → A [ Φ ⟅ x ⟆ , a ]) p (Category.id A))
    -- Local totality additionally supplies
    -- conversion between representations, with identity abstract effect.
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

    completeConvertible→locallyTotal : CompletenessForAllTransitions I →
      Convertibility → SplitLocallyTotal I
    completeConvertible→locallyTotal comp convert x y h
      with comp x h tt*
    ... | z , f , _ , p , q with convert z y p
    ... | g , r = (f ⋆⟨ O ⟩ g) , (Functor.F-seq Φ {x} {z} {y} f g ∙
      cong (λ t → Functor.F-hom Φ {x} {z} f ⋆⟨ A ⟩ t) r ∙
      whisker (Functor.F-hom Φ {x} {z} f) p ∙ fromPathP q)

    totalLocallyTotal→completeForAllTransitions :
      SplitTotal I × SplitLocallyTotal I → CompletenessForAllTransitions I
    totalLocallyTotal→completeForAllTransitions (total , locallyTotal) x {a} h _
      with total a
    ... | y , p = subst (λ b → (u : A [ Φ ⟅ x ⟆ , b ]) →
        Σ[ z ∈ O.ob ] Σ[ f ∈ O.Hom[ x , z ] ] Unit* {ℓ} ×
          (Σ[ q ∈ Φ ⟅ z ⟆ ≡ b ] PathP (λ i →
            A [ Φ ⟅ x ⟆ , q i ]) (Functor.F-hom Φ {x} {z} f) u))
        p (λ u → let f , e = locallyTotal x y u in y , f , tt* , refl , e) h

    -- The two implications preserve totality. The choices of conversions
    -- and lifts need not be recovered by a round trip.
    decomposition :
      ((SplitTotal I × SplitLocallyTotal I) →
        SplitTotal I × CompletenessForAllTransitions I × Convertibility) ×
      ((SplitTotal I × CompletenessForAllTransitions I × Convertibility) →
        SplitTotal I × SplitLocallyTotal I)
    decomposition .fst w = w .fst ,
      totalLocallyTotal→completeForAllTransitions w ,
      locallyTotal→convertible (w .snd)
    decomposition .snd (t , c , v) = t , completeConvertible→locallyTotal c v

    -- Truncate each request separately. Truncating an entire lifting
    -- operation would still require a simultaneous choice of all lifts.
    module Mere where
      open import Towers.Structural.Base using (isTotal; isLocallyTotal)
      open import Cubical.HITs.PropositionalTruncation as PT
        using (∥_∥₁; squash₁)

      isCompleteForAllTransitions : Type ℓ
      isCompleteForAllTransitions =
        (x : O.ob) {a : Category.ob A} (h : A [ Φ ⟅ x ⟆ , a ]) →
        ∥ Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ]
          Σ[ p ∈ Φ ⟅ y ⟆ ≡ a ] PathP (λ i → A [ Φ ⟅ x ⟆ , p i ])
            (Functor.F-hom Φ {x} {y} f) h ∥₁
      isConvertible : Type ℓ
      isConvertible = (x y : O.ob) (p : Φ ⟅ x ⟆ ≡ Φ ⟅ y ⟆) →
        ∥ Σ[ f ∈ O.Hom[ x , y ] ] Functor.F-hom Φ {x} {y} f ≡
          subst (λ a → A [ Φ ⟅ x ⟆ , a ]) p (Category.id A) ∥₁

      mereDecomposition :
        (isTotal I × isLocallyTotal I →
          isTotal I × isCompleteForAllTransitions × isConvertible) ×
        (isTotal I × isCompleteForAllTransitions × isConvertible →
          isTotal I × isLocallyTotal I)
      mereDecomposition .fst (t , l) = t , complete ,
        λ x y p → l x y (subst (λ a → A [ Φ ⟅ x ⟆ , a ]) p (Category.id A))
        where
        complete : isCompleteForAllTransitions
        complete x {a} h = PT.rec squash₁
          (λ { (y , p) → subst (λ b → (u : A [ Φ ⟅ x ⟆ , b ]) →
            ∥ Σ[ z ∈ O.ob ] Σ[ f ∈ O.Hom[ x , z ] ]
              Σ[ q ∈ Φ ⟅ z ⟆ ≡ b ] PathP (λ i → A [ Φ ⟅ x ⟆ , q i ])
                (Functor.F-hom Φ {x} {z} f) u ∥₁)
            p (λ u → PT.map (λ { (f , e) → y , f , refl , e }) (l x y u)) h })
          (t a)
      mereDecomposition .snd (t , c , v) = t , λ x y h → PT.rec squash₁
        (λ { (z , f , p , q) → PT.map
          (λ { (g , r) → (f ⋆⟨ O ⟩ g) , (Functor.F-seq Φ {x} {z} {y} f g ∙
            cong (λ a → Functor.F-hom Φ {x} {z} f ⋆⟨ A ⟩ a) r ∙
            whisker (Functor.F-hom Φ {x} {z} f) p ∙ fromPathP q) })
          (v z y p) }) (c x h)
