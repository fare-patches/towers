{-
  Parallel composition uses pointwise transitions. Synchronizing a
  selected family of components leaves every other component idle.
-}
module Towers.Parallel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Towers.Implementation
open import Towers.Completeness.Base
open import Towers.Observation

module _ {ℓ} where

  module Parallel {Index : Type ℓ} (A C : Index → System {ℓ})
    (I : (i : Index) → Implementation (A i) (C i)) where
    private module Part (i : Index) = View (I i)

    product : (Index → System {ℓ}) → System {ℓ}
    product X .Category.ob = (i : Index) → Category.ob (X i)
    product X .Category.Hom[_,_] x y = (i : Index) → X i [ x i , y i ]
    product X .Category.id i = Category.id (X i)
    product X .Category._⋆_ f g i = f i ⋆⟨ X i ⟩ g i
    product X .Category.⋆IdL f = funExt λ i → Category.⋆IdL (X i) (f i)
    product X .Category.⋆IdR f = funExt λ i → Category.⋆IdR (X i) (f i)
    product X .Category.⋆Assoc f g h =
      funExt λ i → Category.⋆Assoc (X i) (f i) (g i) (h i)
    product X .Category.isSetHom = isSetΠ λ i → Category.isSetHom (X i)

    pointwise : (X : Index → System {ℓ}) →
      ((i : Index) → Test (X i)) → Test (product X)
    pointwise X P f = (i : Index) → P i (f i)

    productFunctor : (X Y : Index → System {ℓ}) →
      ((i : Index) → Functor (X i) (Y i)) → Functor (product X) (product Y)
    productFunctor X Y F .Functor.F-ob x i = F i ⟅ x i ⟆
    productFunctor X Y F .Functor.F-hom f i = Functor.F-hom (F i) (f i)
    productFunctor X Y F .Functor.F-id = funExt λ i → Functor.F-id (F i)
    productFunctor X Y F .Functor.F-seq f g =
      funExt λ i → Functor.F-seq (F i) (f i) (g i)

    independent : Implementation (product A) (product C)
    independent = S.span (product Part.O)
      (productFunctor Part.O A Part.Φ) (productFunctor Part.O C Part.j)


    recover : (Q : (i : Index) → Test (C i)) →
      ((i : Index) → Observability (I i) (Q i)) →
      Observability independent (pointwise C Q)
    recover Q obs x f =
      let r = λ (i : Index) → obs i (x i) (f i) in
      (λ i → r i .fst) , (λ i → r i .snd .fst) ,
      (λ i → r i .snd .snd .fst) , (λ i → r i .snd .snd .snd .fst) ,
      funExt (λ i → r i .snd .snd .snd .snd)

    complete : (P : (i : Index) → Test (A i)) (Q : (i : Index) → Test (C i)) →
      ((i : Index) → Completeness (I i) (P i) (Q i)) →
      Completeness independent (pointwise A P) (pointwise C Q)
    complete P Q lifts x h sh =
      let r = λ (i : Index) → lifts i (x i) (h i) (sh i) in
      (λ i → r i .fst) , (λ i → r i .snd .fst) ,
      (λ i → r i .snd .snd .fst) ,
      (λ t i → r i .snd .snd .snd .fst t) , (λ t i → r i .snd .snd .snd .snd t)

    -- A kernel may request a decidable subset of components. The others
    -- remain at the very same state and perform the identity effect.
    module Barrier (selected : Index → Type ℓ)
      (dec : (i : Index) → selected i ⊎ (selected i → ⊥)) where
      Ready : Category.ob (product C) → Type ℓ
      Ready x = (i : Index) → selected i → Part.ObservationWitness i (x i)

      synchronize : (Q : (i : Index) → Test (C i)) →
        ((i : Index) → Observability (I i) (Q i)) →
        ((i : Index) {z : Category.ob (C i)} → Q i (Category.id (C i) {z})) →
        ∀ {x y} (f : product C [ x , y ]) → Ready x →
        Σ[ z ∈ Category.ob (product C) ] Σ[ g ∈ product C [ y , z ] ]
          Ready z × pointwise C Q g × ((i : Index) → (selected i → ⊥) →
            Path (Σ[ w ∈ Category.ob (C i) ] C i [ y i , w ])
              (z i , g i) (y i , Category.id (C i)))
      synchronize Q obs ids {y = y} f ox =
        (λ i → r i .fst) , (λ i → r i .snd .fst) , (λ i → r i .snd .snd .fst) ,
        (λ i → r i .snd .snd .snd .fst) , λ i → r i .snd .snd .snd .snd
        where
        r : (i : Index) → Σ[ z ∈ Category.ob (C i) ] Σ[ g ∈ C i [ y i , z ] ]
          (selected i → Part.ObservationWitness i z) × Q i g ×
          ((selected i → ⊥) →
            Path (Σ[ w ∈ Category.ob (C i) ] C i [ y i , w ])
              (z , g) (y i , Category.id (C i)))
        r i with dec i
        ... | inr no = y i , Category.id (C i) ,
          (λ yes → Cubical.Data.Empty.rec (no yes)) , ids i , λ _ → refl
        ... | inl yes with ox i yes
        ... | w , p with extendAlong (I i) {Q i}
          (obs i) w p (f i)
        ... | z , _ , g , sg , _ =
          Part.concrete i z , g , (λ _ → z , refl) , sg ,
          λ no → Cubical.Data.Empty.rec (no yes)
