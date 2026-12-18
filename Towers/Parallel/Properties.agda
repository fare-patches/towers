{-
  Parallel composition uses pointwise transitions. Synchronizing a
  selected family of components leaves every other component idle.
-}
module Towers.Parallel.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Completeness.Base
open import Towers.Observation
open import Towers.Parallel.Base

module _ {ℓ} where

  module ComponentLaws {Index : Type ℓ} (A C : Index → System {ℓ})
    (I : (i : Index) → Implementation (A i) (C i)) where
    private module Part (i : Index) = View (I i)
    open Components A C I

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
      synchronize : (Q : (i : Index) → Test (C i)) →
        ((i : Index) → Observability (I i) (Q i)) →
        ((i : Index) {z : Category.ob (C i)} → Q i (Category.id (C i) {z})) →
        ∀ {x y} (f : product C [ x , y ]) → Ready selected x →
        Σ[ z ∈ Category.ob (product C) ] Σ[ g ∈ product C [ y , z ] ]
          Ready selected z × pointwise C Q g × ((i : Index) → (selected i → ⊥) →
            Path (Σ[ w ∈ Category.ob (C i) ] C i [ y i , w ])
              (z i , g i) (y i , Category.id (C i)))
      synchronize Q obs idSimple {y = y} f ox =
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
          (λ yes → Cubical.Data.Empty.rec (no yes)) , idSimple i , λ _ → refl
        ... | inl yes with ox i yes
        ... | w , p with extendAlong (I i) {Q i}
          (obs i) w p (f i)
        ... | z , _ , g , sg , _ =
          Part.concrete i z , g , (λ _ → z , refl) , sg ,
          λ no → Cubical.Data.Empty.rec (no yes)
