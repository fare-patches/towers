{-
  Parallel composition uses pointwise transitions. Synchronizing a
  selected family of components leaves every other component idle.
-}
module Towers.Experiments.Parallel.Properties where

-- TODO Prove that stacking commutes with independent parallel products.
-- Compare stacking the two products with taking the product of the
-- component stacks. Pair the common futures componentwise, even when
-- opposite layers are ahead in different components. With pointwise
-- budgets, show that the comparison also preserves realization and
-- observation points in both directions. See Towers.Skew.Composition.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Straight.Realizability
open import Towers.Straight.Observability using (Observability)
open import Towers.Return using (extendAlong)
open import Towers.Experiments.Parallel.Base

module _ {ℓ} where

  module ComponentLaws {Index : Type ℓ} (A C : Index → Computation {ℓ})
    (I : (i : Index) → Implementation (A i) (C i)) where
    private module Part (i : Index) = Implementation (I i)
    open Components A C I

    recover : (Q : (i : Index) → Test (C i)) →
      ((i : Index) → Observability (I i) (Q i)) →
      Observability independent (pointwise C Q)
    recover Q obs x f =
      let r = λ (i : Index) → obs i (x i) (f i) in
      (λ i → r i .fst) , (λ i → r i .snd .fst) ,
      (λ i → r i .snd .snd .fst) , (λ i → r i .snd .snd .snd .fst) ,
      funExt (λ i → r i .snd .snd .snd .snd)

    stronglyRealizable : (P : (i : Index) → Test (A i)) (Q : (i : Index) → Test (C i)) →
      ((i : Index) → StrongRealizability (I i) (P i) (Q i)) →
      StrongRealizability independent (pointwise A P) (pointwise C Q)
    stronglyRealizable P Q lifts x h sh =
      let r = λ (i : Index) → lifts i (x i) (h i) (sh i) in
      (λ i → r i .fst) , (λ i → r i .snd .fst) ,
      (λ i → r i .snd .snd .fst) ,
      (λ t i → r i .snd .snd .snd .fst t) , (λ t i → r i .snd .snd .snd .snd t)

    -- An external barrier, like a runtime asking selected threads
    -- to stop at safe points for garbage collection. During recovery,
    -- unselected components perform the identity transition.
    module Barrier (selected : Index → Type ℓ)
      (dec : (i : Index) → selected i ⊎ (selected i → ⊥)) where

      -- Selection may carry data. Retain the evidence used to choose
      -- the starting observation, which need not be unique.
      ComponentRecovery : (i : Index) {x y z : Category.ob (C i)} →
        (selected i → Part.Observations i x) →
        (selected i → Part.Observations i z) →
        C i [ x , y ] → C i [ y , z ] → Type ℓ
      ComponentRecovery i {y = y} {z} before after f g =
        ((s : selected i) → Σ[ t ∈ selected i ]
          Observed i (before t) (after s) (f ⋆⟨ C i ⟩ g)) ×
        ((selected i → ⊥) →
          Path (Σ[ w ∈ Category.ob (C i) ] C i [ y , w ])
            (z , g) (y , Category.id (C i)))

      synchronize : (Q : (i : Index) → Test (C i)) →
        ((i : Index) → Observability (I i) (Q i)) →
        ((i : Index) {z : Category.ob (C i)} → Q i (Category.id (C i) {z})) →
        ∀ {x y} (f : product C [ x , y ]) (ox : Ready selected x) →
        Σ[ z ∈ Category.ob (product C) ] Σ[ g ∈ product C [ y , z ] ]
        Σ[ oz ∈ Ready selected z ] pointwise C Q g ×
          ((i : Index) → ComponentRecovery i (ox i) (oz i) (f i) (g i))
      synchronize Q obs idSimple {y = y} f ox =
        (λ i → r i .fst) , (λ i → r i .snd .fst) , (λ i → r i .snd .snd .fst) ,
        (λ i → r i .snd .snd .snd .fst) , λ i → r i .snd .snd .snd .snd
        where
        r : (i : Index) → Σ[ z ∈ Category.ob (C i) ] Σ[ g ∈ C i [ y i , z ] ]
          Σ[ oz ∈ (selected i → Part.Observations i z) ]
            Q i g × ComponentRecovery i (ox i) oz (f i) g
        r i with dec i
        ... | inr no = y i , Category.id (C i) ,
          (λ yes → Cubical.Data.Empty.rec (no yes)) , idSimple i ,
          (λ yes → Cubical.Data.Empty.rec (no yes)) , λ _ → refl
        ... | inl yes with extendAlong (I i) {Q i} (obs i)
          (ox i yes .fst) (ox i yes .snd) (f i)
        ... | z , h , g , sg , eq =
          Part.concreteState i z , g , (λ _ → z , refl) , sg ,
          (λ _ → yes , h , eq) , λ no → Cubical.Data.Empty.rec (no yes)
