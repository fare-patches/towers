{-
  Parallel composition uses pointwise transitions. Synchronizing a
  selected family of components leaves every other component idle.
-}
module Towers.Experiments.Parallel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Towers.Bridge
open import Towers.Test

-- TODO Prove that stacking commutes with independent parallel products.
-- Compare stacking the two products with taking the product of the
-- component stacks. Pair the common futures componentwise, even when
-- opposite layers are ahead in different components. With pointwise
-- budgets, show that the comparison also preserves realization and
-- observation points in both directions. See Towers.Skew.Composition.

open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Towers.Straight.Realizability
open import Towers.Straight.Observability using (Observability)
open import Towers.Straight.Return using (extendAlong)

module _ {ℓ} where

  module Components {Index : Type ℓ} (A C : Index → Computation {ℓ})
    (I : (i : Index) → Bridge (A i) (C i)) where
    private module Part (i : Index) = Bridge (I i)

    product : (Index → Computation {ℓ}) → Computation {ℓ}
    product X .Category.ob = (i : Index) → Category.ob (X i)
    product X .Category.Hom[_,_] x y = (i : Index) → X i [ x i , y i ]
    product X .Category.id i = Category.id (X i)
    product X .Category._⋆_ f g i = f i ⋆⟨ X i ⟩ g i
    product X .Category.⋆IdL f = funExt λ i → Category.⋆IdL (X i) (f i)
    product X .Category.⋆IdR f = funExt λ i → Category.⋆IdR (X i) (f i)
    product X .Category.⋆Assoc f g h =
      funExt λ i → Category.⋆Assoc (X i) (f i) (g i) (h i)
    product X .Category.isSetHom = isSetΠ λ i → Category.isSetHom (X i)

    pointwise : (X : Index → Computation {ℓ}) →
      ((i : Index) → Test (X i)) → Test (product X)
    pointwise X P f = (i : Index) → P i (f i)

    productFunctor : (X Y : Index → Computation {ℓ}) →
      ((i : Index) → Functor (X i) (Y i)) → Functor (product X) (product Y)
    productFunctor X Y F .Functor.F-ob x i = F i ⟅ x i ⟆
    productFunctor X Y F .Functor.F-hom f i = Functor.F-hom (F i) (f i)
    productFunctor X Y F .Functor.F-id = funExt λ i → Functor.F-id (F i)
    productFunctor X Y F .Functor.F-seq f g =
      funExt λ i → Functor.F-seq (F i) (f i) (g i)

    independent : Bridge (product A) (product C)
    independent = S.span (product Part.B)
      (productFunctor Part.B A Part.abstractLeg) (productFunctor Part.B C Part.concreteLeg)

    Ready : (Index → Type ℓ) → Category.ob (product C) → Type ℓ
    Ready selected x = (i : Index) → selected i →
      Part.Observations i (x i)

    -- Compare the whole concrete transition along both observation paths.
    Observed : (i : Index) {x z : Category.ob (C i)} →
      Part.Observations i x → Part.Observations i z →
      C i [ x , z ] → Type ℓ
    Observed i (u , p) (v , q) f =
      Σ[ h ∈ Part.B i [ u , v ] ]
        PathP (λ t → C i [ p t , q t ]) (Part.concreteTransition i h) f

  module ComponentLaws {Index : Type ℓ} (A C : Index → Computation {ℓ})
    (I : (i : Index) → Bridge (A i) (C i)) where
    private module Part (i : Index) = Bridge (I i)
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
