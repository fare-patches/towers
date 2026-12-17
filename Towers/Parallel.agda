module Towers.Parallel where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Climbing

open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Sum using (_⊎_; inl; inr)

module _ {ℓ} where
 open Impl {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ}

 module Parallel {Index : Type ℓ} (A C : Index → Category ℓ ℓ)
   (I : (i : Index) → Implementation (A i) (C i)) where
  module Part (i : Index) = Implementation _ _ (I i)

  product : (Index → Category ℓ ℓ) → Category ℓ ℓ
  product X .Category.ob = (i : Index) → Category.ob (X i)
  product X .Category.Hom[_,_] x y = (i : Index) → X i [ x i , y i ]
  product X .Category.id i = Category.id (X i)
  product X .Category._⋆_ f g i = f i ⋆⟨ X i ⟩ g i
  product X .Category.⋆IdL f = funExt λ i → Category.⋆IdL (X i) (f i)
  product X .Category.⋆IdR f = funExt λ i → Category.⋆IdR (X i) (f i)
  product X .Category.⋆Assoc f g h = funExt λ i → Category.⋆Assoc (X i) (f i) (g i) (h i)
  product X .Category.isSetHom = isSetΠ λ i → Category.isSetHom (X i)

  independent : Implementation (product A) (product C)
  independent .Impl.Implementation.isObservable x = (i : Index) → Part.isObservable i (x i)
  independent .Impl.Implementation.isSimpleA-hom f = (i : Index) → Part.isSimpleA-hom i (f i)
  independent .Impl.Implementation.isSimpleC-hom f = (i : Index) → Part.isSimpleC-hom i (f i)
  independent .Impl.Implementation.Φ .Functor.F-ob (x , ox) i = Part.Φ i ⟅ x i , ox i ⟆
  independent .Impl.Implementation.Φ .Functor.F-hom {x , ox} {y , oy} f i =
    Functor.F-hom (Part.Φ i) {x i , ox i} {y i , oy i} (f i)
  independent .Impl.Implementation.Φ .Functor.F-id {x , ox} =
    funExt λ i → Functor.F-id (Part.Φ i) {x i , ox i}
  independent .Impl.Implementation.Φ .Functor.F-seq {x , ox} {y , oy} {z , oz} f g =
    funExt λ i → Functor.F-seq (Part.Φ i) {x i , ox i} {y i , oy i} {z i , oz i} (f i) (g i)

  module All = Implementation _ _ independent

  recover : ((i : Index) → Part.IsObservable i) → All.IsObservable
  All.IsObservable.proof (recover obs) {c' = y} f ox =
    (λ i → r i .fst) , (λ i → r i .snd .fst) ,
    (λ i → r i .snd .snd .fst) , (λ i → r i .snd .snd .snd)
    where
    r : (i : Index) → Σ[ z ∈ Category.ob (C i) ] Σ[ g ∈ C i [ y i , z ] ] Part.isObservable i z × Part.isSimpleC-hom i g
    r = λ i → Impl.Implementation.IsObservable.proof (obs i) (f i) (ox i)

  complete : ((i : Index) → Part.IsComplete i) → All.IsComplete
  All.IsComplete.proof (complete lifts) {o = x , ox} {a' = a} h sh =
    ((λ i → r i .fst .fst) , (λ i → r i .fst .snd)) ,
    (λ i → r i .snd .fst) , (λ i → r i .snd .snd .fst) ,
    (λ t i → r i .snd .snd .snd .fst t) , (λ t i → r i .snd .snd .snd .snd t)
    where
    r : (i : Index) → Σ[ z ∈ Part.O.ob i ] Σ[ g ∈ C i [ x i , z .fst ] ] Part.isSimpleC-hom i g ×
      (Σ[ p ∈ Part.Φ i ⟅ z ⟆ ≡ a i ] PathP (λ t → A i [ Part.Φ i ⟅ x i , ox i ⟆ , p t ]) (Functor.F-hom (Part.Φ i) {x i , ox i} {z} g) (h i))
    r = λ i → Impl.Implementation.IsComplete.proof (lifts i) {o = x i , ox i} (h i) (sh i)

  -- A kernel may request a decidable subset of components. The others
  -- remain at the very same state and perform the identity effect.
  module Barrier (selected : Index → Type ℓ)
    (dec : (i : Index) → selected i ⊎ (selected i → ⊥)) where
   Ready : Category.ob (product C) → Type ℓ
   Ready x = (i : Index) → selected i → Part.isObservable i (x i)

   synchronize : ((i : Index) → Part.IsObservable i) →
     ((i : Index) {z : Category.ob (C i)} → Part.isSimpleC-hom i (Category.id (C i) {z})) →
     ∀ {x y} (f : product C [ x , y ]) → Ready x →
     Σ[ z ∈ Category.ob (product C) ] Σ[ g ∈ product C [ y , z ] ]
       Ready z × All.isSimpleC-hom g × ((i : Index) → (selected i → ⊥) →
         Path (Σ[ w ∈ Category.ob (C i) ] C i [ y i , w ]) (z i , g i) (y i , Category.id (C i)))
   synchronize obs ids {y = y} f ox =
     (λ i → r i .fst) , (λ i → r i .snd .fst) , (λ i → r i .snd .snd .fst) ,
     (λ i → r i .snd .snd .snd .fst) , λ i → r i .snd .snd .snd .snd
     where
     r : (i : Index) → Σ[ z ∈ Category.ob (C i) ] Σ[ g ∈ C i [ y i , z ] ]
       (selected i → Part.isObservable i z) × Part.isSimpleC-hom i g ×
       ((selected i → ⊥) → Path (Σ[ w ∈ Category.ob (C i) ] C i [ y i , w ]) (z , g) (y i , Category.id (C i)))
     r i with dec i
     ... | inr no = y i , Category.id (C i) , (λ yes → Cubical.Data.Empty.rec (no yes)) , ids i , λ _ → refl
     ... | inl yes with Impl.Implementation.IsObservable.proof (obs i) (f i) (ox i yes)
     ... | z , g , oz , sg = z , g , (λ _ → oz) , sg , λ no → Cubical.Data.Empty.rec (no yes)
