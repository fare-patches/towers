module Towers.Lifting where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Climbing

module _ {ℓ} where
 open Impl {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ}

 module Lifting {A C : Category ℓ ℓ} (I : Implementation A C) where
  open Implementation _ _ I
  open Properties I
  IsTotal = Total

  -- Cofullness (effect-blindness) fixes BOTH representations.
  -- Like IsComplete, this supplies witnesses without truncation.
  IsCofull = (x y : O.ob) (h : A [ Φ ⟅ x ⟆ , Φ ⟅ y ⟆ ]) →
    Σ[ f ∈ O.Hom[ x , y ] ] Functor.F-hom Φ {x} {y} f ≡ h

  IsStronglyComplete = IsTotal × IsCofull

  -- Identities between equal meanings require transport in Cubical Agda.
  Convertible = (x y : O.ob) (p : Φ ⟅ x ⟆ ≡ Φ ⟅ y ⟆) →
    Σ[ f ∈ O.Hom[ x , y ] ] Functor.F-hom Φ {x} {y} f ≡
      subst (λ a → A [ Φ ⟅ x ⟆ , a ]) p (Category.id A)

  cofull→convertible : IsCofull → Convertible
  cofull→convertible full x y p = full x y (subst (λ a → A [ Φ ⟅ x ⟆ , a ]) p (Category.id A))
  -- The extra power of cofullness over unrestricted completeness is
  -- conversion between representations, with identity abstract effect.
  private
   whisker : ∀ {a b c} (f : A [ a , b ]) (p : b ≡ c) →
     (f ⋆⟨ A ⟩ subst (λ d → A [ b , d ]) p (Category.id A)) ≡
       subst (λ d → A [ a , d ]) p f
   whisker {a} {b} f = J (λ c p →
     (f ⋆⟨ A ⟩ subst (λ d → A [ b , d ]) p (Category.id A)) ≡
       subst (λ d → A [ a , d ]) p f)
     (cong (λ t → f ⋆⟨ A ⟩ t) (substRefl {B = λ d → A [ b , d ]} (Category.id A)) ∙
      Category.⋆IdR A f ∙ sym (substRefl {B = λ d → A [ a , d ]} f))

  complete-convertible→cofull : Unrestricted → Convertible → IsCofull
  complete-convertible→cofull comp convert x y h
    with Impl.Implementation.IsComplete.proof comp {o = x} h tt*
  ... | z , f , _ , p , q with convert z y p
  ... | g , r = (f ⋆⟨ C ⟩ g) , (Functor.F-seq Φ {x} {z} {y} f g ∙
    cong (λ t → Functor.F-hom Φ {x} {z} f ⋆⟨ A ⟩ t) r ∙
    whisker (Functor.F-hom Φ {x} {z} f) p ∙ fromPathP q)


  strong→complete : IsStronglyComplete → Unrestricted
  Impl.Implementation.IsComplete.proof (strong→complete (total , full)) {o = x} {a' = a} h _
    with total a
  ... | y , p = subst (λ b → (u : A [ Φ ⟅ x ⟆ , b ]) →
      Σ[ z ∈ O.ob ] Σ[ f ∈ O.Hom[ x , z ] ] Unit* {ℓ} ×
        (Σ[ q ∈ Φ ⟅ z ⟆ ≡ b ] PathP (λ i → A [ Φ ⟅ x ⟆ , q i ]) (Functor.F-hom Φ {x} {z} f) u))
      p (λ u → y , full x y u .fst , tt* , refl , full x y u .snd) h

  -- Weak completeness allows overshoot by an abstract simple arrow.
  IsWeaklyComplete = (x : O.ob) {a : Category.ob A} (h : A [ Φ ⟅ x ⟆ , a ]) →
    Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ x , y ] ] Σ[ k ∈ A [ a , Φ ⟅ y ⟆ ] ]
      isSimpleA-hom k × (Functor.F-hom Φ {x} {y} g ≡ (h ⋆⟨ A ⟩ k))

  complete→weak : (∀ {a} → isSimpleA-hom (Category.id A {a})) →
    Unrestricted → IsWeaklyComplete
  complete→weak ids realize x h with Impl.Implementation.IsComplete.proof realize {o = x} h tt*
  ... | y , g , _ , p , q = y , g , subst goal (λ i → p i , q i)
    (Category.id A , ids , sym (Category.⋆IdR A _))
    where
    goal : (Σ[ a ∈ Category.ob A ] A [ Φ ⟅ x ⟆ , a ]) → Type ℓ
    goal (a , u) = Σ[ k ∈ A [ a , Φ ⟅ y ⟆ ] ]
      isSimpleA-hom k × (Functor.F-hom Φ {x} {y} g ≡ (u ⋆⟨ A ⟩ k))

 module LiftingComposition {A M C : Category ℓ ℓ} (U : Implementation A M) (L : Implementation M C) where
  module H = Lifting U
  module B = Lifting L
  module D = Lifting (U I∘ L)
  module Upper = Implementation _ _ U
  module Lower = Implementation _ _ L

  cofull-compose : H.IsCofull → B.IsCofull → D.IsCofull
  cofull-compose hi lo (x , lx , ux) (y , ly , uy) h with hi (_ , ux) (_ , uy) h
  ... | u , p with lo (x , lx) (y , ly) u
  ... | f , q = f , cong (Functor.F-hom Upper.Φ {_ , ux} {_ , uy}) q ∙ p

  strong-compose : H.IsStronglyComplete → B.IsStronglyComplete → D.IsStronglyComplete
  strong-compose (a , b) (c , d) = Compose.total-compose U L a c , cofull-compose b d


  -- An overshoot allowed by L must remain visible to U, and its
  -- interpretation must be allowed as extra work at the top.
  AcceptsOvershoot = (m : Upper.O.ob) {n : Category.ob M}
    (v : M [ m .fst , n ]) → Lower.isSimpleA-hom v →
      Σ[ un ∈ Upper.isObservable n ] Upper.isSimpleA-hom
        (Functor.F-hom Upper.Φ {m} {n , un} v)

  ClosedOvershoot = ∀ {a b c} (u : A [ a , b ]) (v : A [ b , c ]) →
    Upper.isSimpleA-hom u → Upper.isSimpleA-hom v → Upper.isSimpleA-hom (u ⋆⟨ A ⟩ v)

  weak-compose : AcceptsOvershoot → ClosedOvershoot →
    H.IsWeaklyComplete → B.IsWeaklyComplete → D.IsWeaklyComplete
  weak-compose accept closed hi lo (x , lx , ux) h with hi (_ , ux) h
  ... | m , u , k , sk , pu with lo (x , lx) u
  ... | y , g , v , sv , pg with accept m v sv
  ... | uy , sw = (y .fst , y .snd , uy) , g , (k ⋆⟨ A ⟩ w) , closed k w sk sw ,
    (cong (Functor.F-hom Upper.Φ {_ , ux} {_ , uy}) pg ∙
     Functor.F-seq Upper.Φ {_ , ux} {m} {_ , uy} u v ∙
     cong (λ e → e ⋆⟨ A ⟩ w) pu ∙ Category.⋆Assoc A h k w)
    where
    w = Functor.F-hom Upper.Φ {m} {_ , uy} v
