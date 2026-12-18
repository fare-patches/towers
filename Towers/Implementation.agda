module Towers.Implementation where

open import Cubical.Foundations.Prelude
--import Cubical.Foundations.Isomorphism as Iso
import Cubical.Categories.Bifunctor as Bifunctor

open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Function hiding (_∘_)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; assoc; cong-∙)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Functions.Surjection
open import Cubical.Functions.Embedding
open import Cubical.HITs.PropositionalTruncation as Prop
open import Cubical.Data.Sigma
open import Cubical.Data.Empty
open import Cubical.Data.Unit
open import Cubical.Data.Nat using (_+_)
open import Cubical.Categories.Category
open import Cubical.Categories.Isomorphism
open import Cubical.Categories.Morphism
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.EssentialImage
open import Cubical.Categories.Instances.FullSubcategory

private
  variable
    ℓ ℓ' ℓ'' ℓ''' : Level

record Progress (A : Category ℓ ℓ') ℓa :
  Type (ℓ-max (ℓ-suc ℓa) (ℓ-max ℓ ℓ')) where
 field
  isProgress : ∀ {a a'} → A [ a , a' ] → Type ℓa
  idIsNotProgress : ∀ {a} → isProgress (Category.id A {a}) → ⊥
  transˡ : ∀ {a a' a''} → (f : A [ a , a' ]) (g : A [ a' , a'' ])
             → isProgress g → isProgress (f ⋆⟨ A ⟩ g)
  transʳ : ∀ {a a' a''} → (f : A [ a , a' ]) (g : A [ a' , a'' ])
             → isProgress f → isProgress (f ⋆⟨ A ⟩ g)

 isStuttering : ∀ {a b} → A [ a , b ] → Type ℓa
 isStuttering f = isProgress f → ⊥

-- Each property chooses its own tests on transitions.
TransitionTest : Category ℓ ℓ' → (p : Level) →
  Type (ℓ-max (ℓ-max ℓ ℓ') (ℓ-suc p))
TransitionTest C p = ∀ {x y} → C [ x , y ] → Type p

Test : Category ℓ ℓ → Type (ℓ-suc ℓ)
Test {ℓ} C = TransitionTest C ℓ

module Impl {ℓP} (A : Category ℓ ℓ') (C : Category ℓ'' ℓ''') where

 module A = Category A
 module C = Category C

 private
   variable
     a a' a'' : A.ob
     c c' c'' : C.ob

 record Implementation : Type (ℓ-max (ℓ-max ℓ ℓ')
            (ℓ-max (ℓ-max ℓ'' ℓ''') (ℓ-suc ℓP))) where
  constructor span
  field
   -- Present the concrete leg by its fibers over concrete states.
   isObservable : Category.ob C → Type ℓP

  O : Category (ℓ-max ℓ'' ℓP) ℓ'''
  O = FullSubcategory C isObservable

  module O = Category O

  field
   -- Local totality means Φ is full. Earlier drafts of the thesis
   -- incorrectly called this implementation property “fullness”.
   Φ : Functor O A

  private
    variable
      o o' o'' : O.ob

  record IsComplete {p q} (P : TransitionTest A p) (Q : TransitionTest C q)
    : Type (ℓ-max (ℓ-max ℓ ℓ') (ℓ-max (ℓ-max ℓ'' ℓ''')
             (ℓ-max ℓP (ℓ-max p q)))) where
   field
    proof :
     (h : A.Hom[ Φ ⟅ o ⟆  , a' ]) → P h →
        Σ[ o' ∈ O.ob ]
        Σ[ g ∈ O.Hom[ o , o' ] ] (Q g ×
       (Σ[ p ∈ Φ ⟅ o' ⟆ ≡ a' ] PathP (λ i →
         A.Hom[ Φ ⟅ o ⟆ , p i ]) (Φ ⟪ g ⟫) h))

  record IsObservable {q} (Q : TransitionTest C q)
    : Type (ℓ-max (ℓ-max ℓ'' ℓ''') (ℓ-max ℓP q)) where
   field
    proof : (f : C.Hom[ c , c' ]) →
     isObservable c →
      Σ[ c'' ∈ C.ob ]
      Σ[ g   ∈ C.Hom[ c' , c'' ]
        ] isObservable c'' × Q g

private
 variable
  A A' A'' : Category ℓ ℓ

module _ {ℓ} where
 open Impl {ℓ} {ℓ} {ℓ} {ℓ}  {ℓ}
 module _ where
  open Category

  IdImpl : ∀ A → Implementation A A
  IdImpl A .Impl.Implementation.isObservable _ = Unit*
  IdImpl A .Impl.Implementation.Φ = FullInclusion _ _

  _I⋆_ : Implementation A A' → Implementation A' A'' → Implementation A A''
  _I⋆_ {A} {A'} {A''} I₀ I₁ = composite
   where
   module I₀ = Implementation _ _ I₀
   module I₁ = Implementation _ _ I₁

   composite : Implementation _ _
   composite .Impl.Implementation.isObservable o =
     Σ[ o∈ ∈ I₁.isObservable o ] I₀.isObservable (I₁.Φ ⟅ o , o∈ ⟆)
   composite .Impl.Implementation.Φ .Functor.F-ob z = I₀.Φ .Functor.F-ob
     (Functor.F-ob I₁.Φ (z .fst , z .snd .fst) , z .snd .snd)
   composite .Impl.Implementation.Φ .Functor.F-hom x =
     I₀.Φ .Functor.F-hom (I₁.Φ .Functor.F-hom x)
   composite .Impl.Implementation.Φ .Functor.F-id =
     cong (I₀.Φ .Functor.F-hom) (I₁.Φ .Functor.F-id)
     ∙ I₀.Φ .Functor.F-id
   composite .Impl.Implementation.Φ .Functor.F-seq f g =
     cong (I₀.Φ .Functor.F-hom) (I₁.Φ .Functor.F-seq _ _) ∙
     I₀.Φ .Functor.F-seq _ _

 module Composition {A A' A'' : Category ℓ ℓ}
   (I₀ : Implementation A A') (I₁ : Implementation A' A'') where
  module U = Implementation _ _ I₀
  module L = Implementation _ _ I₁
  module T = Implementation _ _ (I₀ I⋆ I₁)

  MiddleCompatible : Test A' → Test A' → Type ℓ
  MiddleCompatible Q R = ∀ {x y} (u : A' [ x , y ]) → Q u → R u

  BottomClosed : Test A'' → Type ℓ
  BottomClosed S = ∀ {x y z} (s : A'' [ x , y ]) (t : A'' [ y , z ]) →
    S s → S t → S (s ⋆⟨ A'' ⟩ t)

  observable-compose : {Q R : Test A'} {S : Test A''} →
    MiddleCompatible Q R → BottomClosed S →
    U.IsObservable Q → L.IsObservable S → L.IsComplete R S → T.IsObservable S
  T.IsObservable.proof
    (observable-compose compatible closed upper lower lower-complete)
    f (lo , up)
    with L.IsObservable.proof lower f lo
  ... | y , s , ly , simple-s
    with U.IsObservable.proof upper
           (Functor.F-hom L.Φ {_ , lo} {y , ly} (f ⋆⟨ A'' ⟩ s)) up
  ... | z , u , uz , simple-u
    with L.IsComplete.proof lower-complete
      {o = y , ly} u (compatible u simple-u)
  ... | (w , lw) , k , simple-k , p , _ =
    w , (s ⋆⟨ A'' ⟩ k) , (lw , subst U.isObservable (sym p) uz) ,
    closed s k simple-s simple-k

  complete-compose : {P : Test A} {Q R : Test A'} {S : Test A''} →
    MiddleCompatible Q R → U.IsComplete P Q → L.IsComplete R S →
    T.IsComplete P S
  T.IsComplete.proof (complete-compose compatible upper lower)
    {o = x , lx , ux} {a' = a} h sh
    with U.IsComplete.proof upper {o = _ , ux} h sh
  ... | (z , uz) , u , su , p , pu
    with L.IsComplete.proof lower {o = x , lx} u (compatible u su)
  ... | (y , ly) , k , sk , q , qu =
    (y , ly , uy) , k , sk , eq
    where
    -- Transport the upper witness along the path of endpoint and effect.
    Witness : (Σ[ b ∈ Category.ob A' ] A' [ L.Φ ⟅ x , lx ⟆ , b ]) → Type _
    Witness (b , v) = Σ[ ub ∈ U.isObservable b ]
      Σ[ r ∈ U.Φ ⟅ b , ub ⟆ ≡ a ]
        PathP (λ i → A [ U.Φ ⟅ _ , ux ⟆ , r i ])
              (Functor.F-hom U.Φ {_ , ux} {b , ub} v) h
    recovered = subst Witness (λ i → q (~ i) , qu (~ i)) (uz , p , pu)
    uy = recovered .fst
    eq = recovered .snd
