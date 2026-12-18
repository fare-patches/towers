module Towers.Climbing where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.HLevels using (isPropΣ)
open import Cubical.Data.Unit
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Spans
import Towers.Structural as Structural
open import Towers.Structural using (IsSound; module FromImplementation)

module _ {ℓ} where
 open Impl {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ}

 Test : Category ℓ ℓ → Type (ℓ-suc ℓ)
 Test C = ∀ {x y} → C [ x , y ] → Type ℓ

 -- Instantiate the two tests independently with the bounds in Figure 1.
 atLeast : ∀ {C} → (∀ {x y} → C [ x , y ] → ℕ) → ℕ → Test C
 atLeast len n f = Lift _ (n ≤ len f)

 anySteps : ∀ {A C} → Implementation A C → Implementation A C
 anySteps J = record J
   { isSimpleA-hom = λ _ → Unit* ; isSimpleC-hom = λ _ → Unit* }

 module Properties {A C : Category ℓ ℓ} (I : Implementation A C) where
  open Implementation _ _ I

  SplitTotal = Structural.SplitTotal (asSpan I)

  -- The Complete panel quantifies over all abstract arrows, without a budget.
  IsCompleteForAllTransitions = Impl.Implementation.IsComplete (anySteps I)

  ProgressPreserving : Test A → Test C → Type ℓ
  ProgressPreserving P Q = ∀ (x : O.ob) {a} (h : A [ Φ ⟅ x ⟆ , a ]) → P h →
    Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ] Q f × P (Functor.F-hom Φ {x} {y} f)

  -- This stronger obligation realizes the requested progress transition.
  LiftsProgress : Test A → Test C → Type ℓ
  LiftsProgress P Q = ∀ (x : O.ob) {a} (h : A [ Φ ⟅ x ⟆ , a ]) → P h →
    Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ] Q f ×
      (Σ[ p ∈ Φ ⟅ y ⟆ ≡ a ]
        PathP (λ i → A [ Φ ⟅ x ⟆ , p i ]) (Functor.F-hom Φ {x} {y} f) h)

  IsBoundedlyLive : Test A → Test C → Type ℓ
  IsBoundedlyLive P Q = ∀ (x : O.ob) {z} (f : C [ x .fst , z ]) → Q f →
    Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ x , y ] ] Σ[ r ∈ C [ y .fst , z ] ]
      ((g ⋆⟨ C ⟩ r) ≡ f) × P (Functor.F-hom Φ {x} {y} g)

  -- A cut inside the meaning of a run must be realizable INSIDE that run.
  -- The suffix need not have the prescribed meaning.
  Cuts = ∀ (x y : O.ob) (g : O.Hom[ x , y ]) {a}
    (u : A [ Φ ⟅ x ⟆ , a ]) (v : A [ a , Φ ⟅ y ⟆ ]) →
    (u ⋆⟨ A ⟩ v) ≡ Functor.F-hom Φ {x} {y} g →
    Σ[ w ∈ O.ob ] Σ[ k ∈ O.Hom[ x , w ] ] Σ[ t ∈ C [ w .fst , y .fst ] ]
      ((k ⋆⟨ C ⟩ t) ≡ g) ×
      (Σ[ p ∈ Φ ⟅ w ⟆ ≡ a ]
        PathP (λ i → A [ Φ ⟅ x ⟆ , p i ]) (Functor.F-hom Φ {x} {w} k) u)

 module Compose {A M C : Category ℓ ℓ}
                (U : Implementation A M) (L : Implementation M C) where
  module H = Implementation _ _ U
  module B = Implementation _ _ L
  module D = Implementation _ _ (U I⋆ L)
  module High = Properties U
  module Low = Properties L
  module Both = Properties (U I⋆ L)

  sound-compose : IsSound (asSpan U) → IsSound (asSpan L) →
    IsSound (asSpan (U I⋆ L))
  sound-compose hi lo = FromImplementation.sound (U I⋆ L) λ c →
    isPropΣ (FromImplementation.unique L lo c)
      (λ v → FromImplementation.unique U hi (B.Φ ⟅ c , v ⟆))

  total-compose : High.SplitTotal → Low.SplitTotal → Both.SplitTotal
  total-compose = Bridge.total U L

  complete-all-compose : High.IsCompleteForAllTransitions →
    Low.IsCompleteForAllTransitions → Both.IsCompleteForAllTransitions
  Impl.Implementation.IsComplete.proof (complete-all-compose hi lo) =
    Impl.Implementation.IsComplete.proof (Composition.complete-compose
      (anySteps U) (anySteps L) (λ _ s → s) hi lo)

  module _ (P : Test A) (Q : Test M) (R : Test C) where
   private
    Result : (x : B.O.ob) (ux : H.isObservable (B.Φ ⟅ x ⟆)) →
      (Σ[ m ∈ Category.ob M ] M [ B.Φ ⟅ x ⟆ , m ]) → Type ℓ
    Result x ux (m , u) = Σ[ um ∈ H.isObservable m ]
      P (Functor.F-hom H.Φ {_ , ux} {m , um} u)

   progress-compose : High.ProgressPreserving P Q → Low.LiftsProgress Q R →
                     Both.ProgressPreserving P R
   progress-compose hi lo (x , lx , ux) h ph with hi (_ , ux) h ph
   ... | (m , um) , u , qu , pu with lo (x , lx) u qu
   ... | (y , ly) , k , rk , p , pk =
     (y , ly , z .fst) , k , rk , z .snd
     where
     z = subst (Result (x , lx) ux) (λ i → p (~ i) , pk (~ i)) (um , pu)

   bounded-compose : High.IsBoundedlyLive P Q → Low.IsBoundedlyLive Q R →
     Low.Cuts →
                     Both.IsBoundedlyLive P R
   bounded-compose hi lo cuts (x , lx , ux) f rf with lo (x , lx) f rf
   ... | y , g , r , gr , qg
     with hi (_ , ux) (Functor.F-hom B.Φ {x , lx} {y} g) qg
   ... | (m , um) , u , v , uv , pu with cuts (x , lx) y g u v uv
   ... | (w , lw) , k , t , kt , p , pk =
     (w , lw , z .fst) , k , (t ⋆⟨ C ⟩ r) ,
     (sym (Category.⋆Assoc C k t r) ∙ cong (λ b → b ⋆⟨ C ⟩ r) kt ∙ gr) , z .snd
     where
     z = subst (Result (x , lx) ux) (λ i → p (~ i) , pk (~ i)) (um , pu)

  cuts-compose : High.Cuts → Low.Cuts → Both.Cuts
  cuts-compose hi lo (x , lx , ux) (y , ly , uy) g {a} u v uv
    with hi (_ , ux) (_ , uy) (Functor.F-hom B.Φ {x , lx} {y , ly} g) u v uv
  ... | (m , um) , h , j , hj , p , ph with lo (x , lx) (y , ly) g h j hj
  ... | (w , lw) , k , t , kt , q , qk =
    (w , lw , z .fst) , k , t , kt , z .snd
    where
    Good : (Σ[ n ∈ Category.ob M ] M [ B.Φ ⟅ x , lx ⟆ , n ]) → Type ℓ
    Good (n , b) = Σ[ un ∈ H.isObservable n ] Σ[ r ∈ H.Φ ⟅ n , un ⟆ ≡ a ]
      PathP (λ i → A [ H.Φ ⟅ _ , ux ⟆ , r i ])
        (Functor.F-hom H.Φ {_ , ux} {n , un} b) u
    z = subst Good (λ i → q (~ i) , qk (~ i)) (um , p , ph)

  lifts-compose : (P : Test A) (Q : Test M) (R : Test C) →
    High.LiftsProgress P Q → Low.LiftsProgress Q R → Both.LiftsProgress P R
  lifts-compose P Q R hi lo x h ph =
    Impl.Implementation.IsComplete.proof
      (Composition.complete-compose U′ L′ (λ _ s → s) hi′ lo′) {o = x} h ph
    where
    U′ : Implementation A M
    U′ = record U { isSimpleA-hom = P ; isSimpleC-hom = Q }
    L′ : Implementation M C
    L′ = record L { isSimpleA-hom = Q ; isSimpleC-hom = R }
    hi′ : Impl.Implementation.IsComplete U′
    Impl.Implementation.IsComplete.proof hi′ {o = y} = hi y
    lo′ : Impl.Implementation.IsComplete L′
    Impl.Implementation.IsComplete.proof lo′ {o = y} = lo y
