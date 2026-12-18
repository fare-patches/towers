module Towers.Climbing where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
import Towers.Structural as Structural
open import Towers.Spans

module _ {ℓ} where

 -- Instantiate the two tests independently with the bounds in Figure 1.
 atLeast : {C : Category ℓ ℓ} → (∀ {x y} → C [ x , y ] → ℕ) → ℕ → Test C
 atLeast len n f = Lift _ (n ≤ len f)

 module Properties {A C : Category ℓ ℓ} (I : Implementation A C) where
  open View I

  SplitTotal = Structural.SplitTotal I

  -- The Complete panel quantifies over all transitions.
  IsCompleteForAllTransitions =
    IsComplete (λ _ → Unit* {ℓ}) (λ _ → Unit* {ℓ})

  ProgressPreserving : Test A → Test C → Type ℓ
  ProgressPreserving P Q = ∀ (x : O.ob) {a} (h : A [ Φ ⟅ x ⟆ , a ]) → P h →
    Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ]
      Q (effect f) × P (Functor.F-hom Φ {x} {y} f)

  IsBoundedlyLive : Test A → Test C → Type ℓ
  IsBoundedlyLive P Q = ∀ (x : O.ob) {z} (f : C [ concrete x , z ]) → Q f →
    Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ x , y ] ] Σ[ r ∈ C [ concrete y , z ] ]
      ((effect g ⋆⟨ C ⟩ r) ≡ f) × P (Functor.F-hom Φ {x} {y} g)

  -- A cut inside the meaning of a run must be realizable INSIDE that run.
  -- The suffix need not have the prescribed meaning.
  Cuts = ∀ (x y : O.ob) (g : O.Hom[ x , y ]) {a}
    (u : A [ Φ ⟅ x ⟆ , a ]) (v : A [ a , Φ ⟅ y ⟆ ]) →
    (u ⋆⟨ A ⟩ v) ≡ Functor.F-hom Φ {x} {y} g →
    Σ[ w ∈ O.ob ] Σ[ k ∈ O.Hom[ x , w ] ] Σ[ t ∈ C [ concrete w , concrete y ] ]
      ((effect k ⋆⟨ C ⟩ t) ≡ effect g) ×
      (Σ[ p ∈ Φ ⟅ w ⟆ ≡ a ]
        PathP (λ i → A [ Φ ⟅ x ⟆ , p i ]) (Functor.F-hom Φ {x} {w} k) u)

 module Compose {A M C : Category ℓ ℓ}
                (U : Implementation A M) (L : Implementation M C) where
  module H = View U
  module B = View L
  module D = View (U I⋆ L)
  module High = Properties U
  module Low = Properties L
  module Both = Properties (U I⋆ L)

  total-compose : High.SplitTotal → Low.SplitTotal → Both.SplitTotal
  total-compose = Structural.split-total-compose U L

  complete-all-compose : High.IsCompleteForAllTransitions →
    Low.IsCompleteForAllTransitions → Both.IsCompleteForAllTransitions
  complete-all-compose = Composition.complete-compose U L (λ _ s → s)

  -- Move a factorization across both middle paths, then apply Cuts.
  cutAlong : Low.Cuts → (x y : B.O.ob) (g : B.O.Hom[ x , y ]) →
    ∀ {m n a} (p : B.Φ ⟅ x ⟆ ≡ m) (q : B.Φ ⟅ y ⟆ ≡ n)
    (u : M [ m , a ]) (v : M [ a , n ]) →
    PathP (λ i → M [ p i , q i ]) (Functor.F-hom B.Φ g) (u ⋆⟨ M ⟩ v) →
    Σ[ w ∈ B.O.ob ] Σ[ k ∈ B.O.Hom[ x , w ] ]
    Σ[ t ∈ C [ B.concrete w , B.concrete y ] ]
      ((B.effect k ⋆⟨ C ⟩ t) ≡ B.effect g) ×
      (Σ[ r ∈ B.Φ ⟅ w ⟆ ≡ a ] PathP (λ i → M [ p i , r i ])
        (Functor.F-hom B.Φ k) u)
  cutAlong cuts x y g {m} {n} {a} p q =
    J Goal (λ u v e → cuts x y g u v (sym e)) (λ i → p i , q i)
    where
    Goal : (z : Category.ob M × Category.ob M) →
      (B.Φ ⟅ x ⟆ , B.Φ ⟅ y ⟆) ≡ z → Type ℓ
    Goal (b , c) e = (u : M [ b , a ]) (v : M [ a , c ]) →
      PathP (λ i → M [ e i .fst , e i .snd ])
        (Functor.F-hom B.Φ g) (u ⋆⟨ M ⟩ v) →
      Σ[ w ∈ B.O.ob ] Σ[ k ∈ B.O.Hom[ x , w ] ]
      Σ[ t ∈ C [ B.concrete w , B.concrete y ] ]
        ((B.effect k ⋆⟨ C ⟩ t) ≡ B.effect g) ×
        (Σ[ r ∈ B.Φ ⟅ w ⟆ ≡ a ] PathP (λ i → M [ e i .fst , r i ])
          (Functor.F-hom B.Φ k) u)

  module _ (P : Test A) (Q : Test M) (R : Test C) where
   progress-compose : High.ProgressPreserving P Q → B.IsComplete Q R →
     Both.ProgressPreserving P R
   progress-compose hi lo ((x , y) , p) h ph with hi x h ph
   ... | m , u , qu , pu with liftAlong B.Φ B.j {Q} {R} lo y (sym p)
     (H.effect u) qu
   ... | z , k , rk , q , e =
     ((m , z) , sym q) , ((u , k) , λ i → e (~ i)) , rk , pu

   bounded-compose : High.IsBoundedlyLive P Q → Low.IsBoundedlyLive Q R →
     Low.Cuts → Both.IsBoundedlyLive P R
   bounded-compose hi lo cuts ((x , y) , p) f rf with lo y f rf
   ... | z , g , r , gr , qg with upper (B.Φ ⟅ y ⟆) p
     (Functor.F-hom B.Φ g) qg
     where
     upper : (b : Category.ob M) (e : H.concrete x ≡ b) →
       (h : M [ b , B.Φ ⟅ z ⟆ ]) → Q h →
       Σ[ m ∈ H.O.ob ] Σ[ u ∈ H.O.Hom[ x , m ] ]
       Σ[ v ∈ M [ H.concrete m , B.Φ ⟅ z ⟆ ] ]
       PathP (λ i → M [ e i , B.Φ ⟅ z ⟆ ]) (H.effect u ⋆⟨ M ⟩ v) h ×
         P (Functor.F-hom H.Φ u)
     upper b = J (λ c e → (h : M [ c , B.Φ ⟅ z ⟆ ]) → Q h →
       Σ[ m ∈ H.O.ob ] Σ[ u ∈ H.O.Hom[ x , m ] ]
       Σ[ v ∈ M [ H.concrete m , B.Φ ⟅ z ⟆ ] ]
       PathP (λ i → M [ e i , B.Φ ⟅ z ⟆ ]) (H.effect u ⋆⟨ M ⟩ v) h ×
         P (Functor.F-hom H.Φ u)) (hi x)
   ... | m , u , v , uv , pu with cutAlong cuts y z g (sym p) refl
     (H.effect u) v (λ i → uv (~ i))
   ... | w , k , t , kt , q , e =
     ((m , w) , sym q) , ((u , k) , λ i → e (~ i)) , (t ⋆⟨ C ⟩ r) ,
     (sym (Category.⋆Assoc C (B.effect k) t r) ∙
       cong (λ b → b ⋆⟨ C ⟩ r) kt ∙ gr) , pu

  cuts-compose : High.Cuts → Low.Cuts → Both.Cuts
  cuts-compose hi lo ((x , y) , p) ((z , w) , q) ((f , g) , e) u v uv
    with hi x z f u v uv
  ... | m , h , t , ht , r , a with cutAlong lo y w g (sym p) (sym q)
    (H.effect h) t ((λ i → e (~ i)) ▷ sym ht)
  ... | n , k , l , kl , s , b =
    ((m , n) , sym s) , ((h , k) , λ i → b (~ i)) , l , kl , r , a
