module Towers.Climbing where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Completeness

module _ {ℓ} where

 module Properties {A C : Category ℓ ℓ} (I : Implementation A C) where
  open View I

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
  module VU = View U
  module VL = View L
  module Upper = Properties U
  module Lower = Properties L
  module Composite = Properties (U I⋆ L)

  -- Move a factorization across both middle paths, then apply Cuts.
  cutAlong : Lower.Cuts → (x y : VL.O.ob) (g : VL.O.Hom[ x , y ]) →
    ∀ {m n a} (p : VL.Φ ⟅ x ⟆ ≡ m) (q : VL.Φ ⟅ y ⟆ ≡ n)
    (u : M [ m , a ]) (v : M [ a , n ]) →
    PathP (λ i → M [ p i , q i ]) (Functor.F-hom VL.Φ g) (u ⋆⟨ M ⟩ v) →
    Σ[ w ∈ VL.O.ob ] Σ[ k ∈ VL.O.Hom[ x , w ] ]
    Σ[ t ∈ C [ VL.concrete w , VL.concrete y ] ]
      ((VL.effect k ⋆⟨ C ⟩ t) ≡ VL.effect g) ×
      (Σ[ r ∈ VL.Φ ⟅ w ⟆ ≡ a ] PathP (λ i → M [ p i , r i ])
        (Functor.F-hom VL.Φ k) u)
  cutAlong cuts x y g {m} {n} {a} p q =
    J Goal (λ u v e → cuts x y g u v (sym e)) (λ i → p i , q i)
    where
    Goal : (z : Category.ob M × Category.ob M) →
      (VL.Φ ⟅ x ⟆ , VL.Φ ⟅ y ⟆) ≡ z → Type ℓ
    Goal (b , c) e = (u : M [ b , a ]) (v : M [ a , c ]) →
      PathP (λ i → M [ e i .fst , e i .snd ])
        (Functor.F-hom VL.Φ g) (u ⋆⟨ M ⟩ v) →
      Σ[ w ∈ VL.O.ob ] Σ[ k ∈ VL.O.Hom[ x , w ] ]
      Σ[ t ∈ C [ VL.concrete w , VL.concrete y ] ]
        ((VL.effect k ⋆⟨ C ⟩ t) ≡ VL.effect g) ×
        (Σ[ r ∈ VL.Φ ⟅ w ⟆ ≡ a ] PathP (λ i → M [ e i .fst , r i ])
          (Functor.F-hom VL.Φ k) u)

  module _ (P : Test A) (Q : Test M) (R : Test C) where
   progress-compose : Upper.ProgressPreserving P Q → IsComplete L Q R →
     Composite.ProgressPreserving P R
   progress-compose hi lo ((x , y) , p) h ph with hi x h ph
   ... | m , u , qu , pu with liftAlong L {Q} {R} lo y (sym p)
     (VU.effect u) qu
   ... | z , k , rk , q , e =
     ((m , z) , sym q) , ((u , k) , λ i → e (~ i)) , rk , pu

   bounded-compose : Upper.IsBoundedlyLive P Q → Lower.IsBoundedlyLive Q R →
     Lower.Cuts → Composite.IsBoundedlyLive P R
   bounded-compose hi lo cuts ((x , y) , p) f rf with lo y f rf
   ... | z , g , r , gr , qg with upper (VL.Φ ⟅ y ⟆) p
     (Functor.F-hom VL.Φ g) qg
     where
     upper : (b : Category.ob M) (e : VU.concrete x ≡ b) →
       (h : M [ b , VL.Φ ⟅ z ⟆ ]) → Q h →
       Σ[ m ∈ VU.O.ob ] Σ[ u ∈ VU.O.Hom[ x , m ] ]
       Σ[ v ∈ M [ VU.concrete m , VL.Φ ⟅ z ⟆ ] ]
       PathP (λ i → M [ e i , VL.Φ ⟅ z ⟆ ]) (VU.effect u ⋆⟨ M ⟩ v) h ×
         P (Functor.F-hom VU.Φ u)
     upper b = J (λ c e → (h : M [ c , VL.Φ ⟅ z ⟆ ]) → Q h →
       Σ[ m ∈ VU.O.ob ] Σ[ u ∈ VU.O.Hom[ x , m ] ]
       Σ[ v ∈ M [ VU.concrete m , VL.Φ ⟅ z ⟆ ] ]
       PathP (λ i → M [ e i , VL.Φ ⟅ z ⟆ ]) (VU.effect u ⋆⟨ M ⟩ v) h ×
         P (Functor.F-hom VU.Φ u)) (hi x)
   ... | m , u , v , uv , pu with cutAlong cuts y z g (sym p) refl
     (VU.effect u) v (λ i → uv (~ i))
   ... | w , k , t , kt , q , e =
     ((m , w) , sym q) , ((u , k) , λ i → e (~ i)) , (t ⋆⟨ C ⟩ r) ,
     (sym (Category.⋆Assoc C (VL.effect k) t r) ∙
       cong (λ b → b ⋆⟨ C ⟩ r) kt ∙ gr) , pu

  cuts-compose : Upper.Cuts → Lower.Cuts → Composite.Cuts
  cuts-compose hi lo ((x , y) , p) ((z , w) , q) ((f , g) , e) u v uv
    with hi x z f u v uv
  ... | m , h , t , ht , r , a with cutAlong lo y w g (sym p) (sym q)
    (VU.effect h) t ((λ i → e (~ i)) ▷ sym ht)
  ... | n , k , l , kl , s , b =
    ((m , n) , sym s) , ((h , k) , λ i → b (~ i)) , l , kl , r , a
