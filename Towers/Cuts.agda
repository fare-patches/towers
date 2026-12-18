{-
  An abstract factorization determines a requested prefix. Realize it
  inside the given concrete transition, with no constraint on the
  meaning of the remaining suffix.
-}
module Towers.Cuts where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation

module _ {ℓ} where
  module _ {A C : System {ℓ}} (I : Implementation A C) where
    open View I
    AdmitsCuts : Type ℓ
    AdmitsCuts = ∀ (x y : O.ob) (g : O.Hom[ x , y ]) {a}
      (u : A [ Φ ⟅ x ⟆ , a ]) (v : A [ a , Φ ⟅ y ⟆ ]) →
      (u ⋆⟨ A ⟩ v) ≡ Functor.F-hom Φ {x} {y} g →
      Σ[ w ∈ O.ob ] Σ[ k ∈ O.Hom[ x , w ] ]
        Σ[ t ∈ C [ concrete w , concrete y ] ]
        ((effect k ⋆⟨ C ⟩ t) ≡ effect g) ×
        (Σ[ p ∈ Φ ⟅ w ⟆ ≡ a ]
          PathP (λ i → A [ Φ ⟅ x ⟆ , p i ]) (Functor.F-hom Φ {x} {w} k) u)

  cutsId : (X : System {ℓ}) → AdmitsCuts (idImpl X)
  cutsId X x y f u v p = _ , u , v , p , refl , refl

  module _ {M C : System {ℓ}} (L : Implementation M C) where
    private module VL = View L

    -- Move the factorization across both middle paths before cutting.
    cutAlong : AdmitsCuts L → (x y : VL.O.ob) (g : VL.O.Hom[ x , y ]) →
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

  module _ {A M C : System {ℓ}} (U : Implementation A M)
    (L : Implementation M C) where
    private module VU = View U

    cutsCompose : AdmitsCuts U → AdmitsCuts L → AdmitsCuts (U I⋆ L)
    cutsCompose hi lo ((x , y) , p) ((z , w) , q) ((f , g) , e) u v uv
      with hi x z f u v uv
    ... | m , h , t , ht , r , a with cutAlong L lo y w g (sym p) (sym q)
      (VU.effect h) t ((λ i → e (~ i)) ▷ sym ht)
    ... | n , k , l , kl , s , b =
      ((m , n) , sym s) , ((h , k) , λ i → b (~ i)) , l , kl , r , a
