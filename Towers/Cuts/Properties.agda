{-
  An abstract factorization determines a requested prefix. Realize it
  inside the given concrete transition, with no constraint on the
  meaning of the remaining suffix.
-}
module Towers.Cuts.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation

open import Towers.Cuts.Base

module _ {ℓ} where
  cutsId : (X : System {ℓ}) → AdmitsCuts (idImpl X)
  cutsId X x y f u v p = _ , u , v , p , refl , refl

  module _ {M C : System {ℓ}} (L : Implementation M C) where
    private module VL = View L

    -- Move the factorization across both middle paths before cutting.
    cutAlong : AdmitsCuts L → (x y : VL.O.ob) (g : VL.O.Hom[ x , y ]) →
      ∀ {m n a} (p : VL.φ ⟅ x ⟆ ≡ m) (q : VL.φ ⟅ y ⟆ ≡ n)
      (u : M [ m , a ]) (v : M [ a , n ]) →
      PathP (λ i → M [ p i , q i ]) (Functor.F-hom VL.φ g) (u ⋆⟨ M ⟩ v) →
      Σ[ w ∈ VL.O.ob ] Σ[ k ∈ VL.O.Hom[ x , w ] ]
      Σ[ t ∈ C [ VL.concrete w , VL.concrete y ] ]
        ((VL.effect k ⋆⟨ C ⟩ t) ≡ VL.effect g) ×
        (Σ[ r ∈ VL.φ ⟅ w ⟆ ≡ a ] PathP (λ i → M [ p i , r i ])
          (Functor.F-hom VL.φ k) u)
    cutAlong cuts x y g {m} {n} {a} p q =
      J Goal (λ u v e → cuts x y g u v (sym e)) (λ i → p i , q i)
      where
      Goal : (z : Category.ob M × Category.ob M) →
        (VL.φ ⟅ x ⟆ , VL.φ ⟅ y ⟆) ≡ z → Type ℓ
      Goal (b , c) e = (u : M [ b , a ]) (v : M [ a , c ]) →
        PathP (λ i → M [ e i .fst , e i .snd ])
          (Functor.F-hom VL.φ g) (u ⋆⟨ M ⟩ v) →
        Σ[ w ∈ VL.O.ob ] Σ[ k ∈ VL.O.Hom[ x , w ] ]
        Σ[ t ∈ C [ VL.concrete w , VL.concrete y ] ]
          ((VL.effect k ⋆⟨ C ⟩ t) ≡ VL.effect g) ×
          (Σ[ r ∈ VL.φ ⟅ w ⟆ ≡ a ] PathP (λ i → M [ e i .fst , r i ])
            (Functor.F-hom VL.φ k) u)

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
