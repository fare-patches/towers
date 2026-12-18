{-
  Identity and composition for bounded liveness.
-}
module Towers.Bounds.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Cuts
open import Towers.Bounds.Base

module _ {ℓ} where

  module _ (X : System {ℓ}) where
    open Bounds (idImpl X)

    boundedId : (P : Test X) → BoundedLiveness P P
    boundedId P x f pf = _ , f , Category.id X , Category.⋆IdR X f , pf

    uniformId : (P : ℕ → Test X) → Uniform P P
    uniformId P n = n , boundedId (P n)

  module _ {A M C : System {ℓ}} (U : Implementation A M)
    (L : Implementation M C) where
    private module VU = View U
    private module VL = View L
    private module Upper = Bounds U
    private module Lower = Bounds L
    private module Composite = Bounds (U I⋆ L)

    module _ (P : Test A) (Q : Test M) (R : Test C) where
      boundedCompose : Upper.BoundedLiveness P Q → Lower.BoundedLiveness Q R →
        AdmitsCuts L → Composite.BoundedLiveness P R
      boundedCompose hi lo cuts ((x , y) , p) f rf with lo y f rf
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
      ... | m , u , v , uv , pu with cutAlong L cuts y z g (sym p) refl
        (VU.effect u) v (λ i → uv (~ i))
      ... | w , k , t , kt , q , e =
        ((m , w) , sym q) , ((u , k) , λ i → e (~ i)) , (t ⋆⟨ C ⟩ r) ,
        (sym (Category.⋆Assoc C (VL.effect k) t r) ∙
          cong (λ b → b ⋆⟨ C ⟩ r) kt ∙ gr) , pu
