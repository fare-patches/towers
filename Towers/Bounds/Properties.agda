{-
  Identity and composition for bounded liveness.
-}
module Towers.Bounds.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Runs.Base
open import Towers.Cuts
open import Towers.Bounds.Base

module _ {ℓ} where
  private
    module Sampling (C : System {ℓ}) (step : Test C)
                    (x : Category.ob C) where
      open Count C step x
      Arr = Σ[ y ∈ Category.ob C ] C [ x , y ]
      along : (T : Tree.Nodes C x) {a b : Arr} → T (a .snd) → a ≡ b → T (b .snd)
      along T t p = subst (λ a → T (a .snd)) p t

      sample : (T : Tree.Nodes C x) → T (Category.id C) →
        Tree.Productive C x step T →
        (n : ℕ) → Σ[ y ∈ Category.ob C ] Σ[ f ∈ C [ x , y ] ]
          Σ[ s ∈ Segment n f ]
          T f × (∀ {z} {u : C [ x , z ]} → At s u → T u)
      sample T i more zero = _ , _ , start , i , λ p → along T i p
      sample T i more (suc n) with sample T i more n
      ... | y , f , s , tf , incl with more f tf
      ... | z , g , pg , tg = z , _ , next s g pg , tg ,
        λ { (inl p) → along T tg p ; (inr at) → incl at }

  module _ {A C : System {ℓ}} (I : Implementation A C) where
    open View I
    open Runs I

    open Bounds I

    boundedLive→live : (P : Test A) (S Q : Test C) →
      BoundedLiveness P Q → LongEnough S Q → Liveness P S
    boundedLive→live P S Q bounded diverges x T i more prefixClosed
      with diverges x T i more
    ... | z , f , tf , qf with bounded x f qf
    ... | y , g , r , eq , pg =
      y , g , prefixClosed (effect g) r (subst T (sym eq) tf) , pg

    countDiverges : (S : Test C) (n : ℕ) → LongEnough S (counted S n)
    countDiverges S n x T i more
      with Sampling.sample C S (concrete x) T i more n
    ... | y , f , s , tf , _ = y , f , tf , s

    boundedStrongLive→strongLive : (P : Test A) (S : Test C) (n : ℕ) →
      BoundedStrongLiveness P S n → StrongLiveness P S
    boundedStrongLive→strongLive P S n b x T i more
      with Sampling.sample C S (concrete x) T i more n
    ... | y , f , s , tf , incl with b x s
    ... | z , g , at , pg = z , g , incl at , pg

  module _ (X : System {ℓ}) where
    open Bounds (idImpl X)

    boundedLiveId : (P : Test X) → BoundedLiveness P P
    boundedLiveId P x f pf = _ , f , Category.id X , Category.⋆IdR X f , pf

    uniformLiveId : (P : ℕ → Test X) → UniformLiveness P P
    uniformLiveId P n = n , boundedLiveId (P n)

  module _ {A M C : System {ℓ}} (U : Implementation A M)
    (L : Implementation M C) where
    private module VU = View U
    private module VL = View L
    private module Upper = Bounds U
    private module Lower = Bounds L
    private module Composite = Bounds (U I⋆ L)

    module _ (P : Test A) (Q : Test M) (R : Test C) where
      boundedLiveCompose :
        Upper.BoundedLiveness P Q → Lower.BoundedLiveness Q R →
        AdmitsCuts L → Composite.BoundedLiveness P R
      boundedLiveCompose hi lo cuts ((x , y) , p) f rf with lo y f rf
      ... | z , g , r , gr , qg with upper (VL.φ ⟅ y ⟆) p
        (Functor.F-hom VL.φ g) qg
        where
        upper : (b : Category.ob M) (e : VU.concrete x ≡ b) →
          (h : M [ b , VL.φ ⟅ z ⟆ ]) → Q h →
          Σ[ m ∈ VU.O.ob ] Σ[ u ∈ VU.O.Hom[ x , m ] ]
          Σ[ v ∈ M [ VU.concrete m , VL.φ ⟅ z ⟆ ] ]
          PathP (λ i → M [ e i , VL.φ ⟅ z ⟆ ]) (VU.effect u ⋆⟨ M ⟩ v) h ×
            P (Functor.F-hom VU.φ u)
        upper b = J (λ c e → (h : M [ c , VL.φ ⟅ z ⟆ ]) → Q h →
          Σ[ m ∈ VU.O.ob ] Σ[ u ∈ VU.O.Hom[ x , m ] ]
          Σ[ v ∈ M [ VU.concrete m , VL.φ ⟅ z ⟆ ] ]
          PathP (λ i → M [ e i , VL.φ ⟅ z ⟆ ]) (VU.effect u ⋆⟨ M ⟩ v) h ×
            P (Functor.F-hom VU.φ u)) (hi x)
      ... | m , u , v , uv , pu with cutAlong L cuts y z g (sym p) refl
        (VU.effect u) v (λ i → uv (~ i))
      ... | w , k , t , kt , q , e =
        ((m , w) , sym q) , ((u , k) , λ i → e (~ i)) , (t ⋆⟨ C ⟩ r) ,
        (sym (Category.⋆Assoc C (VL.effect k) t r) ∙
          cong (λ b → b ⋆⟨ C ⟩ r) kt ∙ gr) , pu
