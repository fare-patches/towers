{-
  Identity and composition for bounded liveness.
-}
module Towers.Liveness.Bounds.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Progress.Atomic using (ContainsAtLeast; addStep)
open import Towers.Liveness.Base
open import Towers.Liveness.Staggered
open import Towers.Liveness.Bounds.Base

module _ {ℓ} where
  private
    module Sampling (C : System {ℓ}) (step : Test C)
                    (x : Category.ob C) where
      open Count C step x
      Arr = Σ[ y ∈ Category.ob C ] C [ x , y ]
      along : (T : AcceptableFuture C x) {a b : Arr} →
        T (a .snd) → a ≡ b → T (b .snd)
      along T t p = subst (λ a → T (a .snd)) p t

      sample : (T : AcceptableFuture C x) → T (Category.id C) →
        Productive C x step T →
        (n : ℕ) → Σ[ y ∈ Category.ob C ] Σ[ f ∈ C [ x , y ] ]
          Σ[ s ∈ Segment n f ]
          T f × (∀ {z} {u : C [ x , z ]} → At s u → T u)
      sample T i more zero = _ , _ , start , i , λ p → along T i p
      sample T i more (suc n) with sample T i more n
      ... | y , f , s , tf , incl with more f tf
      ... | z , g , pg , tg = z , _ , next s g pg , tg ,
        λ { (inl p) → along T tg p ; (inr at) → incl at }

  countDiverges : (C : System {ℓ}) (S : Test C) (n : ℕ) →
    LongEnough C S (counted C S n)
  countDiverges C S n x T i more with Sampling.sample C S x T i more n
  ... | y , f , s , tf , _ = y , f , tf , s

  module _ (C : System {ℓ}) (atomic : Test C) where
    -- Forget the chosen boundaries, retaining the occurrence count.
    segment→contains : ∀ {n x y} {f : C [ x , y ]} →
      Count.Segment C atomic x n f → ContainsAtLeast C atomic n f
    segment→contains Count.start = tt*
    segment→contains (Count.next {n} {f = f} s g step) =
      addStep C atomic {n} {f = f} g (segment→contains s) step

    atomicDiverges : (n : ℕ) → LongEnough C atomic (ContainsAtLeast C atomic n)
    atomicDiverges n x T root more with countDiverges C atomic n x T root more
    ... | y , f , tf , s = y , f , tf , segment→contains s

  module _ {A C : System {ℓ}} (I : Implementation A C) where
    open View I

    boundedStrongLive→strongLive : (P : Test A) (S : Test C) (n : ℕ) →
      BoundedStrongLiveness I P S n → StrongLiveness I P S
    boundedStrongLive→strongLive P S n b x T i more
      with Sampling.sample C S (concrete x) T i more n
    ... | y , f , s , tf , incl with b x s
    ... | z , g , at , pg = z , g , incl at , pg

module _ {ℓ} {A C : System {ℓ}} (I : Implementation A C) where

  -- Enough new input eventually accumulates from any current state.
  boundedLive→live : (P : Test A) (Q S : Test C) →
    BoundedLiveness I P Q →
    LongEnough C S Q → Liveness I P S
  boundedLive→live P Q S live enough ((x , c) , d) T root more
    with enough c T root more
  ... | z , f , tf , q with live x d f q
  ... | y , g , e , eq , pg = ((y , z) , e) , ((g , f) , eq) , tf , pg

  stepBound→live : (P : Test A) (Q : Test C) →
    BoundedLiveness I P Q → Liveness I P Q
  stepBound→live P Q live =
    boundedLive→live P Q Q live enough
    where
    enough : LongEnough C Q Q
    enough c T root more with more (Category.id C) root
    ... | z , f , q , t = z , f , subst T (Category.⋆IdL C f) t , q

module _ {ℓ} (C : System {ℓ}) where
  boundedLiveId : (Q : Test C) → StableUnderPrepending C Q →
    BoundedLiveness (idImpl C) Q Q
  boundedLiveId Q extend x d f q = _ , (d ⋆⟨ C ⟩ f) , Category.id C ,
    sym (Category.⋆IdR C _) , extend d f q

  uniformLiveId : (Q : ℕ → Test C) →
    (∀ n → StableUnderPrepending C (Q n)) → UniformLiveness (idImpl C) Q Q
  uniformLiveId Q extend n = n , boundedLiveId (Q n) (extend n)

module _ {ℓ} {A M C : System {ℓ}}
         (U : Implementation A M) (L : Implementation M C) where
  private
    module VL = View L

  boundedLiveCompose : (P : Test A) (Q : Test M) (R : Test C) →
    BoundedLiveness U P Q → BoundedLiveness L Q R →
    BoundedLiveness (staggered U L) P R
  boundedLiveCompose P Q R hi lo ((x , y) , d) r f rf with lo y r f rf
  ... | z , g , s , eq , q with hi x d (Functor.F-hom VL.φ g) q
  ... | w , h , e , square , p =
    ((w , z) , e) , ((h , g) , square) , s , eq , p

  uniformLiveCompose : (F : ℕ → Test A) (G : ℕ → Test M) (H : ℕ → Test C) →
    UniformLiveness U F G → UniformLiveness L G H →
    UniformLiveness (staggered U L) F H
  uniformLiveCompose F G H hi lo n with hi n
  ... | m , upper with lo m
  ... | k , lowerLive = k , boundedLiveCompose (F n) (G m) (H k)
    upper lowerLive
