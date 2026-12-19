{-
  Compose strong liveness by matching effects exactly. Apply the
  same proof to staggered observations to carry the residual effects.
-}
module Towers.Liveness.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Liveness.Staggered
open import Towers.Paths
open import Towers.Liveness.Base

module _ {ℓ} where

  module _ {A C : System {ℓ}} (I : Implementation A C) where
    step→strong : (atomic P : Test A) (S : Test C) →
      (∀ {x y} (f : A [ x , y ]) → atomic f → P f) →
      StrongLiveness I atomic S → StrongLiveness I P S
    step→strong atomic P S sub b x T i more with b x T i more
    ... | y , g , tg , ag = y , g , tg , sub _ ag

  module _ (X : System {ℓ}) where
    stronglyLiveId : (P : Test X) → StrongLiveness (idImpl X) P P
    stronglyLiveId P x T i more with more (Category.id X) i
    ... | y , g , pg , tg = y , g , subst T (Category.⋆IdL X g) tg , pg

  module _ {A M C : System {ℓ}} (U : Implementation A M)
           (L : Implementation M C)
           (P : Test A) (Q : Test M) (R : Test C) where
    private
      module VU = View U
      module VL = View L

      -- A run rooted at the lower interpretation may start at a state
      -- only path-equal to the upper concrete source.
      module At (x : VU.O.ob) where
        Result : ∀ {m} → VU.concrete x ≡ m → AcceptableFuture M m → Type ℓ
        Result {m} p T =
          Σ[ u ∈ VU.O.ob ] Σ[ h ∈ VU.O.Hom[ x , u ] ]
          Σ[ v ∈ M [ m , VU.concrete u ] ]
            PathP (λ i → M [ p i , VU.concrete u ]) (VU.effect h) v ×
            T v × P (Functor.F-hom VU.φ h)

        exact : (T : AcceptableFuture M (VU.concrete x)) →
          Hit U P x T → Result refl T
        exact T (u , h , t , ph) = u , h , VU.effect h , refl , t , ph

        strong : StrongLiveness U P Q → ∀ {m} (p : VU.concrete x ≡ m)
          (T : AcceptableFuture M m) → T (Category.id M) → Productive M _ Q T →
          Result p T
        strong hi = J (λ m p → (T : AcceptableFuture M m) → T (Category.id M) →
          Productive M _ Q T → Result p T)
          (λ T r n → exact T (hi x T r n))

      module Image (x : VL.O.ob) (T : AcceptableFuture C (VL.concrete x))
                   (root : T (Category.id C))
                   (next : Productive C _ R T) where
        F = VL.φ
        -- Use equality of endpoint/transition pairs so we can transport the
        -- upper observation evidence without assuming it is unique.
        Arr = Σ[ m ∈ Category.ob M ] M [ F ⟅ x ⟆ , m ]
        image : (y : VL.O.ob) → VL.O.Hom[ x , y ] → Arr
        image y f = F ⟅ y ⟆ , Functor.F-hom F {x} {y} f

        S : AcceptableFuture M (F ⟅ x ⟆)
        S {m} u = Σ[ y ∈ VL.O.ob ] Σ[ f ∈ VL.O.Hom[ x , y ] ]
          T (VL.effect f) × (image y f ≡ (m , u))

        start : S (Category.id M)
        start = x , Category.id VL.O ,
          subst T (sym (Functor.F-id VL.j {x})) root ,
           (λ i → _ , Functor.F-id F {x} i)

        Tail : (y : VL.O.ob) → VL.O.Hom[ x , y ] →
          AcceptableFuture C (VL.concrete y)
        Tail y f g = T (VL.effect f ⋆⟨ C ⟩ g)

        here : ∀ y f → T (VL.effect f) → Tail y f (Category.id C)
        here y f = subst T (sym (Category.⋆IdR C (VL.effect f)))

        more : ∀ y f → Productive C _ R (Tail y f)
        more y f g t with next (VL.effect f ⋆⟨ C ⟩ g) t
        ... | z , h , rh , th = z , h , rh ,
          subst T (Category.⋆Assoc C (VL.effect f) g h) th

        step : (∀ y f → T (VL.effect f) → Hit L Q y (Tail y f)) →
          Productive M _ Q S
        step hit u (y , f , tf , eq) with hit y f tf
        ... | z , g , tg , qg = subst Extend eq
          (F ⟅ z ⟆ , Functor.F-hom F {y} {z} g , qg ,
            (z , (f ⋆⟨ VL.O ⟩ g) , subst T (sym (Functor.F-seq VL.j f g)) tg ,
              (λ i → _ , Functor.F-seq F {x} {y} {z} f g i)))
          where
          Extend : Arr → Type ℓ
          Extend (m , v) = Σ[ n ∈ Category.ob M ] Σ[ w ∈ M [ m , n ] ]
            Q w × S (v ⋆⟨ M ⟩ w)

        finish : ∀ u (p : VU.concrete u ≡ F ⟅ x ⟆) → At.Result u p S →
          Hit (U I⋆ L) P ((u , x) , p) T
        finish u p (w , h , v , e , (y , g , tg , eq) , ph) =
          ((w , y) , sym (cong fst eq)) ,
          ((h , g) , stitch M p (sym (cong fst eq)) e (λ i → eq (~ i) .snd)) ,
          tg , ph

    stronglyLiveCompose :
      StrongLiveness U P Q → StrongLiveness L Q R →
      StrongLiveness (U I⋆ L) P R
    stronglyLiveCompose hi lo ((u , x) , p) T root next =
      finish u p (At.strong u hi p S start
        (step λ y f tf → lo y (Tail y f) (here y f tf) (more y f)))
      where open Image x T root next

module _ {ℓ} {A M C : System {ℓ}}
         (U : Implementation A M) (L : Implementation M C)
         (P : Test A) (Q : Test M) (R : Test C) where
  private
    module VU = View U
    module VL = View L

  -- The run proof for exact boundaries applies to states that already
  -- include the lag. Reattach the middle residual at the matched target.
  liveCompose :
    Liveness U P Q → Liveness L Q R →
    Liveness (staggered U L) P R
  liveCompose hi lo ((((x , y) , d) , c) , r) T root more
    with stronglyLiveCompose (staggered U (idImpl M))
      (staggered L (idImpl C)) P Q R hi lo
      ((((x , VL.φ ⟅ y ⟆) , d) , ((y , c) , r)) , refl) T root more
  ... | ((((w , m) , e) , ((z , b) , s)) , path) ,
        ((((h , u) , up) , ((g , f) , low)) , match) , tf , ph =
    let end = subst (λ a → Σ[ t ∈ M [ VU.concrete w , a .fst ] ]
                    (d ⋆⟨ M ⟩ a .snd) ≡ (VU.effect h ⋆⟨ M ⟩ t))
                    (λ i → path i , match i) (e , up)
    in ((((w , z) , end .fst) , b) , s)
       , ((((h , g) , end .snd) , f) , low) , tf , ph

module _ {ℓ} {A C : System {ℓ}} (I : Implementation A C) where
  open View I

  -- Extend a prefix by its residual and one fresh step. Stability
  -- ensures that the combined extension still passes the step test.
  strong→live : (P : Test A) (Q : Test C) → StableUnderPrepending C Q →
    StrongLiveness I P Q → Liveness I P Q
  strong→live P Q extend strong ((x , c) , d) T root more =
    finish (strong x Prefix start next)
    where
    Prefix : AcceptableFuture C (concrete x)
    Prefix {y} g =
      Σ[ z ∈ Category.ob C ] Σ[ f ∈ C [ c , z ] ] Σ[ e ∈ C [ y , z ] ]
        T f × ((d ⋆⟨ C ⟩ f) ≡ (g ⋆⟨ C ⟩ e))

    start : Prefix (Category.id C)
    start = c , Category.id C , d , root ,
      Category.⋆IdR C d ∙ sym (Category.⋆IdL C d)

    next : Productive C (concrete x) Q Prefix
    next g (z , f , e , tf , p) with more f tf
    ... | w , h , q , th =
      w , (e ⋆⟨ C ⟩ h) , extend e h q ,
      w , (f ⋆⟨ C ⟩ h) , Category.id C , th ,
      (sym (Category.⋆Assoc C d f h) ∙ cong (λ u → u ⋆⟨ C ⟩ h) p ∙
       Category.⋆Assoc C g e h ∙ sym (Category.⋆IdR C _))

    finish : Hit I P x Prefix →
      Hit (staggered I (idImpl C)) P ((x , c) , d) T
    finish (y , g , (z , f , e , tf , p) , pg) =
      ((y , z) , e) , ((g , f) , p) , tf , pg

module _ {ℓ} (C : System {ℓ}) (Q : Test C) where
  liveId : StableUnderPrepending C Q → Liveness (idImpl C) Q Q
  liveId extend = strong→live (idImpl C) Q Q extend (stronglyLiveId C Q)
