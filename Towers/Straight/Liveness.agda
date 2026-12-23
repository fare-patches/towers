{-
  In a straight implementation every bridge state can serve as
  the starting point for another run. Each time the lower layer
  makes progress in the intermediate computation, we can apply its
  liveness guarantee again, as often as the upper layer needs.

  Strong liveness composes by span composition. For ordinary
  liveness the intermediate computation may already have run ahead.
  The comma composite remembers that outstanding work.
-}
module Towers.Straight.Liveness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (compPathP-diagonal)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Straight.Base
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sum using (inl)
open import Cubical.Categories.Span.Comma
open import Towers.Liveness public
open ProgressMeasure using (atLeast)

module _ {ℓ} {A C : Computation {ℓ}} (I : StraightImplementation A C) where
  open FromPoints I (λ x → x) public

open Progress using (isProgress; transˡ)

module _ {ℓ} where

  module _ (X : Computation {ℓ}) where
    stronglyLiveId : (P : Progress X ℓ) → StrongLiveness (idImpl X) P P
    stronglyLiveId P x T i more with more (Category.id X) i
    ... | y , g , pg , tg = y , g , subst T (Category.⋆IdL X g) tg , pg

  module _ {A M C : Computation {ℓ}} (U : StraightImplementation A M)
           (L : StraightImplementation M C)
           (P : Progress A ℓ) (Q : Progress M ℓ) (R : Progress C ℓ) where
    private
      module VU = Bridge U
      module VL = Bridge L

      -- A transition from the lower interpretation may start at a state
      -- only path-equal to the initial concrete state of the upper layer.
      module At (x : VU.B.ob) where
        Result : ∀ {m} → VU.concreteState x ≡ m → AcceptableFuture M m → Type ℓ
        Result {m} p T =
          Σ[ u ∈ VU.B.ob ] Σ[ h ∈ VU.B.Hom[ x , u ] ]
          Σ[ v ∈ M [ m , VU.concreteState u ] ]
            PathP (λ i → M [ p i , VU.concreteState u ]) (VU.concreteTransition h) v ×
            T v × isProgress P (VU.abstractTransition h)

        exact : (T : AcceptableFuture M (VU.concreteState x)) →
          Hit U P x T → Result refl T
        exact T (u , h , t , ph) = u , h , VU.concreteTransition h , refl , t , ph

        strong : StrongLiveness U P Q → ∀ {m} (p : VU.concreteState x ≡ m)
          (T : AcceptableFuture M m) → T (Category.id M) → Productive M _ Q T →
          Result p T
        strong hi = J (λ m p → (T : AcceptableFuture M m) → T (Category.id M) →
          Productive M _ Q T → Result p T)
          (λ T r n → exact T (hi x T r n))

      module ObservedFutures (x : VL.B.ob)
        (T : AcceptableFuture C (VL.concreteState x))
        (root : T (Category.id C))
        (next : Productive C _ R T) where
        F = VL.abstractLeg
        -- Use equality of endpoint/transition pairs so we can transport the
        -- upper observation evidence without assuming it is unique.
        Arr = Σ[ m ∈ Category.ob M ] M [ F ⟅ x ⟆ , m ]
        image : (y : VL.B.ob) → VL.B.Hom[ x , y ] → Arr
        image y f = F ⟅ y ⟆ , Functor.F-hom F {x} {y} f

        S : AcceptableFuture M (F ⟅ x ⟆)
        S {m} u = Σ[ y ∈ VL.B.ob ] Σ[ f ∈ VL.B.Hom[ x , y ] ]
          T (VL.concreteTransition f) × (image y f ≡ (m , u))

        start : S (Category.id M)
        start = x , Category.id VL.B ,
          subst T (sym (Functor.F-id VL.concreteLeg {x})) root ,
           (λ i → _ , Functor.F-id F {x} i)

        Tail : (y : VL.B.ob) → VL.B.Hom[ x , y ] →
          AcceptableFuture C (VL.concreteState y)
        Tail y f g = T (VL.concreteTransition f ⋆⟨ C ⟩ g)

        here : ∀ y f → T (VL.concreteTransition f) → Tail y f (Category.id C)
        here y f = subst T (sym (Category.⋆IdR C (VL.concreteTransition f)))

        more : ∀ y f → Productive C _ R (Tail y f)
        more y f g t with next (VL.concreteTransition f ⋆⟨ C ⟩ g) t
        ... | z , h , rh , th = z , h , rh ,
          subst T (Category.⋆Assoc C (VL.concreteTransition f) g h) th

        step : (∀ y f → T (VL.concreteTransition f) → Hit L Q y (Tail y f)) →
          Productive M _ Q S
        step hit u (y , f , tf , eq) with hit y f tf
        ... | z , g , tg , qg = subst Extend eq
          (F ⟅ z ⟆ , Functor.F-hom F {y} {z} g , qg ,
            (z , (f ⋆⟨ VL.B ⟩ g) , subst T (sym (Functor.F-seq VL.concreteLeg f g)) tg ,
              (λ i → _ , Functor.F-seq F {x} {y} {z} f g i)))
          where
          Extend : Arr → Type ℓ
          Extend (m , v) = Σ[ n ∈ Category.ob M ] Σ[ w ∈ M [ m , n ] ]
            isProgress Q w × S (v ⋆⟨ M ⟩ w)

        finish : ∀ u (p : VU.concreteState u ≡ F ⟅ x ⟆) → At.Result u p S →
          Hit (U I⋆ L) P ((u , x) , p) T
        finish u p (w , h , v , e , (y , g , tg , eq) , ph) =
          ((w , y) , sym (cong fst eq)) ,
          ((h , g) , compPathP-diagonal (λ i j → M [ p i , eq (~ j) .fst ])
            e (λ i → eq (~ i) .snd)) ,
          tg , ph

    stronglyLiveCompose :
      StrongLiveness U P Q → StrongLiveness L Q R →
      StrongLiveness (U I⋆ L) P R
    stronglyLiveCompose hi lo ((u , x) , p) T root next =
      finish u p (At.strong u hi p S start
        (step λ y f tf → lo y (Tail y f) (here y f tf) (more y f)))
      where open ObservedFutures x T root next

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : StraightImplementation A M) (L : StraightImplementation M C)
         (P : Progress A ℓ) (Q : Progress M ℓ) (R : Progress C ℓ) where
  private
    module VU = Bridge U
    module VL = Bridge L

  -- The proof for exact boundaries applies to states that already
  -- include the slack. Reattach the intermediate residual at the matched target.
  liveCompose :
    Liveness U P Q → Liveness L Q R →
    Liveness (commaCompose U L) P R
  liveCompose hi lo ((((x , y) , d) , c) , r) T root more
    with stronglyLiveCompose (commaCompose U (idImpl M))
      (commaCompose L (idImpl C)) P Q R hi lo
      ((((x , VL.abstractState y) , d) , ((y , c) , r)) , refl) T root more
  ... | ((((w , m) , e) , ((z , b) , s)) , path) ,
        ((((h , u) , up) , ((g , f) , low)) , match) , tf , ph =
    let end = subst (λ a → Σ[ t ∈ M [ VU.concreteState w , a .fst ] ]
                    (d ⋆⟨ M ⟩ a .snd) ≡ (VU.concreteTransition h ⋆⟨ M ⟩ t))
                    (λ i → path i , match i) (e , up)
    in ((((w , z) , end .fst) , b) , s)
       , ((((h , g) , end .snd) , f) , low) , tf , ph

module _ {ℓ} (C : Computation {ℓ}) (Q : Progress C ℓ) where
  liveId : Liveness (idImpl C) Q Q
  liveId = strong→live (idImpl C) Q Q (stronglyLiveId C Q)

module _ {ℓ} (C : Computation {ℓ}) where
  measuredStrongLiveId :
    (μ : ProgressMeasure C) (t : ℕ) (S : Progress C ℓ) →
    MeasuredStrongLiveness (idImpl C) (atLeast μ t) μ t S
  measuredStrongLiveId μ t S x {f = f} s pf = _ , f , last s , lift pf
    where
    last : ∀ {n y} {u : C [ x , y ]}
      (t : Count.Segment C S x n u) →
      Count.At C S x t u
    last Count.start = refl
    last (Count.next _ _ _) = inl refl

  boundedLiveId : (Q : Progress C ℓ) →
    BoundedLiveness (idImpl C) Q Q
  boundedLiveId Q x d f q = _ , (d ⋆⟨ C ⟩ f) , Category.id C ,
    sym (Category.⋆IdR C _) , transˡ Q d f q

  uniformLiveId : (Q : ℕ → Progress C ℓ) →
    UniformLiveness (idImpl C) Q Q
  uniformLiveId Q n = n , boundedLiveId (Q n)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : StraightImplementation A M) (L : StraightImplementation M C) where
  private
    module VL = Bridge L

  boundedLiveCompose :
    (P : Progress A ℓ) (Q : Progress M ℓ) (R : Progress C ℓ) →
    BoundedLiveness U P Q → BoundedLiveness L Q R →
    BoundedLiveness (commaCompose U L) P R
  boundedLiveCompose P Q R hi lo ((x , y) , d) r f rf with lo y r f rf
  ... | z , g , s , eq , q with hi x d (VL.abstractTransition g) q
  ... | w , h , e , square , p =
    ((w , z) , e) , ((h , g) , square) , s , eq , p

  uniformLiveCompose :
    (F : ℕ → Progress A ℓ) (G : ℕ → Progress M ℓ) (H : ℕ → Progress C ℓ) →
    UniformLiveness U F G → UniformLiveness L G H →
    UniformLiveness (commaCompose U L) F H
  uniformLiveCompose F G H hi lo n with hi n
  ... | m , upper with lo m
  ... | k , lowerLive = k , boundedLiveCompose (F n) (G m) (H k)
    upper lowerLive
