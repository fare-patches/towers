{-
  StrongStepLiveness composes when the two layers agree on
  what counts as an intermediate step. Each time the lower layer
  completes one such step, we can invoke it again. The upper layer
  thus sees an execution made of the very steps it expects.

  For StrongLiveness the lower layer may report any intermediate
  progress. The upper layer must accept those transitions as steps,
  even if they group several intermediate instructions together.
  The lower layer may also leave concrete slack if we only ask for
  ordinary Liveness of the straight composite.

  With ordinary Liveness in both layers, the upper layer may
  account for only part of an intermediate transition. The layers
  may never synchronize again (Examples.Parity). Skew composition
  lets us keep the outstanding intermediate work in the bridge.
-}
module Towers.Straight.Liveness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (compPathP-diagonal)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Straight.Base
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Categories.Span.Cospan using (module CospanMaps)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Towers.Test using (Test)
open import Towers.Skew.Base using (SkewImplementation)
open import Towers.Skew.Composition using (module Stack)
import Towers.Skew.Liveness as Skew
open import Towers.Liveness public
open ProgressMeasure using (moreThan)

module _ {ℓ} {A C : Computation {ℓ}} (I : StraightImplementation A C) where
  open FromPoints I (λ x → x) public

open Progress using (isProgress; transˡ)

module _ {ℓ} (X : Computation {ℓ}) where
  -- The first progressing step suffices for the identity.
  stronglyLiveId : (P : Progress X ℓ) → StrongLiveness (idImpl X) P (isProgress P)
  stronglyLiveId P x T i more with more (Category.id X) i
  ... | y , g , pg , tg = y , g , subst T (Category.⋆IdL X g) tg , pg

private
  module _ {ℓ} {A M C : Computation {ℓ}} (U : StraightImplementation A M)
           (L : StraightImplementation M C)
           (P : Test A) (Q : Test M) (R : Test C) where
    module VU = Bridge U
    module VL = Bridge L

    -- A transition from the lower interpretation may start at a state
    -- only path-equal to the initial concrete state of the upper layer.
    module At (x : VU.B.ob) where
      Result : ∀ {m} → VU.concreteState x ≡ m → AcceptablePrefixes M m → Type ℓ
      Result {m} p T =
        Σ[ u ∈ VU.B.ob ] Σ[ h ∈ VU.B.Hom[ x , u ] ]
        Σ[ v ∈ M [ m , VU.concreteState u ] ]
          PathP (λ i → M [ p i , VU.concreteState u ]) (VU.concreteTransition h) v ×
          T v × P (VU.abstractTransition h)

      exact : (T : AcceptablePrefixes M (VU.concreteState x)) →
        Accomplishment U P x T → Result refl T
      exact T (u , h , t , ph) = u , h , VU.concreteTransition h , refl , t , ph

      strong : StrongStepLivenessAt U P Q x → ∀ {m} (p : VU.concreteState x ≡ m)
        (T : AcceptablePrefixes M m) → T (Category.id M) → Productive M _ Q T →
        Result p T
      strong hi = J (λ m p → (T : AcceptablePrefixes M m) → T (Category.id M) →
        Productive M _ Q T → Result p T)
        (λ T r n → exact T (hi T r n))

    -- Each member of S keeps the lower bridge run that accounts
    -- for an acceptable concrete prefix in T. To extend it by one
    -- intermediate step, apply the lower guarantee to the remaining
    -- concrete execution (Tail). This makes S productive.
    module IntermediateFutures (x : VL.B.ob)
      (T : AcceptablePrefixes C (VL.concreteState x))
      (root : T (Category.id C))
      (next : Productive C _ R T) where
      F = VL.abstractLeg
      -- Use equality of endpoint/transition pairs so we can transport the
      -- upper bridge evidence without assuming it is unique.
      Arr = Σ[ m ∈ Category.ob M ] M [ F ⟅ x ⟆ , m ]
      image : (y : VL.B.ob) → VL.B.Hom[ x , y ] → Arr
      image y f = F ⟅ y ⟆ , Functor.F-hom F {x} {y} f

      S : AcceptablePrefixes M (F ⟅ x ⟆)
      S {m} u = Σ[ y ∈ VL.B.ob ] Σ[ f ∈ VL.B.Hom[ x , y ] ]
        T (VL.concreteTransition f) × (image y f ≡ (m , u))

      start : S (Category.id M)
      start = x , Category.id VL.B ,
        subst T (sym (Functor.F-id VL.concreteLeg {x})) root ,
         (λ i → _ , Functor.F-id F {x} i)

      Tail : (y : VL.B.ob) → VL.B.Hom[ x , y ] →
        AcceptablePrefixes C (VL.concreteState y)
      Tail y f g = T (VL.concreteTransition f ⋆⟨ C ⟩ g)

      here : ∀ y f → T (VL.concreteTransition f) → Tail y f (Category.id C)
      here y f = subst T (sym (Category.⋆IdR C (VL.concreteTransition f)))

      more : ∀ y f → Productive C _ R (Tail y f)
      more y f g t with next (VL.concreteTransition f ⋆⟨ C ⟩ g) t
      ... | z , h , rh , th = z , h , rh ,
        subst T (Category.⋆Assoc C (VL.concreteTransition f) g h) th

      step : (∀ y f → T (VL.concreteTransition f) → Accomplishment L Q y (Tail y f)) →
        Productive M _ Q S
      step hit u (y , f , tf , eq) with hit y f tf
      ... | z , g , tg , qg = subst Extend eq
        (F ⟅ z ⟆ , Functor.F-hom F {y} {z} g , qg ,
          (z , (f ⋆⟨ VL.B ⟩ g) , subst T (sym (Functor.F-seq VL.concreteLeg f g)) tg ,
            (λ i → _ , Functor.F-seq F {x} {y} {z} f g i)))
        where
        Extend : Arr → Type ℓ
        Extend (m , v) = Σ[ n ∈ Category.ob M ] Σ[ w ∈ M [ m , n ] ]
          Q w × S (v ⋆⟨ M ⟩ w)

      -- The upper layer selects a prefix in S. Its membership
      -- supplies the matching lower run for the straight composite.
      finish : ∀ u (p : VU.concreteState u ≡ F ⟅ x ⟆) → At.Result u p S →
        Accomplishment (U I⋆ L) P ((u , x) , p) T
      finish u p (w , h , v , e , (y , g , tg , eq) , ph) =
        ((w , y) , sym (cong fst eq)) ,
        ((h , g) , compPathP-diagonal (λ i j → M [ p i , eq (~ j) .fst ])
          e (λ i → eq (~ i) .snd)) ,
        tg , ph

    -- Only the lower layer needs to restart. The upper guarantee
    -- is used once, at the given starting point.
    composeAt : (u : VU.B.ob) (x : VL.B.ob) (p : VU.concreteState u ≡ VL.abstractState x) →
      StrongStepLivenessAt U P Q u → StrongStepLiveness L Q R →
      StrongStepLivenessAt (U I⋆ L) P R ((u , x) , p)
    composeAt u x p hi lo T root next =
      finish u p (At.strong u hi p S start
        (step λ y f tf → lo y (Tail y f) (here y f tf) (more y f)))
      where open IntermediateFutures x T root next

module _ {ℓ} {A M C : Computation {ℓ}} (U : StraightImplementation A M)
         (L : StraightImplementation M C)
         (P : Test A) (Q : Test M) (R : Test C) where
  -- P and R select abstract and concrete steps. Q is both the
  -- accomplishment of the lower layer and the step of the upper.
  strongStepLivenessCompose :
    StrongStepLiveness U P Q → StrongStepLiveness L Q R →
    StrongStepLiveness (U I⋆ L) P R
  strongStepLivenessCompose hi lo ((u , x) , p) = composeAt U L P Q R u x p (hi u) lo

module _ {ℓ} {A M C : Computation {ℓ}} (U : StraightImplementation A M)
         (L : StraightImplementation M C)
         (P : Progress A ℓ) (Q : Progress M ℓ) where
  -- Every intermediate transition supplied by the lower layer
  -- must be an admissible boundary for the upper layer.
  stronglyLiveCompose : (R : Test C) →
    StrongLiveness U P (isProgress Q) → StrongLiveness L Q R →
    StrongLiveness (U I⋆ L) P R
  stronglyLiveCompose = strongStepLivenessCompose U L (isProgress P) (isProgress Q)

  -- Carry the concrete slack in the lower layer during the proof,
  -- then put it back on the composite.
  liveCompose : (R : Progress C ℓ) →
    StrongLiveness U P (isProgress Q) → Liveness L Q R → Liveness (U I⋆ L) P R
  liveCompose R hi lo ((((u , x) , p) , c) , r) T root more
    with composeAt U (From.withSlack L (λ y → y)) (isProgress P) (isProgress Q) (isProgress R) u ((x , c) , r) p
      (hi u) lo T root more
  ... | ((w , ((z , b) , s)) , path) , ((h , ((g , f) , low)) , match) , tf , ph =
    ((((w , z) , path) , b) , s) , ((((h , g) , match) , f) , low) , tf , ph

module _ {ℓ} (C : Computation {ℓ}) (Q : Progress C ℓ) where
  -- Any progressing transition serves as its own first step.
  liveId : Liveness (idImpl C) Q Q
  liveId = strong→live (idImpl C) Q Q (isProgress Q)
    (λ f p → _ , f , Category.id C , p , sym (Category.⋆IdR C f)) (stronglyLiveId C Q)

module _ {ℓ} (C : Computation {ℓ}) where
  -- The final boundary already accounts for the entire measured run.
  measuredStrongLiveId :
    (μ : ProgressMeasure C) (t : ℕ) (S : Test C) →
    MeasuredStrongLiveness (idImpl C) (moreThan μ t) μ t S
  measuredStrongLiveId μ t S x {f = f} s pf = _ , f , Count.last C S x s , lift pf

  -- The same amount of work suffices on both sides.
  boundedLiveId : (Q : Progress C ℓ) →
    BoundedLiveness (idImpl C) Q Q
  boundedLiveId Q x d f q = _ , (d ⋆⟨ C ⟩ f) , Category.id C ,
    sym (Category.⋆IdR C _) , transˡ Q d f q

  -- Every goal keeps its own bound.
  uniformLiveId : (Q : ℕ → Progress C ℓ) →
    UniformLiveness (idImpl C) Q Q
  uniformLiveId Q n = n , boundedLiveId (Q n)

-- For the skew stack the upper layer need only be live from its
-- realization points. The lower layer must be live from every
-- bridge state, as it is for a live straight implementation.
module _ {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M)
         (L : SkewImplementation M C) (up down : Test M) where
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    open Stack U L up down
    open CospanMaps M using (companion; companionCompanion)

  stackLiveness :
    (P : Progress A ℓ) (Q : Progress M ℓ) (R : Progress C ℓ) →
    Skew.Liveness U P Q → Liveness L.bridgeSpan Q R →
    Skew.Liveness stack P R
  stackLiveness P Q R hi lo (((rL , rU , d , _) , c) , r) T root more
    with composeAt (From.withSlack U.bridgeSpan U.realizeAt)
      (From.withSlack L.bridgeSpan (λ y → y)) (isProgress P) (isProgress Q) (isProgress R)
      ((U.realizeAt rU , L.R.abstractState rL) , d) ((L.realizeAt rL , c) , r)
      refl (hi ((rU , L.R.abstractState rL) , d)) lo T root more
  ... | ((((w , m) , e) , ((z , b) , s)) , path) ,
        ((((h , u) , upper) , ((g , f) , low)) , match) , tf , ph =
    -- Transport the remaining intermediate work to the endpoint
    -- reached by the lower layer. That endpoint is our common future.
    let t , square = subst (λ a → Σ[ t ∈ M [ U.concreteState w , a .fst ] ]
          (d ⋆⟨ M ⟩ a .snd) ≡ (U.concreteTransition h ⋆⟨ M ⟩ t))
          (λ i → path i , match i) (e , upper)
        cell = Iso.inv (companionCompanion d t (U.concreteTransition h)
          (L.abstractTransition g)) square
    in (((((w , z) , L.abstractState z) , companion t .snd) , b) , s) ,
       (((((h , g) , cell .fst) , cell .snd) , f) , low) , tf , ph
