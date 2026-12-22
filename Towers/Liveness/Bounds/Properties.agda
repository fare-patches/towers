{-
  A bound on fresh work implies eventual progress if every
  productive future can reach the bound. LongEnough expresses
  that extra hypothesis. Repeated progress by one criterion
  may never meet a threshold measured by another.

  To compose uniform bounds, ask the upper layer how much
  middle work suffices, then ask the lower layer how much
  concrete work supplies that much middle work.
-}
module Towers.Liveness.Bounds.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Progress.Base using (Progress)
open import Towers.Progress.Measure
open import Towers.Test using (Test)
open import Towers.Liveness.Base
open import Cubical.Categories.Span.Comma
open import Towers.Liveness.Bounds.Base

open ProgressMeasure using (measure; atLeast)
open Progress using (transˡ)

module _ {ℓ} where
  private
    module _ (C : Computation {ℓ}) (step : Progress C ℓ)
             (x : Category.ob C) where
      open Count C step x
      Arr = Σ[ y ∈ Category.ob C ] C [ x , y ]
      along : (T : AcceptableFuture C x) {a b : Arr} →
        T (a .snd) → a ≡ b → T (b .snd)
      along T t p = subst (λ a → T (a .snd)) p t

      productivePrefix : (T : AcceptableFuture C x) → T (Category.id C) →
        Productive C x step T →
        (n : ℕ) → Σ[ y ∈ Category.ob C ] Σ[ f ∈ C [ x , y ] ]
          Σ[ s ∈ Segment n f ]
          T f × (∀ {z} {u : C [ x , z ]} → At s u → T u)
      productivePrefix T i more zero = _ , _ , start , i , λ p → along T i p
      productivePrefix T i more (suc n) with productivePrefix T i more n
      ... | y , f , s , tf , incl with more f tf
      ... | z , g , pg , tg = z , _ , next s g pg , tg ,
        λ { (inl p) → along T tg p ; (inr at) → incl at }

  -- A segment retains its exact boundaries, even if its composite transition has
  -- another factorization with a different number of steps.
  countDiverges : (C : Computation {ℓ}) (S : Progress C ℓ) (n : ℕ) →
    (x : Category.ob C) (T : AcceptableFuture C x) →
    T (Category.id C) → Productive C x S T →
    Σ[ y ∈ Category.ob C ] Σ[ f ∈ C [ x , y ] ]
      T f × Count.Segment C S x n f
  countDiverges C S n x T i more with productivePrefix C S x T i more n
  ... | y , f , s , tf , _ = y , f , tf , s

  module _ (C : Computation {ℓ}) (atomic : Test C)
           (exclude : ∀ {x} → ContainsAtLeast C atomic 1
             (Category.id C {x}) → ⊥) where
    -- Each step contains a designated occurrence. Keep one per step.
    segment→contains : ∀ {n x y} {f : C [ x , y ]} →
      Count.Segment C (atomicProgress C atomic exclude 0) x n f →
      ContainsAtLeast C atomic n f
    segment→contains Count.start = tt*
    segment→contains (Count.next {n} {f = f} s g step) =
      let a , b , p , h , q , _ , t , e = step
          prev = append C atomic n f p (segment→contains s)
          more = addStep C atomic {n} {f = f ⋆⟨ C ⟩ p} h prev t
          eq = cong (λ u → u ⋆⟨ C ⟩ q) (Category.⋆Assoc C f p h) ∙
               Category.⋆Assoc C f (p ⋆⟨ C ⟩ h) q ∙ cong (λ u → f ⋆⟨ C ⟩ u) e
      in subst (ContainsAtLeast C atomic (suc n)) eq
           (append C atomic (suc n) ((f ⋆⟨ C ⟩ p) ⋆⟨ C ⟩ h) q more)

    atomicDiverges : (n : ℕ) → LongEnough C
      (atomicProgress C atomic exclude 0) (atomicProgress C atomic exclude n)
    atomicDiverges n x T root more
      with countDiverges C (atomicProgress C atomic exclude 0)
        (suc n) x T root more
    ... | y , f , tf , s = y , f , tf , segment→contains s

  module _ {A C : Computation {ℓ}} (I : Implementation A C) where
    open Implementation I

    measured→counted :
      (P : Progress A ℓ) (μ : ProgressMeasure C) (t : ℕ)
      (S : Progress C ℓ) (n : ℕ) →
      (∀ {x y} {f : C [ x , y ]} → Count.Segment C S x (suc n) f →
        suc t ≤ measure μ f) →
      MeasuredStrongLiveness I P μ t S → BoundedStrongLiveness I P S n
    measured→counted P μ t S n long hit x s = hit x s (long s)

    boundedStrongLive→strongLive :
      (P : Progress A ℓ) (S : Progress C ℓ) (n : ℕ) →
      BoundedStrongLiveness I P S n → StrongLiveness I P S
    boundedStrongLive→strongLive P S n b x T i more
      with productivePrefix C S (concreteState x) T i more (suc n)
    ... | y , f , s , tf , incl with b x s
    ... | z , g , at , pg = z , g , incl at , pg

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where

  -- Enough new input eventually accumulates from any current state.
  boundedLive→live : (P : Progress A ℓ) (Q S : Progress C ℓ) →
    BoundedLiveness I P Q →
    LongEnough C S Q → Liveness I P S
  boundedLive→live P Q S live enough ((x , c) , d) T root more
    with enough c T root more
  ... | z , f , tf , q with live x d f q
  ... | y , g , e , eq , pg = ((y , z) , e) , ((g , f) , eq) , tf , pg

  stepBound→live : (P : Progress A ℓ) (Q : Progress C ℓ) →
    BoundedLiveness I P Q → Liveness I P Q
  stepBound→live P Q live =
    boundedLive→live P Q Q live enough
    where
    enough : LongEnough C Q Q
    enough c T root more with more (Category.id C) root
    ... | z , f , q , t = z , f , subst T (Category.⋆IdL C f) t , q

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
         (U : Implementation A M) (L : Implementation M C) where
  private
    module VL = Implementation L

  boundedLiveCompose :
    (P : Progress A ℓ) (Q : Progress M ℓ) (R : Progress C ℓ) →
    BoundedLiveness U P Q → BoundedLiveness L Q R →
    BoundedLiveness (commaCompose U L) P R
  boundedLiveCompose P Q R hi lo ((x , y) , d) r f rf with lo y r f rf
  ... | z , g , s , eq , q with hi x d (VL.abstractTransition g) q
  ... | w , h , e , square , p =
    ((w , z) , e) , ((h , g) , square) , s , eq , p

  uniformLiveCompose :
    (F : Thresholds A) (G : Thresholds M) (H : Thresholds C) →
    UniformLiveness U F G → UniformLiveness L G H →
    UniformLiveness (commaCompose U L) F H
  uniformLiveCompose F G H hi lo n with hi n
  ... | m , upper with lo m
  ... | k , lowerLive = k , boundedLiveCompose (F n) (G m) (H k)
    upper lowerLive

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Categories.Span.Cospan using (module CospanMaps)

-- Only the stronger bound asks for a final observation. The
-- upper account may lag behind the lower one. Stack needs a transition from
-- the lower account to the upper one. We can get one by observing
-- the remaining work from the upper observation we just reached.
-- This is an O → O guarantee. Skew observability starts at R.
open import Towers.Skew.Base as Skew using (SkewImplementation)
open import Towers.Skew.Composition using (module Stack)
open import Towers.Observability using (Observability)
open import Towers.Return using (Trip)

-- Can we use R → O instead? Yes, if we can first reach R along
-- the very run f we have to explain. A realization of the abstract
-- identity may take a different branch (Counterexamples.BranchChoice).
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I
  open Category C using (_⋆_)

  observeAfterResume : {S : Test C} → Skew.Observability I S →
    (o : O.ob) {z : Category.ob C} (f : C [ O.concreteState o , z ]) →
    (r : R.ob) (resume : B [ observeAt o , realizeAt r ]) →
    (rest : C [ R.concreteState r , z ]) →
    concreteTransition resume ⋆ rest ≡ f → Trip O.inducedSpan S o f
  observeAfterResume observe o f r resume rest prefix with observe r rest
  ... | w , g , u , ok , eq = w , (resume B.⋆ g) , u , ok ,
    Functor.F-seq concreteLeg resume g ∙ cong (concreteTransition resume ⋆_) eq ∙
    sym (Category.⋆Assoc C _ rest u) ∙ cong (_⋆ u) prefix

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M) where
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    open Stack U L up down
    open Category M using (_⋆_)

    open CospanMaps M using (companion; companionCompanion)

  -- The upper layer accounts for a prefix of the middle run.
  -- Keep the rest t in the final bridge state. Neither layer
  -- needs to run further to reach an observation point.
  stackBoundedLiveness :
    (P : Progress A ℓ) (Q : Progress M ℓ) (R : Progress C ℓ) →
    SkewBoundedLiveness U P Q → SkewBoundedLiveness L Q R →
    SkewBoundedLiveness stack P R
  stackBoundedLiveness P Q R hi lo (s , r , d , _) prefix f rf
    with lo s prefix f rf
  ... | v , g , e , eq , q with hi r d (L.abstractTransition g) q
  ... | w , h , t , middle , p =
    (((w , v) , L.abstractState v) , companion t .snd) ,
    (((h , g) , cell .fst) , cell .snd) , e , eq , p
    where
    cell = Iso.inv (companionCompanion d t (U.concreteTransition h) (L.abstractTransition g)) middle

  -- The lower answer g supplies fresh middle progress. The upper
  -- answer h may leave a suffix t. Observe t, keeping the new slack
  -- u in the composite point. Extending h cannot undo progress.
  stackBoundedLivenessAtObservation :
    (P : Progress A ℓ) (Q : Progress M ℓ) (R : Progress C ℓ) →
    Observability U.O.inducedSpan up →
    BoundedLivenessAtObservation U P Q → BoundedLivenessAtObservation L Q R →
    BoundedLivenessAtObservation stack P R
  stackBoundedLivenessAtObservation P Q R observe hi lo (s , r , d , _) prefix f rf
    with lo s prefix f rf
  ... | v , g , e , eq , q with hi r d (L.abstractTransition g) q
  ... | o , h , t , middle , p with observe o t
  ... | w , k , u , ok , caught =
    (v , w , u , ok) , buildAbstractRoundtripViaConcrete d u (h U.B.⋆ k) g square ,
    e , eq , subst (Progress.isProgress P) (sym (Functor.F-seq U.abstractLeg h k))
      (Progress.transʳ P (U.abstractTransition h) (U.abstractTransition k) p)
    where
    square : U.concreteTransition (h U.B.⋆ k) ≡ (d ⋆ L.abstractTransition g) ⋆ u
    square = Functor.F-seq U.concreteLeg h k ∙ cong (U.concreteTransition h ⋆_) caught ∙
      sym (Category.⋆Assoc M _ t u) ∙ cong (_⋆ u) (sym middle)
