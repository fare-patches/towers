{-
  Independent computations can run side by side. To observe them,
  let each finish its own outstanding work and report the results
  together. Realization works the same way in the other direction.

  We can stack two parallel layers or stack each component separately
  and then run the stacks in parallel. Both orders keep the same
  bridge runs, common futures and crossing points, including evidence
  that each component stayed within its own budget.

  The two orders also agree for straight implementations. But when
  layers must synchronize, both orders can lose observation and
  realization. See Towers.Examples.Parallel.

  We model independent runs. We impose no scheduling policy,
  no shared memory and no order between events of different components.
-}
module Towers.Appendix.Parallel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivΠCod)
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Foundations.HLevels using (isSet×; isOfHLevelPathP')
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Product using (ΠC; Π-intro; πC)
import Cubical.Categories.Span.Base as S
open import Towers.Bridge
open import Towers.Test
import Towers.Return as Return
open import Towers.Skew.Base as K using (SkewImplementation)
open import Towers.Skew.Composition using (module Stack)
import Towers.Skew.Interpretability as Sound
open import Towers.Straight.Realizability using (StrongRealizability)
open import Towers.Straight.Observability using (Observability)
open import Towers.Straight.Return using (extendAlong)

module _ {ℓ} {Index : Type ℓ} where
  -- Each transition specifies one run per component. A component
  -- may remain idle while the others advance.
  product : (Index → Computation {ℓ}) → Computation {ℓ}
  product = ΠC Index

  -- Each component pays for its own slack. A shared budget or a
  -- constraint on the order of events would be a different test.
  pointwise : (X : Index → Computation {ℓ}) →
    ((i : Index) → Test (X i)) → Test (product X)
  pointwise X P f = (i : Index) → P i (f i)

  -- Pair states and runs separately in each component.
  independent : {A C : Index → Computation {ℓ}} →
    ((i : Index) → Bridge (A i) (C i)) → Bridge (product A) (product C)
  independent {A} {C} I = S.span (product B)
    (Π-intro Index A (λ i → Bridge.abstractLeg (I i) ∘F πC Index B i))
    (Π-intro Index C (λ i → Bridge.concreteLeg (I i) ∘F πC Index B i))
    where B = λ i → Bridge.B (I i)

  -- A crossing of the product requires the same direction of
  -- crossing in every component, possibly with different advances.
  parallel : {A C : Index → Computation {ℓ}} →
    ((i : Index) → SkewImplementation (A i) (C i)) →
    SkewImplementation (product A) (product C)
  parallel I .SkewImplementation.bridgeSpan = independent (λ i → SkewImplementation.bridgeSpan (I i))
  parallel I .SkewImplementation.RealizationPoint = (i : Index) → SkewImplementation.RealizationPoint (I i)
  parallel I .SkewImplementation.ObservationPoint = (i : Index) → SkewImplementation.ObservationPoint (I i)
  parallel I .SkewImplementation.realizeAt r i = SkewImplementation.realizeAt (I i) (r i)
  parallel I .SkewImplementation.observeAt o i = SkewImplementation.observeAt (I i) (o i)

  -- Both directions use this one procedure. Assemble the endpoints,
  -- bridge runs, slack and certificates supplied by the components.
  returns : {A C : Index → Computation {ℓ}} (I : (i : Index) → Bridge (A i) (C i))
    {D R : Index → Type ℓ}
    (depart : (i : Index) → D i → Bridge.B.ob (I i))
    (arrive : (i : Index) → R i → Bridge.B.ob (I i))
    (Q : (i : Index) → Test (C i)) →
    ((i : Index) → Return.Between.Returnability (I i) (depart i) (arrive i) (Q i)) →
    Return.Between.Returnability (independent I)
      {D = (i : Index) → D i} {R = (i : Index) → R i}
      (λ x i → depart i (x i)) (λ y i → arrive i (y i)) (pointwise C Q)
  returns I depart arrive Q back x f =
    let r = λ (i : Index) → back i (x i) (f i) in
    (λ i → r i .fst) , (λ i → r i .snd .fst) ,
    (λ i → r i .snd .snd .fst) , (λ i → r i .snd .snd .snd .fst) ,
    funExt (λ i → r i .snd .snd .snd .snd)

  module _ {A C : Index → Computation {ℓ}} (I : (i : Index) → SkewImplementation (A i) (C i)) where
    private module Part (i : Index) = SkewImplementation (I i)

    -- Observe from the supplied realization in every component.
    observeParallel : (Q : (i : Index) → Test (C i)) →
      ((i : Index) → K.Observability (I i) (Q i)) →
      K.Observability (parallel I) (pointwise C Q)
    observeParallel = returns Part.bridgeSpan Part.realizeAt Part.observeAt

    -- Resume from the supplied observations in the opposite direction.
    realizeParallel : (P : (i : Index) → Test (A i)) →
      ((i : Index) → K.Realizability (I i) (P i)) →
      K.Realizability (parallel I) (pointwise A P)
    realizeParallel = returns (λ i → S.converseSpan (Part.bridgeSpan i)) Part.observeAt Part.realizeAt

    -- Keeping each chosen explanation lets us assemble the transcript
    -- even for an infinite family, without a choice axiom.
    interpretParallel : ((i : Index) → Sound.SplitWeakInterpretability (I i)) →
      Sound.SplitWeakInterpretability (parallel I)
    interpretParallel liftRun r o f =
      let answer = λ (i : Index) → liftRun i (r i) (o i) (f i) in
      (λ i → fst (answer i)) , funExt (λ i → snd (answer i))

    -- If the components agree on each abstract effect, two product
    -- transcripts of the same concrete run agree component by component.
    agreementParallel : ((i : Index) → Sound.Agreement (I i)) →
      Sound.Agreement (parallel I)
    agreementParallel agree {r} {o} g h p = funExt λ i →
      agree i {r i} {o i} (g i) (h i) (λ t → p t i)

    -- If we keep the transcripts and agree on their meanings, both
    -- guarantees hold for the product.
    splitParallel : ((i : Index) → Sound.SplitInterpretability (I i)) →
      Sound.SplitInterpretability (parallel I)
    splitParallel split = interpretParallel (λ i → fst (split i)) ,
                          agreementParallel (λ i → snd (split i))

    -- A unique transcript in each component determines the entire run.
    faithfulParallel : ((i : Index) → Sound.FaithfulInterpretability (I i)) →
      Sound.FaithfulInterpretability (parallel I)
    faithfulParallel faithful r o =
      snd (equivΠCod (λ i → _ , faithful i (r i) (o i)))

    -- Uniqueness extends to the observation point and its slack when
    -- each component determines both, including its budget evidence.
    strongParallel : (Q : (i : Index) → Test (C i)) →
      ((i : Index) → Sound.StrongInterpretability (I i) (Q i)) →
      Sound.StrongInterpretability (parallel I) (pointwise C Q)
    strongParallel Q strong .snd = faithfulParallel (λ i → snd (strong i))
    strongParallel Q strong .fst c (o , f , s) (o′ , f′ , s′) t =
      let p = λ (i : Index) → fst (strong i) (c i) (o i , f i , s i) (o′ i , f′ i , s′ i) t
      in (λ i → p i .fst) , (λ i → p i .snd .fst) , (λ i → p i .snd .snd)

  -- Compare a stack of products with a product of stacks.
  module Interchange {A M C : Index → Computation {ℓ}}
    (U : (i : Index) → SkewImplementation (A i) (M i))
    (L : (i : Index) → SkewImplementation (M i) (C i))
    (up down : (i : Index) → Test (M i)) where
    module Whole = Stack (parallel U) (parallel L) (pointwise M up) (pointwise M down)
    module Each (i : Index) = Stack (U i) (L i) (up i) (down i)
    module X = SkewImplementation Whole.stack
    module Y = SkewImplementation (parallel Each.stack)
    open Functor

    -- Project the common future, both advances and their commuting
    -- squares to the chosen component. Only the square proofs may
    -- differ when we project a composite instead of composing projections.
    separate : Functor X.B Y.B
    separate .F-ob (((u , l) , m) , p , q) i = ((u i , l i) , m i) , p i , q i
    separate .F-hom (((f , g) , h) , e) i =
      ((f i , g i) , h i) , λ t → fst (e t) i , snd (e t) i
    separate .F-id = funExt λ i → Σ≡Prop
      (λ _ → isSet× (Category.isSetHom (M i)) (Category.isSetHom (M i)) _ _) refl
    separate .F-seq _ _ = funExt λ i → Σ≡Prop
      (λ _ → isSet× (Category.isSetHom (M i)) (Category.isSetHom (M i)) _ _) refl

    -- A tuple of common futures works even when opposite layers
    -- are ahead in different components.
    combine : Functor Y.B X.B
    combine .F-ob x =
      (((λ i → x i .fst .fst .fst) , (λ i → x i .fst .fst .snd)) , (λ i → x i .fst .snd)) ,
      (λ i → x i .snd .fst) , (λ i → x i .snd .snd)
    combine .F-hom f =
      (((λ i → f i .fst .fst .fst) , (λ i → f i .fst .fst .snd)) , (λ i → f i .fst .snd)) ,
      λ t → (λ i → fst (f i .snd t)) , (λ i → snd (f i .snd t))
    combine .F-id = Σ≡Prop
      (λ _ → isSet× (Category.isSetHom (product M)) (Category.isSetHom (product M)) _ _) refl
    combine .F-seq _ _ = Σ≡Prop
      (λ _ → isSet× (Category.isSetHom (product M)) (Category.isSetHom (product M)) _ _) refl

    -- The rearrangements undo one another on states and runs and
    -- preserve both the abstract and concrete projections.
    interchange : S.SpanIso X.bridgeSpan Y.bridgeSpan
    interchange = S.spanIso separate combine
      (Functor≡ (λ _ → refl) (λ _ → refl)) (Functor≡ (λ _ → refl) (λ _ → refl))
      (Functor≡ (λ _ → refl) (λ _ → refl)) (Functor≡ (λ _ → refl) (λ _ → refl))

    -- A pointwise test retains the actual evidence for each advance.
    -- The same rearrangement works in both crossing directions.
    private
      distribute : {D E : Index → Type ℓ} {H : (i : Index) → D i → E i → Type ℓ}
        {P : (i : Index) {d : D i} {e : E i} → H i d e → Type ℓ} →
        Iso (Σ[ d ∈ ((i : Index) → D i) ] Σ[ e ∈ ((i : Index) → E i) ]
             Σ[ h ∈ ((i : Index) → H i (d i) (e i)) ] ((i : Index) → P i (h i)))
            ((i : Index) → Σ[ d ∈ D i ] Σ[ e ∈ E i ] Σ[ h ∈ H i d e ] P i h)
      distribute = iso (λ { (d , e , h , p) i → d i , e i , h i , p i })
        (λ x → (λ i → x i .fst) , (λ i → x i .snd .fst) ,
               (λ i → x i .snd .snd .fst) , (λ i → x i .snd .snd .snd))
        (λ _ → refl) (λ _ → refl)

    -- Realization stores the upper advance to the lower point.
    realizations : Iso X.RealizationPoint Y.RealizationPoint
    realizations = distribute {P = λ i → down i}

    -- Observation stores the lower advance to the upper point.
    observations : Iso X.ObservationPoint Y.ObservationPoint
    observations = distribute {P = λ i → up i}

    -- Both isomorphisms select exactly the corresponding bridge states.
    realizeAt : ∀ r → separate ⟅ X.realizeAt r ⟆ ≡ Y.realizeAt (Iso.fun realizations r)
    realizeAt _ = refl

    observeAt : ∀ o → separate ⟅ X.observeAt o ⟆ ≡ Y.observeAt (Iso.fun observations o)
    observeAt _ = refl

    -- Compare the answers themselves, including the selected crossings,
    -- bridge runs, outside slack and budget proofs.
    separateObservation : ∀ {Q : Test (product C)} (r : X.R.ob) {z}
      (f : product C [ X.R.concreteState r , z ]) →
      K.Observe.Trip Whole.stack Q (X.realizeAt r) f →
      K.Observe.Trip (parallel Each.stack) Q (Y.realizeAt (Iso.fun realizations r)) f
    separateObservation r f (o , g , rest) = Iso.fun observations o , separate ⟪ g ⟫ , rest

    -- Observing the parallel layers gives the same answer as
    -- observing each stack separately, for the same choice of procedures.
    observationsAgree : ∀ (Q : (i : Index) → Test (C i))
      (hi : (i : Index) → K.Observability (U i) (up i))
      (lo : (i : Index) → K.Observability (L i) (Q i))
      (r : X.R.ob) {z} (f : product C [ X.R.concreteState r , z ]) →
      separateObservation {pointwise C Q} r f
        (Whole.observabilityCompose {pointwise C Q} (observeParallel U up hi) (observeParallel L Q lo) r f) ≡
      observeParallel Each.stack Q (λ i → Each.observabilityCompose i {Q i} (hi i) (lo i))
        (Iso.fun realizations r) f
    -- Both procedures pass the same lower report to each upper observer.
    observationsAgree Q hi lo r f = refl

    -- The opposite direction starts at an observation point.
    separateRealization : ∀ {P : Test (product A)} (o : X.O.ob) {z}
      (f : product A [ X.O.abstractState o , z ]) →
      K.Realize.Trip Whole.stack P (X.observeAt o) f →
      K.Realize.Trip (parallel Each.stack) P (Y.observeAt (Iso.fun observations o)) f
    separateRealization o f (r , g , rest) = Iso.fun realizations r , separate ⟪ g ⟫ , rest

    -- The same procedures also give the same concrete realizations.
    realizationsAgree : ∀ (P : (i : Index) → Test (A i))
      (hi : (i : Index) → K.Realizability (U i) (P i))
      (lo : (i : Index) → K.Realizability (L i) (down i))
      (o : X.O.ob) {z} (f : product A [ X.O.abstractState o , z ]) →
      separateRealization {pointwise A P} o f
        (Whole.realizabilityCompose {pointwise A P} (realizeParallel U P hi) (realizeParallel L down lo) o f) ≡
      realizeParallel Each.stack P (λ i → Each.realizabilityCompose i {P i} (hi i) (lo i))
        (Iso.fun observations o) f
    -- Each lower layer receives the same request in either order.
    realizationsAgree P hi lo o f = refl

  -- Even straight stacking commutes with independent products.
  -- Agreement on the intermediate tuple means agreement at every
  -- coordinate. Neither order supplies a missing safe point.
  module StraightInterchange {A M C : Index → Computation {ℓ}}
    (U : (i : Index) → Bridge (A i) (M i))
    (L : (i : Index) → Bridge (M i) (C i)) where
    private
      whole = S.composeSpan (independent U) (independent L)
      each = independent (λ i → S.composeSpan (U i) (L i))
    open Functor

    -- Project the intermediate equality, including along runs.
    separate : Functor (Bridge.B whole) (Bridge.B each)
    separate .F-ob ((u , l) , p) i = (u i , l i) , λ t → p t i
    separate .F-hom ((f , g) , p) i = (f i , g i) , λ t → p t i
    separate .F-id = funExt λ i → Σ≡Prop
      (λ _ → isOfHLevelPathP' 1 (Category.isSetHom (M i)) _ _) refl
    separate .F-seq _ _ = funExt λ i → Σ≡Prop
      (λ _ → isOfHLevelPathP' 1 (Category.isSetHom (M i)) _ _) refl

    -- Assemble a path of tuples from the paths in the components.
    combine : Functor (Bridge.B each) (Bridge.B whole)
    combine .F-ob x = ((λ i → x i .fst .fst) , (λ i → x i .fst .snd)) , λ t i → x i .snd t
    combine .F-hom f = ((λ i → f i .fst .fst) , (λ i → f i .fst .snd)) , λ t i → f i .snd t
    combine .F-id = Σ≡Prop
      (λ _ → isOfHLevelPathP' 1 (Category.isSetHom (product M)) _ _) refl
    combine .F-seq _ _ = Σ≡Prop
      (λ _ → isOfHLevelPathP' 1 (Category.isSetHom (product M)) _ _) refl

    -- Both constructions keep exactly the same synchronized runs.
    interchange : S.SpanIso whole each
    interchange = S.spanIso separate combine
      (Functor≡ (λ _ → refl) (λ _ → refl)) (Functor≡ (λ _ → refl) (λ _ → refl))
      (Functor≡ (λ _ → refl) (λ _ → refl)) (Functor≡ (λ _ → refl) (λ _ → refl))

  -- In the straight case every bridge state serves both roles.
  module ComponentLaws (A C : Index → Computation {ℓ})
    (I : (i : Index) → Bridge (A i) (C i)) where
    private module Part (i : Index) = Bridge (I i)

    -- A product of straight implementations can also be observed directly.
    recover : (Q : (i : Index) → Test (C i)) →
      ((i : Index) → Observability (I i) (Q i)) →
      Observability (independent I) (pointwise C Q)
    recover = returns I (λ _ x → x) (λ _ x → x)

    -- Only the selected components need to be at safe points.
    Ready : (Index → Type ℓ) → Category.ob (product C) → Type ℓ
    Ready selected x = (i : Index) → selected i →
      Part.Observations i (x i)

    -- Compare the whole concrete transition along both observation paths.
    Observed : (i : Index) {x z : Category.ob (C i)} →
      Part.Observations i x → Part.Observations i z →
      C i [ x , z ] → Type ℓ
    Observed i (u , p) (v , q) f =
      Σ[ h ∈ Part.B i [ u , v ] ]
        PathP (λ t → C i [ p t , q t ]) (Part.concreteTransition i h) f

    -- Exact control of each component suffices for exact control of the product.
    stronglyRealizable : (P : (i : Index) → Test (A i)) (Q : (i : Index) → Test (C i)) →
      ((i : Index) → StrongRealizability (I i) (P i) (Q i)) →
      StrongRealizability (independent I) (pointwise A P) (pointwise C Q)
    stronglyRealizable P Q lifts x h sh =
      let r = λ (i : Index) → lifts i (x i) (h i) (sh i) in
      (λ i → r i .fst) , (λ i → r i .snd .fst) ,
      (λ i → r i .snd .snd .fst) ,
      (λ t i → r i .snd .snd .snd .fst t) , (λ t i → r i .snd .snd .snd .snd t)

    -- An external barrier, like a runtime asking selected threads
    -- to stop at safe points for garbage collection. During recovery,
    -- unselected components perform the identity transition.
    module Barrier (selected : Index → Type ℓ)
      (dec : (i : Index) → selected i ⊎ (selected i → ⊥)) where

      -- Selection may carry data. Retain the evidence used to choose
      -- the starting observation, which need not be unique.
      ComponentRecovery : (i : Index) {x y z : Category.ob (C i)} →
        (selected i → Part.Observations i x) →
        (selected i → Part.Observations i z) →
        C i [ x , y ] → C i [ y , z ] → Type ℓ
      ComponentRecovery i {y = y} {z} before after f g =
        ((s : selected i) → Σ[ t ∈ selected i ]
          Observed i (before t) (after s) (f ⋆⟨ C i ⟩ g)) ×
        ((selected i → ⊥) →
          Path (Σ[ w ∈ Category.ob (C i) ] C i [ y , w ])
            (z , g) (y , Category.id (C i)))

      -- Reach a safe point and account for the run of each selected component.
      synchronize : (Q : (i : Index) → Test (C i)) →
        ((i : Index) → Observability (I i) (Q i)) →
        ((i : Index) {z : Category.ob (C i)} → Q i (Category.id (C i) {z})) →
        ∀ {x y} (f : product C [ x , y ]) (ox : Ready selected x) →
        Σ[ z ∈ Category.ob (product C) ] Σ[ g ∈ product C [ y , z ] ]
        Σ[ oz ∈ Ready selected z ] pointwise C Q g ×
          ((i : Index) → ComponentRecovery i (ox i) (oz i) (f i) (g i))
      synchronize Q obs idSimple {y = y} f ox =
        (λ i → r i .fst) , (λ i → r i .snd .fst) , (λ i → r i .snd .snd .fst) ,
        (λ i → r i .snd .snd .snd .fst) , λ i → r i .snd .snd .snd .snd
        where
        r : (i : Index) → Σ[ z ∈ Category.ob (C i) ] Σ[ g ∈ C i [ y i , z ] ]
          Σ[ oz ∈ (selected i → Part.Observations i z) ]
            Q i g × ComponentRecovery i (ox i) oz (f i) g
        r i with dec i
        ... | inr no = y i , Category.id (C i) ,
          (λ yes → Cubical.Data.Empty.rec (no yes)) , idSimple i ,
          (λ yes → Cubical.Data.Empty.rec (no yes)) , λ _ → refl
        ... | inl yes with extendAlong (I i) {Q i} (obs i)
          (ox i yes .fst) (ox i yes .snd) (f i)
        ... | z , h , g , sg , eq =
          Part.concreteState i z , g , (λ _ → z , refl) , sg ,
          (λ _ → yes , h , eq) , λ no → Cubical.Data.Empty.rec (no yes)
