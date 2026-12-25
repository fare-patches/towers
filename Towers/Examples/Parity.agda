{-
  Two live layers can have a straight composite that makes
  no abstract progress. Their only shared safe point is zero.
  After that the upper layer uses odd intermediate ticks and
  the lower layer uses even ones.

  The skew stack retains the two-tick bound for any choice of
  crossing tests. RunningPreservation also fails for the straight
  composite. We recover it for the skew stack when realization
  may round an intermediate request up to an even tick.
-}
module Towers.Examples.Parity where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt; tt*)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory
  using (FullInclusion; FullSubcategory)
import Cubical.Categories.Span as S
open import Towers.Straight.Base
open import Towers.Liveness.Progress using (Progress; module JourneyProgress)
open import Towers.Straight.Liveness
import Towers.Skew.Liveness as Skew
open import Towers.Examples.Fixtures.Chain using (chain; rankProgress)

private
  -- Concrete states occur at zero and every second tick thereafter.
  Even : ℕ → Type₀
  Even zero = Unit
  Even (suc zero) = ⊥
  Even (suc (suc n)) = Even n

  -- The abstract computation starts at zero and visits the odd ticks.
  Visible : ℕ → Type₀
  Visible zero = Unit
  Visible (suc n) = Even n

  -- The intermediate computation can advance from any tick to any later tick.
  M = chain (λ (n : ℕ) → n)
  -- Restrict the abstract states to visible ticks.
  A = FullSubcategory M Visible
  -- Restrict the concrete states to even ticks.
  C = FullSubcategory M Even

  -- Each abstract run is the same run of intermediate ticks.
  upper : StraightImplementation A M
  upper = S.span A 𝟙⟨ A ⟩ (FullInclusion M Visible)

  -- Each concrete run accounts for the entire intermediate interval it spans.
  lower : StraightImplementation M C
  lower = S.span C (FullInclusion M Even) 𝟙⟨ C ⟩

  -- Any strict increase of the abstract tick counts as progress.
  P : Progress A ℓ-zero
  P = rankProgress A fst (λ f → f) 0
  -- Intermediate progress requires at least two ticks.
  Q : Progress M ℓ-zero
  Q = rankProgress M (λ n → n) (λ f → f) 1
  -- Concrete progress uses the same threshold on even endpoints.
  R : Progress C ℓ-zero
  R = rankProgress C fst (λ f → f) 1

  -- Two intermediate ticks always suffice for abstract progress.
  hi : BoundedLiveness upper P Q
  -- From zero, stop at one. From an odd tick, take two ticks.
  hi (zero , _) f q =
    (1 , tt) , zero-≤ , ≤-trans ≤-sucℕ q , isProp≤ _ _ , ≤-refl
  hi (suc n , en) f q =
    (suc (suc (suc n)) , en) , ≤-suc ≤-sucℕ ,
    q , isProp≤ _ _ , ≤-sucℕ

  -- Concrete progress meets the intermediate threshold with no slack.
  lo : BoundedLiveness lower Q R
  -- Use the concrete endpoint itself. It is even by construction.
  lo x {z = z} f r = z , f , ≤-refl , isProp≤ _ _ , r

  -- Two consecutive ticks cannot both be even. In particular,
  -- no positive visible tick can also be concrete.
  disjoint : (n : ℕ) → Even n → Even (suc n) → ⊥
  -- Remove pairs of ticks until one of the two positions is 1.
  disjoint zero _ ()
  disjoint (suc zero) () _
  disjoint (suc (suc n)) = disjoint n

  -- Continued intermediate progress eventually gives abstract progress.
  upperLive : Liveness upper P Q
  -- Use the two-tick bound at the first intermediate advance.
  upperLive = boundedLiveness→liveness upper P Q hi

  -- Continued concrete progress eventually gives intermediate progress.
  lowerLive : Liveness lower Q R
  -- Every concrete step meeting R already meets Q.
  lowerLive = boundedLiveness→liveness lower Q R lo

  -- Every tick has an even tick at or ahead of it.
  evenAtLeast : (n : ℕ) → Σ[ k ∈ ℕ ] Even k × (n ≤ k)
  -- Round zero to itself and one to two, then shift by pairs.
  evenAtLeast zero = 0 , tt , ≤-refl
  evenAtLeast (suc zero) = 2 , tt , ≤-sucℕ
  evenAtLeast (suc (suc n)) with evenAtLeast n
  ... | k , e , p = suc (suc k) , e , suc-≤-suc (suc-≤-suc p)

-- The upper layer preserves the ability to make abstract progress
-- however far the intermediate computation has advanced.
upperPreservesRunning : JourneyProgress.RunningPreservation upper P
-- Choose an even tick at or beyond n and take its successor.
upperPreservesRunning x _ {n} f with evenAtLeast n
... | k , e , p =
  ((suc k , e) , ≤-suc (≤-trans f p) , ≤-suc p , tt* , isProp≤ _ _) ,
  suc-≤-suc (≤-trans f p)

-- The lower layer can still accomplish intermediate progress after any concrete prefix.
lowerPreservesRunning : JourneyProgress.RunningPreservation lower Q
-- Advance two more ticks from the end of the prefix.
lowerPreservesRunning x _ {n , e} f =
  ((suc (suc n) , e) , ≤-suc (≤-suc f) , ≤-suc ≤-sucℕ , tt* , isProp≤ _ _) ,
  suc-≤-suc (suc-≤-suc f)

-- Both layers preserve Running, yet their straight composite fails to do so.
runningPreservationFails : JourneyProgress.RunningPreservation (upper I⋆ lower) P → ⊥
-- Ask at zero, before any concrete step. Returning at zero makes
-- no progress, and a later return would require an odd tick to be even.
runningPreservationFails keep with keep (((0 , tt) , (0 , tt)) , refl)
  ((1 , tt) , zero-≤ , ≤-refl) (Category.id C)
... | ((((zero , _) , _) , _) , _) , p = ¬-<-zero p
... | ((((suc n , v) , (_ , en)) , e) , _) , _ = disjoint n v (subst Even (sym e) en)

-- The lower layer guarantees progress at a supplied concrete boundary.
lowerStrong : StrongLiveness lower Q (λ {x} {y} → Progress.isProgress R {x} {y})
-- On even ticks the two tests agree by definition.
lowerStrong = strongLivenessId C R

-- These are the two layer guarantees that exactFails shows
-- are insufficient for ordinary liveness of the straight composite.
layersLive : Liveness upper P Q × StrongLiveness lower Q (λ {x} {y} → Progress.isProgress R {x} {y})
-- The lower layer reports every concrete progress boundary exactly.
layersLive = upperLive , lowerStrong

-- Ordinary liveness fails for the straight composite.
exactFails : Liveness (upper I⋆ lower) P R → ⊥
-- Start at zero and advance by two forever. The only possible
-- shared endpoint is zero, where the abstract run has made no progress.
exactFails live with live (((0 , tt) , (0 , tt)) , refl)
  (λ _ → Unit) tt
  (λ { {n , en} _ _ → (suc (suc n) , en) , ≤-suc ≤-sucℕ , ≤-refl , tt })
... | (((zero , _) , _) , _) , _ , _ , p = ¬-<-zero p
... | (((suc n , v) , (_ , en)) , e) , _ = disjoint n v (subst Even (sym e) en)

open import Towers.Test using (Test; anyTransition)
open import Towers.Straight.AsSkew using (fromStraight)
open import Towers.Skew.Composition using (module Stack)

module _ (up down : Test M) where
  private module K = Stack (fromStraight upper) (fromStraight lower) up down

  -- In the skew stack, two concrete ticks suffice for abstract
  -- progress even though the layers never synchronize again.
  skewBound : Skew.BoundedLiveness K.stack P R
  -- Compose the bounds, leaving any unmatched ticks in the bridge.
  skewBound = Skew.boundedLivenessCompose (fromStraight upper) (fromStraight lower)
    up down P Q R hi lo

  -- The skew stack is live even if we use only the liveness proofs.
  skewLive : Skew.Liveness K.stack P R
  -- The straight lower layer is live at every reachable bridge state.
  skewLive = Skew.livenessCompose (fromStraight upper) (fromStraight lower)
    up down P Q R upperLive (λ { (_ , y , _) → lowerLive y })

import Towers.Skew.Progress as SP
import Towers.Skew.Base as SB

-- Allow the lower layer to round an intermediate request up to an
-- even tick. The two layers then need never synchronize again.
module _ (up : Test M) where
  private
    module K = Stack (fromStraight upper) (fromStraight lower) up (anyTransition M)

    -- Every concrete run ends at an even tick and can be observed immediately.
    observeEven : SB.Observability (fromStraight lower) (λ {x} {y} → anyTransition C {x} {y})
    -- The endpoint already carries evidence of evenness.
    observeEven x {z} f = z , f , ≤-refl , tt* , isProp≤ _ _

    -- Every intermediate request can be realized with unrestricted slack.
    roundUp : SB.Realizability (fromStraight lower) (anyTransition M)
    -- Continue from the requested tick to an even tick.
    roundUp x {n} f with evenAtLeast n
    ... | k , e , p = (k , e) , ≤-trans f p , p , tt* , isProp≤ _ _

  -- After any concrete prefix from a realization point, the stack
  -- can still account for abstract progress and support resumption.
  skewPreservesRunning : SP.RunningPreservation K.stack P
  -- The upper layer returns to a realization point. The lower layer
  -- observes its current tick and realizes the requested continuation.
  skewPreservesRunning = SP.runningPreservationCompose (fromStraight upper)
    (fromStraight lower) up (anyTransition M) P
    (SP.returnToRealization (fromStraight upper) P upperPreservesRunning)
    observeEven roundUp

-- A caller may issue ticks one at a time or batch them. The lower
-- layer sees only even ticks. Remembering at most one tick of advance
-- makes the two ways of issuing requests agree on the whole run.
module Batching where
  open import Cubical.Data.Sum using (inl; inr)
  open import Cubical.Data.Unit using (isPropUnit)
  open import Cubical.Data.Empty using (rec)
  open import Cubical.Foundations.HLevels using (isProp×; isPropΣ)
  open import Towers.Appendix.DeltaLens using (DeltaLens)
  open import Towers.Appendix.SlackSpan using (withSlack)
  open import Towers.Appendix.LensLaws using (module Laws)
  open import Towers.Straight.Realizability using (StrongRealizabilityForAllTransitions)

  -- Without slack the very first request would need an odd endpoint.
  noLens : DeltaLens lower → ⊥
  noLens lens with DeltaLens.realize lens (0 , tt) {1} zero-≤ tt*
  ... | (n , en) , _ , _ , p , _ = subst Even p en

  oneTick : Test M
  oneTick {n} {k} _ = k ≤ suc n

  private
    W = withSlack lower oneTick
    module W = Bridge W

    -- The next even tick is never more than one tick away.
    near : (n : ℕ) → evenAtLeast n .fst ≤ suc n
    near zero = ≤-sucℕ
    near (suc zero) = ≤-refl
    near (suc (suc n)) = suc-≤-suc (suc-≤-suc (near n))

    -- Any admissible endpoint is the least even tick at or beyond n.
    least : ∀ {n k m} → Even k → n ≤ k → k ≤ suc n → Even m → n ≤ m → k ≤ m
    least {n} {k} {m} ek nk bound em nm with ≤-split nm
    ... | inl strictly = ≤-trans bound strictly
    ... | inr sameTick with ≤-split nk
    ... | inr e = subst (λ j → j ≤ m) e nm
    ... | inl strictly = rec (disjoint n (subst Even (sym sameTick) em)
      (subst Even (≤-antisym bound strictly) ek))

    -- Advance from the stored even tick, not from the caller's tick.
    round : StrongRealizabilityForAllTransitions W
    round (((n , (k , ek)) , nk) , bound) {m} f _ =
      let l , el , ml = evenAtLeast m
          kl = least ek nk bound el (≤-trans f ml)
      in (((m , (l , el)) , ml) , near m) , ((f , kl) , isProp≤ _ _) , tt* , refl , refl

    evenProp : ∀ n → isProp (Even n)
    evenProp zero = isPropUnit
    evenProp (suc zero) ()
    evenProp (suc (suc n)) = evenProp n

    -- The requested endpoint fixes the stored tick. All remaining
    -- evidence consists of inequalities and parity checks.
    endpoint : (x y : W.B.ob) → W.abstractState x ≡ W.abstractState y → x ≡ y
    endpoint (((n , (k , ek)) , nk) , b) (((m , (l , el)) , ml) , c) p =
      Σ≡Prop (λ _ → isProp≤) (Σ≡Prop (λ _ → isProp≤)
        (λ i → p i , Σ≡Prop evenProp {u = k , ek} {v = l , el} sameTick i))
      where
      sameTick : k ≡ l
      sameTick = ≤-antisym (least ek nk b el (subst (_≤ l) (sym p) ml))
                     (least el ml c ek (subst (_≤ k) p nk))

    thin : (x y : W.B.ob) → isProp (W.B [ x , y ])
    thin x y = isPropΣ (isProp× isProp≤ isProp≤) (λ _ → M .Category.isSetHom _ _)

  -- Every way to split the request reaches the same even tick.
  oneTickLens : DeltaLens W
  oneTickLens = Laws.fromRuns W round (λ _ _ → Unit)
    (λ _ _ → tt) (λ _ → tt) (λ _ _ _ _ → tt)
    (λ x u v _ _ e → Σ≡Prop (thin x) (endpoint _ _ (cong fst e)))
