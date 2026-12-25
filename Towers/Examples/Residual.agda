{-
  A request can already have been fulfilled by the extra work we
  did for a previous request. Keeping the slack tells us when to skip
  that work the second time.

  In the chain a → b → c only a and c have representatives.
  To implement a → b we go on to c. If the next request is b → c,
  we can stay at c. The remaining transition is the identity.

  Extra work need never pay off. In AccumulatingSlack we do
  an extra B for every requested A. An observer who counts only
  As sees a match in both directions even as the number of
  unrequested Bs grows without bound. In Spinning the concrete
  computation can do Bs forever without ever doing an A.
-}
module Towers.Examples.Residual where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
open import Cubical.Categories.Instances.FullSubcategory
import Cubical.Categories.Span.Base as S
open import Towers.Straight.Base
open import Towers.Test
import Towers.Straight as Straight
open import Towers.Appendix.SlackSpan using (Residual; continueAfterSlack)
open import Towers.Appendix.StoredContinuations using (module Store)
open import Towers.Straight.AsSkew using (fromStraight)
import Towers.Skew.Base as K
open import Towers.Examples.Fixtures.Chain

private
  -- Only a and c have representatives.
  endpoint : Point → Type₀
  endpoint a = Unit
  endpoint b = ⊥
  endpoint c = Unit

  -- Use the same two endpoints on both sides.
  partial : Bridge M M
  partial = S.span (FullSubcategory M endpoint)
        (FullInclusion M endpoint) (FullInclusion M endpoint)

  -- Permit either individual step but exclude the whole a → c advance.
  near : Point → Point → Type₀
  near a c = ⊥
  near _ _ = Unit

  idle small : Test M
  idle {x} {y} _ = x ≡ y
  small {x} {y} _ = near x y

  -- Every run can reach a represented endpoint within this allowance.
  finish : Straight.Observability partial small
  -- Stay at a or c. From b take the remaining step to c.
  finish x {a} f = (a , tt) , f , ≤-refl , tt , isProp≤ _ _
  finish x {b} f =
    (c , tt) , ≤-trans f ≤-sucℕ , ≤-sucℕ , tt , isProp≤ _ _
  finish x {c} f = (c , tt) , f , ≤-refl , tt , isProp≤ _ _

  -- The extra work following the first request.
  slack : M [ b , c ]
  slack = ≤-sucℕ


-- We cannot report b itself.
unobservable : Journey.Origins partial b → ⊥
-- A representative would give evidence of endpoint b.
unobservable ((x , e) , p) = subst endpoint p e

-- We cannot resume exactly at b either.
unrealizable : Journey.Origins (S.converseSpan partial) b → ⊥
-- Both legs use the same inclusion.
unrealizable = unobservable

-- The first request ends at b. The return has already taken us to c.
private
  first = finish (a , tt) {b} zero-≤

  -- The next request is precisely the continuation we just performed.
  -- Its residual leaves the empty run at c on both sides of the square.
  remaining : Residual M idle {b} {c} {c} (first .snd .snd .fst) slack
  remaining = c , ≤-refl , ≤-refl , refl , isProp≤ _ _

  -- Feed only the remaining leg of the square to the implementation.
  result = continueAfterSlack partial (λ x → x) {idle} {small} {small}
    (λ {x} {y} {z} _ _ p sg → subst (λ w → near w z) (sym p) sg)
    (first .fst) (finish (first .fst)) {b} {c} (first .snd .snd .fst) slack remaining

-- The second request requires no further bridge work.
secondRequestNeedsNoWork : result .snd .fst ≡ Category.id M {c}
-- Both continuations are endomorphisms of c in a preorder.
secondRequestNeedsNoWork = isProp≤ _ _

-- Now let the implementation retain the overshoot instead of
-- having the caller calculate how much work remains.
private
  module Plan = Store (fromStraight partial) small small
  module Stored = K.SkewImplementation Plan.stored

  -- Start with neither computation ahead.
  initial : Stored.R.ob
  initial = a , ((a , tt) , a , ≤-refl , tt) , ≤-refl , refl , refl

  -- Observe a → b and immediately resume without further abstract work.
  observed = Plan.storeObservation finish initial {b} zero-≤
  resumed = Plan.storeRealization finish (observed .fst) {c} (Category.id M {c})

-- The stored concrete continuation is precisely b → c.
storedSlack : observed .fst .snd .snd .fst ≡ slack
-- Read the advance at the lower interface.
storedSlack = refl

-- The continuation is charged once when we resume.
resumedTransition :
  Stored.concreteTransition {Stored.observeAt (observed .fst)} {Stored.realizeAt (resumed .fst)}
    (resumed .snd .fst) ≡ slack
-- Project the new bridge run, including the incoming advance.
resumedTransition = refl

-- What if the caller never asks for the work we did in advance?
-- For each A requested, the concrete computation does one extra B. Only A is
-- visible. The two operations commute, so every later request
-- can still be honored. We count outstanding Bs in the bridge.
module AccumulatingSlack where
  open import Cubical.Foundations.HLevels using (isSet×)
  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-zero; +-comm; +-suc; isSetℕ)
  import Towers.Appendix.SlackSpan as Slack
  open import Towers.Appendix.Simulation

  -- A run records the counts of A and B, in either order.
  jobs : Computation {ℓ-zero}
  jobs .Category.ob = Unit
  jobs .Category.Hom[_,_] _ _ = ℕ × ℕ
  jobs .Category.id = 0 , 0
  jobs .Category._⋆_ (a₁ , b₁) (a₂ , b₂) = a₁ + a₂ , b₁ + b₂
  jobs .Category.⋆IdL _ = refl
  jobs .Category.⋆IdR (m , n) = ΣPathP (+-zero m , +-zero n)
  jobs .Category.⋆Assoc (i , j) (k , l) (m , n) =
    ΣPathP (sym (+-assoc i k m) , sym (+-assoc j l n))
  jobs .Category.isSetHom = isSet× isSetℕ isSetℕ

  -- A silent run performs no A jobs but may perform arbitrarily many Bs.
  silent : Test jobs
  silent f = f .fst ≡ 0

  layer = Slack.withSlack (idImpl jobs) silent
  private module L = Bridge layer

  -- Leave the previous advance p outstanding and do the requested f.
  commute : Slack.HasResiduals (idImpl jobs) silent silent
  -- Commute the A and B counts separately.
  commute _ (i , j) sp (m , n) =
    tt , (m , n) , (i , j) , sp , ΣPathP (+-comm i m , +-comm j n)

  -- Each request for A alone produces an extra B.
  runAhead : Straight.Realizability (idImpl jobs) silent
  -- Append one extra B for each requested A.
  runAhead _ f = tt , (f ⋆⟨ jobs ⟩ (0 , f .fst)) , (0 , f .fst) , refl , refl

  -- The observer sees only the number of A jobs.
  countA : Effect jobs ℕ
  countA f = f .fst

  -- Each request has a matching reply despite the growing advance.
  forward : SplitSimulation layer countA countA
  -- Counts add under sequencing. Use commute to keep prior work
  -- and runAhead to introduce more silent work.
  forward = simulateAfterSilentSlack (idImpl jobs) silent countA countA {silent} {silent}
    _+_ 0 (λ _ → refl) +-zero (λ _ _ → refl) (λ _ sp → sp)
    (λ _ → refl) (λ p q sp sq → cong₂ _+_ sp sq) commute runAhead

  -- Every concrete move also has a match. Even asking for both
  -- directions on this relation imposes no bound on the advance.
  both : Bisimulation layer countA countA
  -- In reverse, copy the requested transition and keep the pairing.
  both = splitSimulation→simulation layer countA countA forward ,
    splitSimulation→simulation (S.converseSpan layer) countA countA
      (λ x f → x , refl , f , refl)

  -- Count the B jobs already performed ahead of the requests.
  pending : L.B.ob → ℕ
  pending (((_ , _) , p) , _) = p .snd

  -- Iterate the very matches returned by forward, starting in sync.
  -- Follow the same strategy through n requests for one A and no Bs.
  after : ℕ → L.B.ob
  after zero = (((tt , tt) , (0 , 0)) , refl)
  after (suc n) = forward (after n) {tt} (1 , 0) .fst

  -- After n requests the implementation is exactly n Bs ahead.
  pendingAfter : ∀ n → pending (after n) ≡ n
  -- Each reply adds one B to the previous advance.
  pendingAfter zero = refl
  pendingAfter (suc n) = cong (_+ 1) (pendingAfter n) ∙ +-comm n 1

  -- No uniform bound on that advance follows from bisimulation.
  unbounded : (bound : ℕ) → (∀ n → pending (after n) ≤ bound) → ⊥
  -- Given a proposed bound, issue one more request than it permits.
  unbounded bound fits = <-irrefl (subst (_≤ bound) (pendingAfter (suc bound)) (fits (suc bound)))

-- A different failure with the same jobs. The abstract computation
-- counts only As. The concrete computation can always perform a B
-- instead, and each B can be matched by doing nothing.
module Spinning where
  open AccumulatingSlack using (jobs; countA)
  open import Cubical.Algebra.Monoid.Instances.Nat using (NatMonoid)
  open import Cubical.Data.Nat using (ℕ; _+_; snotz; +-zero)
  open import Cubical.Data.Nat.Properties using (m+n≡0→m≡0×n≡0)
  open import Cubical.Data.Unit using (tt*)
  open import Cubical.Categories.Functor.Base
  open import Towers.Examples.Fixtures.Erasure using (module Effects)
  open Effects NatMonoid using () renaming (oneState to visibleJobs)
  open import Towers.Appendix.Simulation
  open import Towers.Liveness.Progress using (Progress)
  open import Towers.Straight.Liveness using (Liveness)

  -- Forget the number of Bs in a run.
  projectA : Functor jobs visibleJobs
  projectA .Functor.F-ob _ = tt*
  projectA .Functor.F-hom = fst
  projectA .Functor.F-id = refl
  projectA .Functor.F-seq _ _ = refl

  -- The bridge retains every concrete job, including the silent ones.
  spinning : Bridge visibleJobs jobs
  spinning = S.span jobs projectA 𝟙⟨ jobs ⟩

  open import Cubical.Foundations.Equiv using (idEquiv)

  -- The failure of liveness below cannot be blamed on missing evidence.
  -- Every concrete run uniquely determines its entire bridge run.
  strong : Straight.StrongInterpretability spinning
  -- Both projections of the concrete leg are identities.
  strong = (λ _ _ → idEquiv _ .snd) , (λ _ _ → idEquiv _ .snd)

  -- Answer a request for n As with exactly n As and no Bs.
  forward : SplitSimulation spinning (λ n → n) countA
  forward x {tt*} n = tt , refl , (n , 0) , refl

  -- Match any concrete run with just its visible jobs.
  backward : SplitSimulation (S.converseSpan spinning) countA (λ n → n)
  backward x {tt} f = tt , refl , f .fst , refl

  -- Even retaining both strategies cannot force the next A to occur.
  bisimilar : Bisimulation spinning (λ n → n) countA
  bisimilar = splitSimulation→simulation spinning (λ n → n) countA forward ,
    splitSimulation→simulation (S.converseSpan spinning) countA (λ n → n) backward

  -- At least one A counts as abstract progress.
  abstractWork : Progress visibleJobs ℓ-zero
  abstractWork .Progress.isProgress n = n ≡ 0 → ⊥
  abstractWork .Progress.idIsNotProgress p = p refl
  abstractWork .Progress.transˡ f g p q = p (m+n≡0→m≡0×n≡0 {f} {g} q .snd)
  abstractWork .Progress.transʳ f g p q = p (m+n≡0→m≡0×n≡0 {f} {g} q .fst)

  -- Any job counts as concrete progress.
  concreteWork : Progress jobs ℓ-zero
  concreteWork .Progress.isProgress f = f ≡ (0 , 0) → ⊥
  concreteWork .Progress.idIsNotProgress p = p refl
  concreteWork .Progress.transˡ (i , j) (m , n) p q = p (ΣPathP
    (m+n≡0→m≡0×n≡0 {i} {m} (cong fst q) .snd , m+n≡0→m≡0×n≡0 {j} {n} (cong snd q) .snd))
  concreteWork .Progress.transʳ (i , j) (m , n) p q = p (ΣPathP
    (m+n≡0→m≡0×n≡0 {i} {m} (cong fst q) .fst , m+n≡0→m≡0×n≡0 {j} {n} (cong snd q) .fst))

  -- A productive concrete execution need never make abstract progress.
  -- A divergence-sensitive comparison that distinguishes infinitely
  -- many silent jobs from idling would reject this match.
  notLive : Liveness spinning abstractWork concreteWork → ⊥
  -- Extend each B-only prefix by one B. No initial part of such a
  -- prefix can contain an A, even if we allow arbitrary trailing slack.
  notLive live with live tt (λ f → f .fst ≡ 0) refl
    (λ { {tt} f p → tt , (0 , 1) , (λ q → snotz (cong snd q)) , +-zero (f .fst) ∙ p })
  ... | _ , g , (_ , f , e , none , agree) , some =
    some (m+n≡0→m≡0×n≡0 {g .fst} {e .fst} (sym (cong fst agree) ∙ none) .fst)
