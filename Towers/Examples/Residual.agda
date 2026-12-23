{-
  A request can already have been fulfilled by the extra work we
  did for a previous request. Keeping the slack tells us when to skip
  that work the second time.

  In the chain a → b → c only a and c have representatives.
  To implement a → b we go on to c. If the next request is b → c,
  we can stay at c. The remaining transition is the identity.

  We compute this answer with continueAfterSlack. We then switch
  directions with the slack stored in the observation and check that
  the reported transition still accounts for b → c.

  In AccumulatingSlack below we do the opposite. Keep doing extra
  work that the caller never requests. How far ahead can we get?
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
open import Towers.Implementation
open import Towers.Test
import Towers.Straight.Observability as Aligned
open import Towers.Experiments.Independent.SlackImplementation
open import Towers.Experiments.Independent.Pair
open import Towers.Experiments.Independent.Trips
open import Towers.Experiments.Independent.BoundedSpotTrips
open import Towers.Examples.Fixtures.Residual
open import Towers.Examples.Fixtures.Chain

private
  endpoint : Point → Type₀
  endpoint a = Unit
  endpoint b = ⊥
  endpoint c = Unit

  partial : Implementation M M
  partial = S.span (FullSubcategory M endpoint)
        (FullInclusion M endpoint) (FullInclusion M endpoint)

  near : Point → Point → Type₀
  near a c = ⊥
  near _ _ = Unit

  idle small : Test M
  idle {x} {y} _ = x ≡ y
  small {x} {y} _ = near x y

  finish : Aligned.Observability partial small
  finish x {a} f = (a , tt) , f , ≤-refl , tt , isProp≤ _ _
  finish x {b} f =
    (c , tt) , ≤-trans f ≤-sucℕ , ≤-sucℕ , tt , isProp≤ _ _
  finish x {c} f = (c , tt) , f , ≤-refl , tt , isProp≤ _ _

  slack : M [ b , c ]
  slack = ≤-sucℕ

  atEnd : Journey.B.ob partial
  atEnd = (c , tt)

unobservable : Journey.Origins partial b → ⊥
unobservable ((x , e) , p) = subst endpoint p e

unrealizable : Journey.Origins (S.converseSpan partial) b → ⊥
unrealizable = unobservable

-- Starting at the supplied representative costs nothing in either direction.
immediate : BoundedSpotTrip (aligned partial) (alignedCorrespondence partial) idle idle
immediate = alignedBoundedSpotTrip partial idle idle refl refl

-- Pay for the initial slack exactly once.
tripBound : near b c
tripBound = spotTripAfterPrefix (aligned partial) {alignedCorrespondence partial}
  {small} {idle}
  {small} {idle} (λ {x} {y} {z} f g sf p →
    subst (near x) p sf)
  {b} (atEnd , slack , tt) immediate .snd

private
  join : ComposableTests {C = M} idle small small
  join {x} {y} {z} f g p sg = subst (λ w → near w z) (sym p) sg

  -- Reverse the aligned implementation to handle both requests in
  -- the realization direction. The destination of the first request
  -- can serve as the starting witness of the second.
  continue = continueAfterSlack (reverseSkew (aligned partial))
    {alignedCorrespondence (S.converseSpan partial)} {idle} {small} {small}
    join (alignedReturnability
      (S.converseSpan partial) {small} finish)

  -- We request a → b. Recovery contributes b → c.
  start = continue (a , tt) {a} {b} ≤-refl zero-≤
    (residualId M idle {a} {b} refl zero-≤)

  -- Reuse the destination and overshoot returned by start.
  -- Both paths already end at c, so both continuations can be empty.
  result =
    let nextWitness , _ , overshoot , _ = start
    in continue nextWitness {b} {c} overshoot slack
         (c , ≤-refl , ≤-refl , refl , isProp≤ _ _)

secondRequestNeedsNoWork : result .snd .fst ≡ Category.id M {c}
secondRequestNeedsNoWork = isProp≤ _ _

-- A concrete transition to b stores b → c in the observation apex. The
-- opposite switch immediately realizes c and retains precisely this slack.
private
  ids : ∀ {x} → small (Category.id M {x})
  ids {a} = tt
  ids {b} = tt
  ids {c} = tt

  up = alignedCorrespondence partial
  down = alignedCorrespondence (S.converseSpan partial)

  trips : ExactTrips (aligned partial) small small up down
  trips = storeBothRecoveries (aligned partial) small small up down
    (alignedReturnability partial {small} finish , alignedReturnability (S.converseSpan partial) {small} finish)

  observed = trips .fst (((a , (a , tt)) , ≤-refl) , tt) {b} zero-≤
  resumed = alignedSpotTripWithSlack (S.converseSpan partial) small small ids
    (observed .fst)

storedSlack : observed .fst .fst .snd ≡ slack
storedSlack = refl

resumedTransition : let _ , _ , _ , h , _ = resumed in h ≡ slack
resumedTransition = refl

-- What if the caller never asks for the work we did in advance?
-- For each A requested, the machine does one extra B. Only A is
-- visible. The two operations commute, so every later request
-- can still be honored. We count outstanding Bs in the bridge.
module AccumulatingSlack where
  open import Cubical.Foundations.HLevels using (isSet×)
  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-zero; +-comm; +-suc; isSetℕ)
  import Towers.Appendix.SlackSpan as Slack
  open import Towers.Appendix.Simulation
  import Towers.Straight.Realizability as Straight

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

  silent : Test jobs
  silent f = f .fst ≡ 0

  layer = Slack.withSlack (idImpl jobs) silent
  private module L = Implementation layer

  -- Leave the previous advance p outstanding and do the requested f.
  commute : Slack.HasResiduals (idImpl jobs) silent
  commute _ (i , j) sp (m , n) =
    tt , (m , n) , (i , j) , sp , ΣPathP (+-comm i m , +-comm j n)

  -- Even a request for A alone causes the machine to do an extra B.
  runAhead : Straight.Realizability (idImpl jobs) silent
  runAhead _ f = tt , (f ⋆⟨ jobs ⟩ (0 , f .fst)) , (0 , f .fst) , refl , refl

  countA : Effect jobs ℕ
  countA f = f .fst

  forward : SplitSimulation layer countA countA
  forward = simulateAfterSlack (idImpl jobs) silent countA countA
    (λ p g sp → cong (_+ g .fst) sp)
    (λ f q sq → cong (f .fst +_) sq ∙ +-zero _)
    (λ _ → refl) (λ p q sp sq → cong₂ _+_ sp sq) commute runAhead

  -- Every machine move also has a match. Even asking for both
  -- directions on this relation imposes no bound on the advance.
  both : Bisimulation layer countA countA
  both = splitSimulation→simulation layer countA countA forward ,
    splitSimulation→simulation (S.converseSpan layer) countA countA
      (λ x f → x , refl , f , refl)

  pending : L.B.ob → ℕ
  pending (((_ , _) , p) , _) = p .snd

  -- Iterate the very matches returned by forward, starting in sync.
  after : ℕ → L.B.ob
  after zero = (((tt , tt) , (0 , 0)) , refl)
  after (suc n) = forward (after n) {tt} (1 , 0) .fst

  pendingAfter : ∀ n → pending (after n) ≡ n
  pendingAfter zero = refl
  pendingAfter (suc n) = cong (_+ 1) (pendingAfter n) ∙ +-comm n 1

  unbounded : (bound : ℕ) → (∀ n → pending (after n) ≤ bound) → ⊥
  unbounded bound fits = <-irrefl (subst (_≤ bound) (pendingAfter (suc bound)) (fits (suc bound)))
