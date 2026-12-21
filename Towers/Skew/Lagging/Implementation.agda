{-
  We turn an aligned implementation into a skew implementation
  by incorporating the lag into the witnesses of observation
  and realization. Each witness records a transition from the
  current state to a safe point of the aligned implementation,
  together with the original witness at that safe point.

  This lets us make every concrete state observable, every
  abstract state realizable, or both, provided we can always
  reach a safe point within the corresponding budget.

  Suppose we interrupt an assignment just before the store.
  The aligned implementation can observe only after the store.
  The skew implementation can already give the observation
  “finish the store, then read slot 3”.

  For states, Skew.Lagging.Span.totalAfterEquiv establishes
  totality independently in each direction.

  For transitions, we prove here that observability and
  realizability within budget become observability and
  realizability without additional lag. Conversely, if both
  budgets admit doing nothing, we recover the original guarantees.

  Being able to interrupt anywhere does not guarantee we can
  resume exactly where we stopped. Observation and resumption
  can each incur their own lag. To resume at the interrupted
  instruction, a debugger can simulate the advances while leaving
  the concrete computation untouched. Even then, which parts of
  the predicted transition and resulting state are already
  committed? Unless the remaining choices are immaterial to the
  user, the debugger must distinguish predictions from commitments.
  The theorems here give no such distinction.
-}
module Towers.Skew.Lagging.Implementation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
open import Towers.Test
import Towers.Observation.Base as Aligned
open import Towers.Skew.Base
open import Towers.Skew.Lag using (identityLag)
import Towers.Skew.Lagging.Span as Span
open import Towers.Skew.Trips
open import Towers.Skew.BoundedSpotTrips using (BoundedSpotTrip)

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (P : Test A) (S : Test C) where
  private module V = View I

  -- P tests the advance in A on the way down. S tests the advance
  -- in C on the way up. Each remains attached to its own witness.
  withLags : SkewImplementation A C
  withLags .realize = Span.withLag I P
  withLags .observe = Span.withLag (converseSpan I) S

  -- We started by advancing the abstract computation by p to safe
  -- point x. After concrete transition f we propose to advance by k
  -- to safe point y. What abstract transition h accounts for it all?
  -- Find one aligned transition g from x to y. Its concrete part
  -- must cover f followed by k. Prepend p to its abstract part.
  correspondenceWithLags : TransitionCorrespondence withLags
  correspondenceWithLags (((a , x) , p) , _) (((c , y) , k) , _) h f =
    Σ[ g ∈ V.W [ x , y ] ]
      (p ⋆⟨ A ⟩ V.homeTransition g ≡ h) ×
      (V.awayTransition g ≡ f ⋆⟨ C ⟩ k)

  -- Realize and immediately observe. If S allows us to stay at x,
  -- we can report exactly the abstract advance p made on departure.
  -- Reuse x and take g to be its identity. Other reports may exist.
  reportIncomingLag : (∀ {c} → S (Category.id C {c})) →
    BoundedSpotTrip withLags correspondenceWithLags P (identityLag C)
  reportIncomingLag ids (((a , x) , p) , sp) =
    Span.alreadySafe (converseSpan I) S ids x ,
    Category.id C , (refl , refl) , p , sp , V.W.id ,
    (cong (λ u → p ⋆⟨ A ⟩ u) (Functor.F-id V.homeLeg) ∙ Category.⋆IdR A p) ,
    (Functor.F-id V.awayLeg ∙ sym (Category.⋆IdL C (Category.id C)))

  -- obs supplies k after f. Put k inside the new observation at z.
  -- The extra transition required outside that observation is now
  -- the identity. The report still includes the incoming prefix p.
  storeRecovery : Aligned.Observability I S →
    Observability withLags correspondenceWithLags (identityLag C)
  storeRecovery obs (((a , x) , p) , _) {z} f with obs x f
  ... | y , g , k , sk , eq =
    (((z , y) , k) , sk) , Category.id C , (refl , refl) ,
    (p ⋆⟨ A ⟩ V.homeTransition g) , g , refl ,
    eq ∙ cong (λ u → u ⋆⟨ C ⟩ k) (sym (Category.⋆IdR C f))

  -- P must allow us to start at x without advancing.
  -- The paths p and q identify the extra recovery d with doing
  -- nothing at z. Use them to make k start at z, keeping the
  -- proof that k meets its budget.
  recoverObservation : (∀ {a} → P (Category.id A {a})) →
    Observability withLags correspondenceWithLags (identityLag C) →
    Aligned.Observability I S
  recoverObservation ids report x {z} f
    with report (Span.alreadySafe I P ids x) f
  ... | (((w , y) , k) , sk) , d , (p , q) , _ , g , _ , eq =
    let t , st , e = subst (λ (u : Σ[ b ∈ Category.ob C ] C [ z , b ]) →
          Σ[ t ∈ C [ u .fst , V.awayState y ] ]
            S t × (V.awayTransition g ≡ ((f ⋆⟨ C ⟩ u .snd) ⋆⟨ C ⟩ t)))
          (λ i → p i , q i) (k , sk , eq)
    in y , g , t , st , e ∙ cong (λ u → u ⋆⟨ C ⟩ t) (Category.⋆IdR C f)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (P : Test A) (S : Test C) where
  private skew = withLags I P S

  -- Exact here concerns the external recovery in either direction.
  -- The stored prefixes may still advance both computations.
  ExactTrips : Type ℓ
  ExactTrips =
    Observability skew (correspondenceWithLags I P S) (identityLag C) ×
    Realizability skew
      (correspondenceWithLags (converseSpan I) S P) (identityLag A)

  storeBothRecoveries : Aligned.ObservabilityAndRealizability I P S → ExactTrips
  storeBothRecoveries (obs , real) =
    storeRecovery I P S obs , storeRecovery (converseSpan I) S P real

  recoverBothDirections : (∀ {a} → P (Category.id A {a})) →
    (∀ {c} → S (Category.id C {c})) →
    ExactTrips → Aligned.ObservabilityAndRealizability I P S
  recoverBothDirections idA idC (obs , real) =
    recoverObservation I P S idA obs ,
    recoverObservation (converseSpan I) S P idC real
