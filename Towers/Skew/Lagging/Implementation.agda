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

module _ {ℓ} {Home Away : Computation {ℓ}} (I : Implementation Home Away)
         (P : Test Home) (S : Test Away) where
  private module V = View I

  -- Going away, we store a short advance at home (tested by P).
  -- Coming home, we store a short advance away (tested by S).
  withLags : SkewImplementation Home Away
  withLags .going = Span.withLag I P
  withLags .coming = Span.withLag (converseSpan I) S

  -- We advanced by p at home to leave from x. After f away,
  -- we propose to advance by k to return from y. Which transition
  -- h at home accounts for the whole trip? Find a single aligned
  -- transition g from x to y. At home, prefix its projection with
  -- p to get h. Away, its projection must be f followed by k.
  correspondenceWithLags : TransitionCorrespondence withLags
  correspondenceWithLags (((_ , x) , p) , _) (((_ , y) , k) , _) h f =
    Σ[ g ∈ V.W [ x , y ] ]
      (p ⋆⟨ Home ⟩ V.homeTransition g ≡ h) ×
      (V.awayTransition g ≡ f ⋆⟨ Away ⟩ k)

  -- Switch straight back. If S allows doing nothing away, we can
  -- reuse x and take g to be its identity. Then the transition at
  -- home is exactly the advance p we made on departure.
  spotTrip : (∀ {z} → S (Category.id Away {z})) →
    BoundedSpotTrip withLags correspondenceWithLags P (identityLag Away)
  spotTrip ids (((_ , x) , p) , sp) =
    Span.alreadySafe (converseSpan I) S ids x ,
    Category.id Away , (refl , refl) , p , sp , V.W.id ,
    (cong (λ u → p ⋆⟨ Home ⟩ u) (Functor.F-id V.homeLeg) ∙ Category.⋆IdR Home p) ,
    (Functor.F-id V.awayLeg ∙ sym (Category.⋆IdL Away (Category.id Away)))

  -- The aligned trip supplies k after f. Store k in the return
  -- witness at z, where f ended. No further advance is needed
  -- away. The transition at home still includes p.
  storeRecovery : Aligned.Returnability I S →
    Returnability withLags correspondenceWithLags (identityLag Away)
  storeRecovery travel (((_ , x) , p) , _) {z} f with travel x f
  ... | y , g , k , sk , eq =
    (((z , y) , k) , sk) , Category.id Away , (refl , refl) ,
    (p ⋆⟨ Home ⟩ V.homeTransition g) , g , refl ,
    eq ∙ cong (λ u → u ⋆⟨ Away ⟩ k) (sym (Category.⋆IdR Away f))

  -- P must allow us to start at x without advancing.
  -- The paths p and q identify the extra recovery d with doing
  -- nothing at z. Use them to make k start at z, keeping the
  -- proof that k meets its budget.
  recoverReturnability : (∀ {z} → P (Category.id Home {z})) →
    Returnability withLags correspondenceWithLags (identityLag Away) →
    Aligned.Returnability I S
  recoverReturnability ids travel x {z} f
    with travel (Span.alreadySafe I P ids x) f
  ... | (((w , y) , k) , sk) , d , (p , q) , _ , g , _ , eq =
    let t , st , e = subst (λ (u : Σ[ b ∈ Category.ob Away ] Away [ z , b ]) →
          Σ[ t ∈ Away [ u .fst , V.awayState y ] ]
            S t × (V.awayTransition g ≡ ((f ⋆⟨ Away ⟩ u .snd) ⋆⟨ Away ⟩ t)))
          (λ i → p i , q i) (k , sk , eq)
    in y , g , t , st , e ∙ cong (λ u → u ⋆⟨ Away ⟩ t) (Category.⋆IdR Away f)

-- With the abstract computation at home, we return by observation.
-- With the concrete computation at home, we return by realization.
-- Reversing the span exchanges the budgets P and S as well.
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
    recoverReturnability I P S idA obs ,
    recoverReturnability (converseSpan I) S P idC real
