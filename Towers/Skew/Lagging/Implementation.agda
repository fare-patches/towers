{-
  How can we turn an aligned implementation into a skew one that
  remembers how to reach a safe point in each direction? We attach
  a lag to each span. If both budgets allow doing nothing, we can
  recover the original observability and realizability guarantees.

  Suppose we advance the source computation past an assignment to
  resume on the machine. Immediately ask the debugger what changed.
  Even if the machine has taken no steps, the debugger must report
  the assignment. reportIncomingLag proves just that.

  Each trip accounts for the lag stored on arrival and records the
  work needed to reach the next safe point in the outgoing witness.
  ExactTrips means no further recovery is required outside the
  witness. This says nothing about requests issued from a state
  we have already passed. See Examples.Residual.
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

  -- Count the incoming abstract prefix and the outgoing concrete
  -- recovery exactly once, on opposite sides of the same morphism.
  correspondenceWithLags : TransitionCorrespondence withLags
  correspondenceWithLags (((a , x) , p) , _) (((c , y) , k) , _) h f =
    Σ[ g ∈ V.W [ x , y ] ]
      (p ⋆⟨ A ⟩ V.homeTransition g ≡ h) ×
      (V.awayTransition g ≡ f ⋆⟨ C ⟩ k)

  -- No work between switches. Reuse x and its identity morphism.
  -- The abstract transition is exactly the incoming prefix p.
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

  -- Start with an empty abstract prefix. The external recovery d
  -- is an identity up to the paths p and q. Use them to move the
  -- stored recovery k back to z, keeping its budget evidence.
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
