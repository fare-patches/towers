{-
  Weak, ordinary and faithful interpretability survive stacking.
  StrongComposition considers when the stack also determines the
  endpoint witnesses.
  The realization and observation witnesses fix both slack transitions. To interpret
  the whole computation, include the work done during both slack transitions.

  Suppose a service sends a header while realizing the request,
  the body during machine execution, and a trailer while reaching
  the observation point. The lower layer accounts for the body in
  bytecode. The upper layer interprets the entire bytecode transition,
  including the header and trailer, as one source transition.
-}
module Towers.Skew.Interpretability.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (∃!-compose)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.Trips
open import Towers.Test
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv)
open import Towers.Skew.Excursion
open import Towers.Skew.Budget using (module Budgeted)
open import Towers.Skew.Interpretability

open Excursion using (takeHome)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M)
         (hi : TransitionCorrespondence U)
         (lo : TransitionCorrespondence L)
         where
  private module B = Budgeted U L up down

  private
    stack = B.composite
    rel = compositeCorrespondence U L up down hi lo

  -- The lower answer m and its evidence become part of the
  -- evidence for the source answer h. We only need existence here.
  weakInterpretabilityCompose : WeakInterpretability U hi →
    WeakInterpretability L lo → WeakInterpretability stack rel
  weakInterpretabilityCompose upper lower
      (((r , s) , d) , _) (((v , o) , u) , _) f =
    PT.rec PT.squash₁ (λ (m , p) →
      PT.map (λ (h , q) → h , m , p , q)
        (upper r o ((d ⋆⟨ M ⟩ m) ⋆⟨ M ⟩ u))) (lower s v f)

  agreementCompose : Agreement U hi → Agreement L lo → Agreement stack rel
  agreementCompose upper lower
      (((r , s) , d) , _) (((v , o) , u) , _) f
      (h , m , p , q) (k , n , a , b) =
    let same = lower s v f (m , p) (n , a)
    in upper r o ((d ⋆⟨ M ⟩ n) ⋆⟨ M ⟩ u)
      (h , subst (λ t → hi r o h ((d ⋆⟨ M ⟩ t) ⋆⟨ M ⟩ u)) same q) (k , b)

  interpretabilityCompose : Interpretability U hi → Interpretability L lo →
    Interpretability stack rel
  interpretabilityCompose (u , a) (l , b) =
    weakInterpretabilityCompose u l , agreementCompose a b

  -- Below, s and v fix how we entered and left the machine.
  -- Its transition f determines a unique bytecode transition m
  -- with evidence. Above, r and o fix the source states. Interpret
  -- the realization slack d, then m, then the observation slack u as
  -- one transition. Both slack transitions are already fixed by the witnesses.
  -- ∃!-compose puts the source answer h first and keeps m as evidence.
  faithfulInterpretabilityCompose : FaithfulInterpretability U hi →
    FaithfulInterpretability L lo → FaithfulInterpretability B.composite
      (compositeCorrespondence U L up down hi lo)
  faithfulInterpretabilityCompose upper below
      (((r , s) , d) , _) (((v , o) , u) , _) f =
    ∃!-compose {Q = λ m h → hi r o h ((d ⋆⟨ M ⟩ m) ⋆⟨ M ⟩ u)}
      (below s v f) (λ w → upper r o ((d ⋆⟨ M ⟩ w .fst) ⋆⟨ M ⟩ u))

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  -- If the observer defines correctness, its own answer is correct
  -- by construction. An independent specification needs its own proof.
  observedFaithfulInterpretability : (read : ExcursionThroughConcrete I) →
    FaithfulInterpretability I (observedCorrespondence I read)
  observedFaithfulInterpretability read r o f = isContrSingl (read .takeHome r o f)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M) (hi : ExcursionThroughConcrete U)
         (lo : ExcursionThroughConcrete L) where
  private module B = Budgeted U L up down

  -- Keep the intermediate answer m explicitly or call the composed
  -- excursion directly. The equivalence removes m and its evidence
  -- because lo has exactly one answer for these endpoints.
  observedCorrespondenceCompose : ∀ r o h f →
    compositeCorrespondence U L up down (observedCorrespondence U hi) (observedCorrespondence L lo)
      r o h f ≃ observedCorrespondence B.composite (B.observation hi lo) r o h f
  observedCorrespondenceCompose (((r , s) , d) , _) (((v , o) , u) , _) h f =
    compEquiv (invEquiv Σ-assoc-≃)
      (Σ-contractFst
        {B = λ w → observedCorrespondence U hi r o h ((d ⋆⟨ M ⟩ w .fst) ⋆⟨ M ⟩ u)}
        (observedFaithfulInterpretability L lo s v f))
