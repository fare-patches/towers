{-
  Given this way to realize the input and this way to observe the
  result, every intervening concrete transition must have exactly
  one witnessed interpretation as an abstract transition.

  Suppose we realize an unpaid invoice and later observe it paid.
  The abstract transition must account for the payment. Even if the
  machine state stayed put, a lag at either switch may have done the
  work. If the invoice stays unpaid, an abstract identity may be
  perfectly sound. Liveness asks whether progress can stall.

  When stacking layers we interpret the machine transition
  below, then include both lags in the transition we interpret above.

  The correspondence specifies which interpretations count as correct
  and what evidence they require. Soundness fixes both witnesses.
  Finding an observation, making progress and comparing reports when
  we move a switch (Excursion.before and after) are separate questions.

  With the shared span's own correspondence, this is precisely
  full faithfulness of its concrete leg. See alignedSoundness.
-}
module Towers.Skew.Soundness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; isPropIsEquiv; propBiimpl→Equiv; compEquiv; invEquiv)
open import Cubical.Foundations.HLevels using (isContrΣ; isContrRetract; isPropΠ2; isPropΠ3)
open import Cubical.Functions.Embedding
  using (isEmbedding; isEmbedding→hasPropFibers)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
import Towers.Soundness as Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Excursion
open import Towers.Skew.Trips
open import Towers.Skew.Budget using (module Budgeted)

open SkewImplementation
open Excursion using (takeHome)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewView I

  -- Fix realization r, observation o and concrete transition f before
  -- asking for the abstract transition h. The pair (h , p) contains
  -- the answer and the evidence p required by rel. isContr supplies
  -- one such pair and identifies every other valid pair with it.
  isSound : TransitionCorrespondence I → Type ℓ
  isSound rel =
    ∀ r o (f : C [ R.concreteState r , O.concreteState o ]) →
    isContr (Σ[ h ∈ A [ R.abstractState r , O.abstractState o ] ] rel r o h f)

  -- If read itself defines which reports are correct, it suffices
  -- to return takeHome's answer. This says nothing about whether
  -- read meets an independently specified correspondence.
  observedEffectsSound : (read : ExcursionThroughConcrete I) →
    isSound (observedEffects I read)
  observedEffectsSound read r o f = isContrSingl (read .takeHome r o f)

  -- Given soundness, the debugger only has to choose an observation
  -- o and an allowed recovery k to reach it. Soundness interprets
  -- the entire transition f followed by k, including any effects of k.
  observeFromRecovery : {rel : TransitionCorrespondence I} {S : Test C} →
    isSound rel →
    ((r : R.ob) {z : Category.ob C} → C [ R.concreteState r , z ] →
      Σ[ o ∈ O.ob ] Σ[ k ∈ C [ z , O.concreteState o ] ] S k) →
    Observability I rel S
  observeFromRecovery unique recover r f with recover r f
  ... | o , k , sk = o , k , sk , unique r o (f ⋆⟨ C ⟩ k) .fst

  -- What if the debugger supplies k and knows its destination c
  -- is observable, but does not supply o? Here we additionally assume
  -- that c determines o. This lets us recover o from mere existence.
  -- Soundness alone allows several witnesses at c.
  observeAtSafePoint : {rel : TransitionCorrespondence I} {S : Test C} →
    isEmbedding O.concreteState → isSound rel →
    ((r : R.ob) {z : Category.ob C} → C [ R.concreteState r , z ] →
      Σ[ c ∈ Category.ob C ] Σ[ k ∈ C [ z , c ] ] S k ×
        PT.∥ View.ObservationWitness (converseSpan (observe I)) c ∥₁) →
    Observability I rel S
  observeAtSafePoint {rel} {S} emb unique stop =
    observeFromRecovery {rel} {S} unique λ r {z} f →
      let c , k , sk , exists = stop r f
          o , p = PT.rec (isEmbedding→hasPropFibers emb c) (λ w → w) exists
      in o , subst (λ b → Σ[ d ∈ C [ z , b ] ] S d) (sym p) (k , sk)

private
  -- We compute in two stages. First find the unique intermediate
  -- answer m with evidence p, then the unique h with evidence q.
  -- The correspondence exposes h first, keeping m as evidence.
  uniqueInStages : ∀ {ℓ} {M H : Type ℓ} {P : M → Type ℓ}
    {Q : M → H → Type ℓ} →
    isContr (Σ[ m ∈ M ] P m) →
    ((w : Σ[ m ∈ M ] P m) → isContr (Σ[ h ∈ H ] Q (w .fst) h)) →
    isContr (Σ[ h ∈ H ] Σ[ m ∈ M ] P m × Q m h)
  uniqueInStages first second =
    isContrRetract (λ { (h , m , p , q) → (m , p) , h , q })
      (λ { ((m , p) , h , q) → h , m , p , q }) (λ _ → refl)
      (isContrΣ first second)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open View I

  -- Full faithfulness of j gives a unique witness transition g over f.
  -- Projecting g through φ then determines h. No embedding of states
  -- is needed here because x and y are already fixed.
  alignedSound : Implementation.isSound I →
    isSound (aligned I) (alignedEffects I)
  alignedSound ff x y f =
    uniqueInStages {Q = λ g h → Functor.F-hom φ g ≡ h}
      (ff x y .isEquiv.equiv-proof f)
      (λ w → isContrSingl (Functor.F-hom φ (w .fst)))

  -- Conversely, forget the abstract answer h. We can reconstruct
  -- it from the lift g, so the lift itself is unique.
  soundAligned : isSound (aligned I) (alignedEffects I) →
    Implementation.isSound I
  soundAligned unique x y .isEquiv.equiv-proof f =
    isContrRetract (λ { (g , p) → Functor.F-hom φ g , g , p , refl })
      (λ { (_ , g , p , _) → g , p }) (λ _ → refl) (unique x y f)

  -- In the aligned case the evidence contains the lift itself.
  -- Even two lifts with the same abstract effect would violate uniqueness.
  alignedSoundness : Implementation.isSound I ≃ isSound (aligned I) (alignedEffects I)
  alignedSoundness = propBiimpl→Equiv
    (isPropΠ2 λ _ _ → isPropIsEquiv _)
    (isPropΠ3 λ _ _ _ → isPropIsContr)
    alignedSound soundAligned

soundId : ∀ {ℓ} (C : Computation {ℓ}) →
  isSound (aligned (idImpl C)) (alignedEffects (idImpl C))
soundId C = alignedSound (idImpl C) (Implementation.soundId {A = C})

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M)
         (hi : TransitionCorrespondence U)
         (lo : TransitionCorrespondence L)
         where
  private module B = Budgeted U L up down

  -- Below, s and v fix how we entered and left the machine.
  -- Its transition f determines a unique bytecode transition m
  -- with evidence. Above, r and o fix the source states. Interpret
  -- the realization lag d, then m, then the observation lag u as
  -- one transition. Both lags are already fixed by the witnesses.
  soundCompose : isSound U hi →
    isSound L lo → isSound B.composite
      (compositeEffects U L up down hi lo)
  soundCompose upper below
      (((r , s) , d) , _) (((v , o) , u) , _) f =
    uniqueInStages {Q = λ m h → hi r o h ((d ⋆⟨ M ⟩ m) ⋆⟨ M ⟩ u)}
      (below s v f) (λ w → upper r o ((d ⋆⟨ M ⟩ w .fst) ⋆⟨ M ⟩ u))

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M) (hi : ExcursionThroughConcrete U)
         (lo : ExcursionThroughConcrete L) where
  private module B = Budgeted U L up down

  -- Keep the intermediate answer m explicitly or call the composed
  -- excursion directly. The equivalence removes m and its evidence
  -- because lo has exactly one answer for these endpoints.
  observedEffectsCompose : ∀ r o h f →
    compositeEffects U L up down (observedEffects U hi) (observedEffects L lo)
      r o h f ≃ observedEffects B.composite (B.observation hi lo) r o h f
  observedEffectsCompose (((r , s) , d) , _) (((v , o) , u) , _) h f =
    compEquiv (invEquiv Σ-assoc-≃)
      (Σ-contractFst
        {B = λ w → observedEffects U hi r o h ((d ⋆⟨ M ⟩ w .fst) ⋆⟨ M ⟩ u)}
        (observedEffectsSound L lo s v f))
