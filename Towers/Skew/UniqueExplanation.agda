{-
  Once we know how execution started and how we observed its end,
  does the concrete transition have exactly one abstract explanation?
  We prove that uniqueness with these endpoints fixed survives
  composition, even when the concrete state alone has several meanings.

  A machine address might be shared by two source locations. Fix
  which location we entered from and which one the debugger reports.
  We can now ask what the intervening instructions accomplished
  without having to infer either location from the address alone.

  We require a unique pair consisting of the explanation and its
  evidence. In Agda, isContr gives one such pair and identifies
  every other pair with it. In the composite we first determine the
  middle transition, then interpret it together with both fixed lags.
-}
module Towers.Skew.UniqueExplanation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; compEquiv; invEquiv)
open import Cubical.Foundations.HLevels using (isContrΣ; isContrRetract)
open import Cubical.Functions.Embedding
  using (isEmbedding; isEmbedding→hasPropFibers)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
import Towers.Soundness.Base as Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Excursion
open import Towers.Skew.Trip
open import Towers.Skew.Budget using (module Budgeted)

open SkewImplementation
open Excursion using (takeHome)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewView I

  -- Fix realization r, observation o and concrete transition f before
  -- asking for the abstract h and evidence relating h to f.
  hasUniqueExplanation : TransitionCorrespondence I → Type ℓ
  hasUniqueExplanation rel =
    ∀ r o (f : C [ R.concreteState r , O.concreteState o ]) →
    isContr (Σ[ h ∈ A [ R.abstractState r , O.abstractState o ] ] rel r o h f)

  -- For the graph of read, h must be exactly the answer of takeHome.
  observationExplainsUniquely : (read : ExcursionThroughConcrete I) →
    hasUniqueExplanation (observedEffects I read)
  observationExplainsUniquely read r o f = isContrSingl (read .takeHome r o f)

  -- A recovery algorithm need only choose where and how to stop.
  -- The entire prefix and suffix then determine the reported effect.
  observeFromRecovery : {rel : TransitionCorrespondence I} {S : Test C} →
    hasUniqueExplanation rel →
    ((r : R.ob) {z : Category.ob C} → C [ R.concreteState r , z ] →
      Σ[ o ∈ O.ob ] Σ[ k ∈ C [ z , O.concreteState o ] ] S k) →
    Trip I rel S
  observeFromRecovery unique recover r f with recover r f
  ... | o , k , sk = o , k , sk , unique r o (f ⋆⟨ C ⟩ k) .fst

  -- The recovery must select a concrete transition. At its endpoint
  -- mere observability suffices because the witness is unique.
  observeAtSafePoint : {rel : TransitionCorrespondence I} {S : Test C} →
    isEmbedding O.concreteState → hasUniqueExplanation rel →
    ((r : R.ob) {z : Category.ob C} → C [ R.concreteState r , z ] →
      Σ[ c ∈ Category.ob C ] Σ[ k ∈ C [ z , c ] ] S k ×
        PT.∥ View.ObservationWitness (converseSpan (observe I)) c ∥₁) →
    Trip I rel S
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
  alignedExplanationUnique : Implementation.isSound I →
    hasUniqueExplanation (aligned I) (alignedEffects I)
  alignedExplanationUnique ff x y f =
    uniqueInStages {Q = λ g h → Functor.F-hom φ g ≡ h}
      (ff x y .isEquiv.equiv-proof f)
      (λ w → isContrSingl (Functor.F-hom φ (w .fst)))

  -- Conversely, forget the abstract answer h. We can reconstruct
  -- it from the lift g, so the lift itself is unique.
  uniqueExplanation→sound : hasUniqueExplanation (aligned I) (alignedEffects I) →
    Implementation.isSound I
  uniqueExplanation→sound unique x y .isEquiv.equiv-proof f =
    isContrRetract (λ { (g , p) → Functor.F-hom φ g , g , p , refl })
      (λ { (_ , g , p , _) → g , p }) (λ _ → refl) (unique x y f)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M)
         (hi : TransitionCorrespondence U)
         (lo : TransitionCorrespondence L)
         where
  private module B = Budgeted U L up down

  -- First interpret below. The two stored lags then determine the
  -- whole middle transition to interpret above.
  uniqueExplanationCompose : hasUniqueExplanation U hi →
    hasUniqueExplanation L lo → hasUniqueExplanation B.composite
      (compositeEffects U L up down hi lo)
  uniqueExplanationCompose upper below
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
        (observationExplainsUniquely L lo s v f))
