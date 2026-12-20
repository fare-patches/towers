{-
  Different choices of safe points can give a concrete state different
  meanings. Once the starting realization and final observation have
  been supplied, we can still ask for a unique interpretation of the
  run, including its evidence. This property survives comma composition
  even when the composite no longer embeds checkpoints into states.
-}
module Towers.Skew.EffectMeaning where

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
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Excursion
  using (ExcursionThroughConcrete; observeTransition)
open import Towers.Skew.Forward
open import Towers.Skew.Budget using (module Budgeted)

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module R = View (realize I)
    module O = View (observe I)

  isEffectMeaningUnique : TransitionCorrespondence I → Type ℓ
  isEffectMeaningUnique rel = ∀ r o (f : C [ R.concrete r , O.φ ⟅ o ⟆ ]) →
    isContr (Σ[ h ∈ A [ R.φ ⟅ r ⟆ , O.concrete o ] ] rel r o h f)

  observedMeaning : (read : ExcursionThroughConcrete I) →
    isEffectMeaningUnique (observedEffects I read)
  observedMeaning read r o f = isContrSingl (observeTransition I read r o f)

  -- A recovery algorithm need only choose where and how to stop.
  -- The entire prefix and suffix then determine the reported effect.
  recoverMeaning : {rel : TransitionCorrespondence I} {S : Test C} →
    isEffectMeaningUnique rel →
    ((r : R.O.ob) {z : Category.ob C} → C [ R.concrete r , z ] →
      Σ[ o ∈ O.O.ob ] Σ[ k ∈ C [ z , O.φ ⟅ o ⟆ ] ] S k) →
    ForwardObservation I rel S
  recoverMeaning unique recover r f with recover r f
  ... | o , k , sk = o , k , sk , unique r o (f ⋆⟨ C ⟩ k) .fst

  -- The recovery must select a concrete transition. At its endpoint
  -- mere observability suffices because the witness is unique.
  recoverAtCheckpoint : {rel : TransitionCorrespondence I} {S : Test C} →
    isEmbedding (Functor.F-ob O.φ) → isEffectMeaningUnique rel →
    ((r : R.O.ob) {z : Category.ob C} → C [ R.concrete r , z ] →
      Σ[ c ∈ Category.ob C ] Σ[ k ∈ C [ z , c ] ] S k ×
        PT.∥ View.ObservationWitness (converseSpan (observe I)) c ∥₁) →
    ForwardObservation I rel S
  recoverAtCheckpoint {rel} {S} emb unique stop =
    recoverMeaning {rel} {S} unique λ r {z} f →
      let c , k , sk , exists = stop r f
          o , p = PT.rec (isEmbedding→hasPropFibers emb c) (λ w → w) exists
      in o , subst (λ b → Σ[ d ∈ C [ z , b ] ] S d) (sym p) (k , sk)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open View I

  alignedMeaning : Functor.isFullyFaithful j →
    isEffectMeaningUnique (aligned I) (alignedEffects I)
  alignedMeaning ff x y f =
    isContrRetract (λ { (h , g , p , q) → (g , q) , h , p })
      (λ { ((g , q) , h , p) → h , g , p , q }) (λ _ → refl)
      (isContrΣ (ff x y .isEquiv.equiv-proof f)
        (λ w → isContrSingl (Functor.F-hom φ (w .fst))))

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M)
         (hi : TransitionCorrespondence U)
         (lo : TransitionCorrespondence L)
         where
  private module B = Budgeted U L up down

  -- First interpret below. The two stored lags then determine the
  -- whole middle transition to interpret above.
  uniqueMeaningCompose : isEffectMeaningUnique U hi →
    isEffectMeaningUnique L lo → isEffectMeaningUnique B.composite
      (compositeEffects U L up down hi lo)
  uniqueMeaningCompose upper below
      (((r , s) , d) , _) (((v , o) , u) , _) f =
    isContrRetract (λ { (h , m , q , p) → (m , q) , h , p })
      (λ { ((m , q) , h , p) → h , m , q , p }) (λ _ → refl)
      (isContrΣ (below s v f)
        (λ w → upper r o ((d ⋆⟨ M ⟩ w .fst) ⋆⟨ M ⟩ u)))

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M) (hi : ExcursionThroughConcrete U)
         (lo : ExcursionThroughConcrete L) where
  private module B = Budgeted U L up down

  -- Composing the two graphs retains a middle effect and its proof.
  -- The lower observation determines that pair uniquely.
  observedEffectsCompose : ∀ r o h f →
    compositeEffects U L up down (observedEffects U hi) (observedEffects L lo)
      r o h f ≃ observedEffects B.composite (B.observation hi lo) r o h f
  observedEffectsCompose (((r , s) , d) , _) (((v , o) , u) , _) h f =
    compEquiv (invEquiv Σ-assoc-≃)
      (Σ-contractFst
        {B = λ w → observedEffects U hi r o h ((d ⋆⟨ M ⟩ w .fst) ⋆⟨ M ⟩ u)}
        (observedMeaning L lo s v f))
