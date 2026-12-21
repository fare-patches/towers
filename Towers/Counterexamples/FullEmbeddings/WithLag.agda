{-
  A machine state can have several source meanings if we allow the
  debugger to advance to different bytecode safe points. What if we
  keep the chosen advance? Full embeddings above then give at most
  one meaning, and uniquely interprets transitions between these
  enriched states.

  Suppose the lower debugger reports the address just before a store.
  Staying there and finishing the store are distinct choices. A change
  between such choices includes the middle transition between the
  chosen addresses. The commuting square checks its effects. We never
  have to infer it by cancelling the store.

  For each direction use the lower witnesses with a lag as the new
  concrete computation. The composite projects into it by forgetting
  only the upper witness. This is a full embedding because the upper
  concrete leg is one. Full embeddings below are needed only
  to read its own witnesses unambiguously from bare machine states.
-}
module Towers.Counterexamples.FullEmbeddings.WithLag where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding using (isEmbedding; ×Monotone↪)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span.Base as S
open import Towers.Implementation
import Towers.Interpretability as Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Budget using (module Budgeted)
open import Towers.Skew.Lagging.Span using (withLag; withOutputLag)
open import Towers.Counterexamples.FullEmbeddings using (hasFullEmbeddings)

open Functor
open SkewImplementation

private
  -- Carry extra data along an embedding without changing it. We
  -- apply this first to the lag, then to its budget evidence.
  keep : ∀ {ℓ} {X Y : Type ℓ} (f : X → Y) (D : Y → Type ℓ) →
    isEmbedding f →
    isEmbedding {B = Σ Y D} (λ (x : Σ X (λ x → D (f x))) → (f (x .fst) , x .snd))
  keep f D emb x y =
    (invEquiv ΣPath≃PathΣ ∙ₑ
     Σ-cong-equiv-fst {B = λ p → PathP (λ i → D (p i)) (x .snd) (y .snd)}
       (cong f , emb (x .fst) (y .fst)) ∙ₑ ΣPath≃PathΣ) .snd

-- The choice of upper layer plays no part in either computation.
module _ {ℓ} {M C : Computation {ℓ}} (L : SkewImplementation M C) where
  RealizationContext : Test M → Computation {ℓ}
  RealizationContext down = DirectionalView.W (withLag (realize L) down)

  ObservationContext : Test M → Computation {ℓ}
  ObservationContext up = DirectionalView.W (withOutputLag (observe L) up)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M) where
  private
    module B = Budgeted U L up down
    module Both = DirectionalSkewView B.composite
    module Upper = DirectionalSkewView U
    module Lower = DirectionalSkewView L
    retainDown : Functor Both.R (RealizationContext L down)
    retainDown .F-ob (((r , s) , d) , sd) = (((Upper.R.concreteState r , s) , d) , sd)
    retainDown .F-hom ((f , g) , sq) = ((Upper.R.concreteTransition f , g) , sq)
    retainDown .F-id = ΣPathP (ΣPathP (Upper.R.concreteLeg .F-id , refl) ,
      isProp→PathP (λ _ → Category.isSetHom M _ _) _ _)
    retainDown .F-seq ((f , _) , _) ((g , _) , _) =
      ΣPathP (ΣPathP (Upper.R.concreteLeg .F-seq f g , refl) ,
        isProp→PathP (λ _ → Category.isSetHom M _ _) _ _)

    retainUp : Functor Both.O (ObservationContext L up)
    retainUp .F-ob (((v , o) , d) , sd) = (((v , Upper.O.concreteState o) , d) , sd)
    retainUp .F-hom ((f , g) , sq) = ((f , Upper.O.concreteTransition g) , sq)
    retainUp .F-id = ΣPathP (ΣPathP (refl , Upper.O.concreteLeg .F-id) ,
      isProp→PathP (λ _ → Category.isSetHom M _ _) _ _)
    retainUp .F-seq ((_ , f) , _) ((_ , g) , _) =
      ΣPathP (ΣPathP (refl , Upper.O.concreteLeg .F-seq f g) ,
        isProp→PathP (λ _ → Category.isSetHom M _ _) _ _)

  realizationWithLag : Implementation A (RealizationContext L down)
  realizationWithLag = S.span Both.R Both.R.abstractLeg retainDown

  observationWithLag : Implementation A (ObservationContext L up)
  observationWithLag = S.span Both.O Both.O.abstractLeg retainUp

  -- Lifting a transition only needs full faithfulness above.
  -- Keep the lower transition and the commuting square unchanged.
  fullyFaithfulWithLag : Implementation.isFullyFaithful (realize U) →
    Implementation.isFullyFaithful (S.converseSpan (observe U)) →
    Implementation.isFullyFaithful realizationWithLag × Implementation.isFullyFaithful observationWithLag
  fullyFaithfulWithLag r o .fst (((x , y) , d) , _) (((x' , y') , e) , _) =
    Σ-cong-equiv-fst
      {B = λ w → (d ⋆⟨ M ⟩ Lower.R.abstractTransition (w .snd)) ≡ (w .fst ⋆⟨ M ⟩ e)}
      (≃-× (_ , r x x') (idEquiv (Lower.R [ y , y' ]))) .snd
  fullyFaithfulWithLag r o .snd (((x , y) , d) , _) (((x' , y') , e) , _) =
    Σ-cong-equiv-fst
      {B = λ w → (d ⋆⟨ M ⟩ w .snd) ≡ (Lower.O.abstractTransition (w .fst) ⋆⟨ M ⟩ e)}
      (≃-× (idEquiv (Lower.O [ x , x' ])) (_ , o y y')) .snd

  -- Recovering the upper witness from the enriched state also
  -- requires the upper concrete leg to embed states.
  fullEmbeddingsWithLag : hasFullEmbeddings U →
    Implementation.isFullEmbedding realizationWithLag × Implementation.isFullEmbedding observationWithLag
  fullEmbeddingsWithLag (r , o) .fst .fst =
    let pair = ×Monotone↪ (Upper.R.concreteState , r .fst)
                 ((λ x → x) , λ _ _ → idEquiv _ .snd)
        lag = λ (w : Category.ob M × Lower.R.ob) → M [ w .fst , Lower.R.abstractState (w .snd) ]
    in keep _ (λ (w : Σ _ lag) → down (w .snd)) (keep _ lag (pair .snd))
  fullEmbeddingsWithLag (r , o) .snd .fst =
    let pair = ×Monotone↪ ((λ x → x) , λ _ _ → idEquiv _ .snd)
                 (Upper.O.concreteState , o .fst)
        lag = λ (w : Lower.O.ob × Category.ob M) → M [ Lower.O.abstractState (w .fst) , w .snd ]
    in keep _ (λ (w : Σ _ lag) → up (w .snd)) (keep _ lag (pair .snd))
  fullEmbeddingsWithLag (r , o) .fst .snd = fullyFaithfulWithLag (r .snd) (o .snd) .fst
  fullEmbeddingsWithLag (r , o) .snd .snd = fullyFaithfulWithLag (r .snd) (o .snd) .snd
