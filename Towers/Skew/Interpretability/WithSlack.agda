{-
  If the machine state leaves the choice of slack open, keep the
  lower witness, the slack and its budget evidence. The slack tells
  us which middle state the upper layer used. If that state
  determines the upper witness, we need no further bookkeeping.

  Suppose a debugger can read a variable before or after a store.
  Keeping the chosen bytecode advance distinguishes those two
  observations. When the observation changes, we also keep the
  transition between the chosen bytecode states.

  uniqueEndpointsWithSlack requires only unique upper endpoints.
  The lower layer need not be strongly interpretable because we retain its
  witness. If the two upper concrete legs are full embeddings,
  strongWithSlack also recovers the transitions within each
  kind of witness. The two enriched computations can differ.
-}
module Towers.Skew.Interpretability.WithSlack where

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
open import Towers.Skew.Slack.Span using (withSlack; withOutputSlack)
open import Towers.Skew.Interpretability.Strong using (BothLegsFullEmbeddings; UniqueEndpoints)

open Functor
open SkewImplementation

private
  -- Carry extra data along an embedding without changing it. We
  -- apply this first to the slack, then to its budget evidence.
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
  RealizationContext down = DirectionalView.W (withSlack (realize L) down)

  ObservationContext : Test M → Computation {ℓ}
  ObservationContext up = DirectionalView.W (withOutputSlack (observe L) up)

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

  realizationWithSlack : Implementation A (RealizationContext L down)
  realizationWithSlack = S.span Both.R Both.R.abstractLeg retainDown

  observationWithSlack : Implementation A (ObservationContext L up)
  observationWithSlack = S.span Both.O Both.O.abstractLeg retainUp

  -- Lifting a transition only needs full faithfulness above.
  -- Keep the lower transition and the commuting square unchanged.
  fullyFaithfulWithSlack : Implementation.isFullyFaithful (realize U) →
    Implementation.isFullyFaithful (S.converseSpan (observe U)) →
    Implementation.isFullyFaithful realizationWithSlack × Implementation.isFullyFaithful observationWithSlack
  fullyFaithfulWithSlack r o .fst (((x , y) , d) , _) (((x' , y') , e) , _) =
    Σ-cong-equiv-fst
      {B = λ w → (d ⋆⟨ M ⟩ Lower.R.abstractTransition (w .snd)) ≡ (w .fst ⋆⟨ M ⟩ e)}
      (≃-× (_ , r x x') (idEquiv (Lower.R [ y , y' ]))) .snd
  fullyFaithfulWithSlack r o .snd (((x , y) , d) , _) (((x' , y') , e) , _) =
    Σ-cong-equiv-fst
      {B = λ w → (d ⋆⟨ M ⟩ w .snd) ≡ (Lower.O.abstractTransition (w .fst) ⋆⟨ M ⟩ e)}
      (≃-× (idEquiv (Lower.O [ x , x' ])) (_ , o y y')) .snd

  -- Once we retain the lower witness and the slack, only the upper
  -- witness is missing. Its concrete state is supplied by the slack.
  uniqueEndpointsWithSlack : UniqueEndpoints U →
    isEmbedding (F-ob retainDown) × isEmbedding (F-ob retainUp)
  uniqueEndpointsWithSlack (r , o) .fst =
    let pair = ×Monotone↪ (Upper.R.concreteState , r)
                 ((λ x → x) , λ _ _ → idEquiv _ .snd)
        slack = λ (w : Category.ob M × Lower.R.ob) → M [ w .fst , Lower.R.abstractState (w .snd) ]
    in keep _ (λ (w : Σ _ slack) → down (w .snd)) (keep _ slack (pair .snd))
  uniqueEndpointsWithSlack (r , o) .snd =
    let pair = ×Monotone↪ ((λ x → x) , λ _ _ → idEquiv _ .snd)
                 (Upper.O.concreteState , o)
        slack = λ (w : Lower.O.ob × Category.ob M) → M [ Lower.O.abstractState (w .fst) , w .snd ]
    in keep _ (λ (w : Σ _ slack) → up (w .snd)) (keep _ slack (pair .snd))

  -- If we also want to lift transitions within each kind of witness,
  -- require full faithfulness of each upper concrete leg as well.
  strongWithSlack : BothLegsFullEmbeddings U →
    Implementation.StrongInterpretability realizationWithSlack ×
    Implementation.StrongInterpretability observationWithSlack
  strongWithSlack (r , o) .fst .fst = uniqueEndpointsWithSlack (r .fst , o .fst) .fst
  strongWithSlack (r , o) .snd .fst = uniqueEndpointsWithSlack (r .fst , o .fst) .snd
  strongWithSlack (r , o) .fst .snd = fullyFaithfulWithSlack (r .snd) (o .snd) .fst
  strongWithSlack (r , o) .snd .snd = fullyFaithfulWithSlack (r .snd) (o .snd) .snd
