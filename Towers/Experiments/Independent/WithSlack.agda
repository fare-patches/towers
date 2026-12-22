{-
  When a machine state leaves several ways to switch layers,
  what must we save to recover the choice we made? We keep the
  lower witness, the slack transition and its budget evidence.
  If the upper layer has unique endpoints, this suffices to
  reconstruct the whole crossing, even when slack is ambiguous.

  Suppose a source debugger can read a variable before or after
  a bytecode store. Keep the machine debugger's report and record
  whether we stopped there or finished the store. The end of
  that transition tells us where we read the source variable.
  For realization we use the start of the transition instead.

  We use the same identity layer as the unitors in Slack.Properties.
  Those maps insert zero slack or forget the slack we had. Here we
  keep it. Slack.Span.withSlack puts the identity before the lower
  realization and withOutputSlack puts it after the lower observation.
  In each case the identity names the bytecode state used by the
  upper layer, so we can forget the upper witness instead.

  uniqueEndpointsWithSlack proves this for states. To recover
  changes between two observations or between two realizations,
  fullyFaithfulWithSlack keeps the lower change and the commuting
  square and requires full faithfulness above.

  strongWithSlack combines these results for two separate aligned
  implementations. It says nothing about a transition from a
  realization to an observation. The two records we keep can
  even belong to different computations.
-}
module Towers.Experiments.Independent.WithSlack where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding using (isEmbedding; ×Monotone↪)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span.Base as S
open import Towers.Implementation
import Towers.Interpretability as Ordinary
open import Towers.Test
open import Towers.Experiments.Independent.Pair
open import Towers.Skew.Slack.Span using (withSlack; withOutputSlack)

open Functor
open JourneyPair

-- For independent journeys these two hypotheses concern the
-- concrete leg of each journey separately.
module _ {ℓ} {A C : Computation {ℓ}} (I : JourneyPair A C) where
  open DirectionalSkewView I
  UniqueEndpoints = isEmbedding R.concreteState × isEmbedding O.concreteState
  BothLegsFullEmbeddings = Ordinary.StrongInterpretability (realize I) ×
    Ordinary.StrongInterpretability (S.converseSpan (observe I))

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
module _ {ℓ} {M C : Computation {ℓ}} (L : JourneyPair M C) where
  RealizationContext : Test M → Computation {ℓ}
  RealizationContext down = Implementation.B (withSlack (realize L) down)

  ObservationContext : Test M → Computation {ℓ}
  ObservationContext up = Implementation.B (withOutputSlack (observe L) up)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : JourneyPair A M) (L : JourneyPair M C)
         (up down : Test M) where
  private
    module B = BudgetedPair U L up down
    module Both = DirectionalSkewView B.composite
    module Upper = DirectionalSkewView U
    module Lower = DirectionalSkewView L
    -- Keep the lower realization s. Replace the upper realization r
    -- by the middle state where slack d begins. sd justifies d.
    retainDown : Functor Both.R (RealizationContext L down)
    retainDown .F-ob (((r , s) , d) , sd) = (((Upper.R.concreteState r , s) , d) , sd)
    retainDown .F-hom ((f , g) , sq) = ((Upper.R.concreteTransition f , g) , sq)
    retainDown .F-id = ΣPathP (ΣPathP (Upper.R.concreteLeg .F-id , refl) ,
      isProp→PathP (λ _ → Category.isSetHom M _ _) _ _)
    retainDown .F-seq ((f , _) , _) ((g , _) , _) =
      ΣPathP (ΣPathP (Upper.R.concreteLeg .F-seq f g , refl) ,
        isProp→PathP (λ _ → Category.isSetHom M _ _) _ _)

    -- Keep the lower observation v. Replace the upper observation o
    -- by the middle state where slack d ends. sd justifies d.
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
  fullyFaithfulWithSlack : isFullyFaithful Upper.R.concreteLeg →
    isFullyFaithful Upper.O.concreteLeg →
    isFullyFaithful retainDown × isFullyFaithful retainUp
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
    Ordinary.StrongInterpretability realizationWithSlack ×
    Ordinary.StrongInterpretability observationWithSlack
  strongWithSlack (r , o) .fst .fst = uniqueEndpointsWithSlack (r .fst , o .fst) .fst
  strongWithSlack (r , o) .snd .fst = uniqueEndpointsWithSlack (r .fst , o .fst) .snd
  strongWithSlack (r , o) .fst .snd = fullyFaithfulWithSlack (r .snd) (o .snd) .fst
  strongWithSlack (r , o) .snd .snd = fullyFaithfulWithSlack (r .snd) (o .snd) .snd
