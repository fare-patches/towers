{-
  Fix how we realized the input and observed the result. Can we
  interpret everything the concrete computation did in between?
  The abstract transition should account for visible side effects,
  even when those effects leave no trace in the final state.

  A service returns to idle after sending a receipt. Sending it twice
  also leaves the service idle. The recipient can tell the difference.
  To express that distinction, the abstract computation must distinguish
  the two transitions and the correspondence rel must account for sends.

  WeakInterpretability requires at least one answer accepted by rel.
  Interpretability requires all answers to agree on the abstract
  transition. FaithfulInterpretability also determines the evidence.
  For reflection, that evidence can itself be useful data. Suppose
  it relates each abstract send to the concrete writes that carried
  it. A metaprogram changing the service at runtime could inspect
  that grouping. FaithfulInterpretability lets us reconstruct it from
  the concrete transition, the realization and the observation.
  We still need those inputs, including any slack they record.
-}
module Towers.Skew.Interpretability.ForPair where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Skew.Pair
open import Towers.Skew.Trips

module _ {ℓ} {A C : Computation {ℓ}} (I : CrossingPair A C)
         (rel : TransitionCorrespondence I) where
  open DirectionalSkewView I

  -- With r, o and f fixed, some answer exists. Truncation hides both
  -- the abstract answer and its evidence. Compare HerlihyWing1990 §2.2.
  -- A linearizability model must also encode legal histories, pending
  -- operations and real-time order in its notion of an answer.
  WeakInterpretability : Type ℓ
  WeakInterpretability = ∀ r o f → PT.∥ Answer I rel r o f ∥₁

  -- Any two explanations agree on what the recipient saw. They may
  -- use different writes as evidence. With no explanation at all,
  -- agreement holds vacuously.
  Agreement : Type ℓ
  Agreement = ∀ r o f (p q : Answer I rel r o f) → p .fst ≡ q .fst

  -- Existence plus agreement determines the abstract transition.
  -- An observer can reconstruct that transition from r, o and f.
  -- To replay the particular evidence used, save it or prove uniqueness.
  Interpretability : Type ℓ
  Interpretability = WeakInterpretability × Agreement

  -- Agreement makes the first projection constant across answers. That is
  -- enough to extract it from the truncation into the abstract hom-set.
  interpret : Interpretability → ∀ r o
    (f : C [ R.concreteState r , O.concreteState o ]) →
    A [ R.abstractState r , O.abstractState o ]
  interpret (exists , agree) r o f =
    PT.rec→Set (Category.isSetHom A) fst (agree r o f) (exists r o f)

  -- Every witnessed answer agrees with the transition we computed.
  interpretAgrees : (ok : Interpretability) → ∀ r o f (w : Answer I rel r o f) →
    interpret ok r o f ≡ w .fst
  interpretAgrees (exists , agree) r o f w = cong
    (PT.rec→Set (Category.isSetHom A) fst (agree r o f))
    (PT.squash₁ (exists r o f) PT.∣ w ∣₁)

  -- Now the evidence itself is determined. We still supply r and o.
  -- A concrete state alone need not tell us which witness to use.
  -- Contractibility gives a chosen answer and identifies every answer
  -- with it. A bare choice ∀ r o f → Answer I rel r o f would allow
  -- other answers. It would also need a separate law to respect earlier
  -- commitments when a run grows (compare Golab2011).
  FaithfulInterpretability : Type ℓ
  FaithfulInterpretability = ∀ r o f → isContr (Answer I rel r o f)

  -- Forget which lift we recovered and retain agreement on its effect.
  faithful→ordinary : FaithfulInterpretability → Interpretability
  faithful→ordinary unique =
    (λ r o f → PT.∣ unique r o f .fst ∣₁) ,
    (λ r o f p q → cong fst (isContr→isProp (unique r o f) p q))
