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
  transition. StrongInterpretability also determines the evidence.
  These questions concern fixed witnesses. Finding an observation
  and comparing successive observations are separate questions.
-}
module Towers.Skew.Interpretability where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.HLevels using (isContrΣ; isContrRetract)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.Trips

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C)
         (rel : TransitionCorrespondence I) where
  open DirectionalSkewView I

  WeakInterpretability : Type ℓ
  WeakInterpretability = ∀ r o f → PT.∥ Answer I rel r o f ∥₁

  Agreement : Type ℓ
  Agreement = ∀ r o f (p q : Answer I rel r o f) → p .fst ≡ q .fst

  Interpretability : Type ℓ
  Interpretability = WeakInterpretability × Agreement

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
  StrongInterpretability : Type ℓ
  StrongInterpretability = ∀ r o f → isContr (Answer I rel r o f)

  strong→ordinary : StrongInterpretability → Interpretability
  strong→ordinary unique =
    (λ r o f → PT.∣ unique r o f .fst ∣₁) ,
    (λ r o f p q → cong fst (isContr→isProp (unique r o f) p q))

-- If the intermediate answer m with evidence p is unique, and
-- given that pair the final answer h with evidence q is unique,
-- then the final answer together with all its evidence is unique.
--
-- For example, we interpret machine work as bytecode m, then as
-- source h. Cubical's isContrΣ gives ((m , p) , h , q) in that
-- order. Answer puts h first so callers can read it without knowing
-- how many layers produced it. The intermediate transition belongs
-- to the evidence. We use isContrRetract to reorder the same data
-- as (h , m , p , q), without losing uniqueness.
--
-- This rearrangement of dependent pairs is independent of
-- implementations and is a candidate for upstreaming to Cubical.
uniqueInStages : ∀ {ℓ} {M H : Type ℓ} {P : M → Type ℓ}
  {Q : M → H → Type ℓ} →
  isContr (Σ[ m ∈ M ] P m) →
  ((w : Σ[ m ∈ M ] P m) → isContr (Σ[ h ∈ H ] Q (w .fst) h)) →
  isContr (Σ[ h ∈ H ] Σ[ m ∈ M ] P m × Q m h)
uniqueInStages first second =
  isContrRetract (λ { (h , m , p , q) → (m , p) , h , q })
    (λ { ((m , p) , h , q) → h , m , p , q }) (λ _ → refl)
    (isContrΣ first second)
