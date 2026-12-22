{-
  When studying two independent spans we have to say which transition
  at home accounts for a transition away. An excursion, for example,
  prescribes the answer. A budget may further restrict it.

  For a marked bridge, Skew.Base uses Towers.Return directly.
-}
module Towers.Skew.Trips where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding→hasPropFibers)
import Cubical.HITs.PropositionalTruncation as PT
open import Towers.Implementation
open import Towers.Test
import Towers.Return as Simple
open import Towers.Skew.Pair
open Towers.Skew.Pair public using (TransitionCorrespondence; Answer; alignedCorrespondence)
open import Towers.Skew.Excursion
open import Towers.Skew.Budget using (module Budgeted)

open CrossingPair
open Excursion using (takeHome)

module _ {ℓ} {Home Away : Computation {ℓ}} (I : CrossingPair Home Away) where
  open SkewView I

  -- The caller supplies the departure x and the transition f to z.
  -- A Trip chooses the return y and the extra work k to get there.
  -- Only k must pass S. The answer accounts for f followed by k.
  Trip : TransitionCorrespondence I → Test Away →
    (x : Going.ob) {z : Category.ob Away} → Away [ Going.awayState x , z ] → Type ℓ
  Trip rel S x {z} f =
    Σ[ y ∈ Coming.ob ] Σ[ k ∈ Away [ z , Coming.awayState y ] ] S k ×
    Answer I rel x y (f ⋆⟨ Away ⟩ k)

  -- We must be able to complete every request. We need an answer
  -- only for the return we choose, even if several are possible.
  Returnability : TransitionCorrespondence I → Test Away → Type ℓ
  Returnability rel S =
    (x : Going.ob) {z : Category.ob Away} (f : Away [ Going.awayState x , z ]) →
    Trip rel S x f

  -- If each safe state identifies its return point, mere knowledge
  -- that we reached one suffices. Translate the whole trip to that point.
  returnAtSafePoint : {rel : TransitionCorrespondence I} {S : Test Away} →
    isEmbedding Coming.awayState →
    (∀ x y f → Answer I rel x y f) →
    ((x : Going.ob) {z : Category.ob Away} → Away [ Going.awayState x , z ] →
      Σ[ c ∈ Category.ob Away ] Σ[ k ∈ Away [ z , c ] ] S k ×
        PT.∥ Coming.Origins c ∥₁) →
    Returnability rel S
  returnAtSafePoint {S = S} emb translate stop x {z} f with stop x f
  ... | c , k , sk , exists with PT.rec (isEmbedding→hasPropFibers emb c) (λ w → w) exists
  ... | y , p with subst (λ b → Σ[ d ∈ Away [ z , b ] ] S d) (sym p) (k , sk)
  ... | d , sd = y , d , sd , translate x y (f ⋆⟨ Away ⟩ d)

  -- An excursion supplies its own test for a correct answer.
  excursionCorrespondence : Excursion I → TransitionCorrespondence I
  excursionCorrespondence E x y h f = E .takeHome x y f ≡ h

  -- Q says how short the chosen transition h at home must be.
  -- It applies to the translation of the entire transition d away,
  -- including recovery. Other translations of d may exceed the budget.
  withShortTranslation : TransitionCorrespondence I → Test Home → TransitionCorrespondence I
  withShortTranslation rel Q x y h d = Q h × rel x y h d

-- After a realization, observation brings us home to the abstract
-- computation. After an observation, realization brings us home
-- to the concrete computation. Only the choice of Home changes.
module _ {ℓ} {A C : Computation {ℓ}} (I : CrossingPair A C) where
  observedCorrespondence : ExcursionThroughConcrete I → TransitionCorrespondence I
  observedCorrespondence = excursionCorrespondence I

  realizedCorrespondence : ExcursionThroughAbstract I → TransitionCorrespondence (reverseSkew I)
  realizedCorrespondence = excursionCorrespondence (reverseSkew I)

  Observability : TransitionCorrespondence I → Test C → Type ℓ
  Observability = Returnability I

  Realizability : TransitionCorrespondence (reverseSkew I) → Test A → Type ℓ
  Realizability = Returnability (reverseSkew I)

-- Supply the bridge's own projections to a construction that expects
-- an independent pair and an explicit answer.
module _ {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away) where
  open Journey I
  alignedReturnability : {S : Test Away} → Simple.Returnability I S →
    Returnability (aligned I) (alignedCorrespondence I) S
  alignedReturnability travel x f with travel x f
  ... | y , g , k , sk , p = y , k , sk , homeTransition g , g , p , refl

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : CrossingPair A M) (L : CrossingPair M C)
         (up down : Test M)
         (hi : TransitionCorrespondence U)
         (lo : TransitionCorrespondence L)
         where
  private
    module B = Budgeted U L up down
    open SkewView L

  -- At realization the upper layer leaves us at r. The slack d
  -- advances the middle computation to the state realized by s.
  -- Below, lo accounts for f by a middle transition m from s to v.
  -- The slack u takes us from what v reports to what o can observe.
  -- Above, hi must account for all three parts together by h.
  compositeCorrespondence : TransitionCorrespondence B.composite
  compositeCorrespondence (((r , s) , d) , _) (((v , o) , u) , _) h f =
    Σ[ m ∈ M [ Going.homeState s , Coming.homeState v ] ]
      lo s v m f × hi r o h ((d ⋆⟨ M ⟩ m) ⋆⟨ M ⟩ u)
