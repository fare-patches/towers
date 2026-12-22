{-
  From a concrete state, look forward to an observation or back
  to a realization. Can we always do this? Is the choice unique?
  We prove that both guarantees compose independently. The stack
  keeps the bottom layer's tests on concrete transitions.

  Suppose the machine can finish a store before we inspect it.
  Its policy determines where to stop and how to read the bytecode
  state there. The bytecode policy then determines where to stop
  to read the source state. For realization we reconstruct the same
  two choices from the bottom up, tracing each slack transition backwards.
  Neither search requires us to undo any computation.

  “I'm slacking because I *have* to, exactly this way.”
  UniqueSlack means at most one admissible choice. TotalSlack
  supplies a choice. Together they say exactly one, possibly
  the identity.

  To recover a composite witness, uniqueness at the interface suffices.
  Here we check each layer independently at every concrete state.
  This gives the same guarantee for the stack, ready for the next
  layer. If both searches always succeed, that too is preserved.
-}
module Towers.Skew.Interpretability.UniqueSlack where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Embedding using (isEmbedding; EmbeddingΣProp; iso→isEmbedding; isEmbedding-∘)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Pair
open import Towers.Skew.Composition using (module Budgeted)

module _ {ℓ} {A C : Computation {ℓ}} (I : JourneyPair A C) where
  open DirectionalSkewView I

  -- We interrupt the concrete computation at state c.
  -- Read each answer as a triple (witness, slack, budget evidence).
  -- isShort tests whether the slack fits the supplied budget.
  -- “Next” and “previous” need not mean nearest. The test decides
  -- whether even the identity is allowed.

  -- Where can we observe? Start at c and advance to the safe
  -- point where o tells us how to read the abstract state.
  -- This spells out DirectPrefix (observe I) from Skew.Totality.
  NextObservation : Test C → Category.ob C → Type ℓ
  NextObservation isShort c =
    Σ[ o ∈ O.ob ]
    Σ[ slack ∈ C [ c , O.concreteState o ] ]
    isShort slack

  -- How could we have reached c? The realization r tells us
  -- where the abstract computation resumed in the concrete one.
  -- The slack takes us from that safe point forward to c.
  PreviousRealization : Test C → Category.ob C → Type ℓ
  PreviousRealization isShort c =
    Σ[ r ∈ R.ob ]
    Σ[ slack ∈ C [ R.concreteState r , c ] ]
    isShort slack

  -- isProp says that any two answers agree on the whole triple.
  -- There might be none. Given mere existence, uniqueness lets
  -- us recover the answer by eliminating propositional truncation.
  -- up and down may use different tests for shortness.
  -- This matters when reconstructing a crossing. The first three
  -- interpretability grades already take the chosen crossings, slack
  -- included, as inputs to the interpretation of a stacked run.
  UniqueSlack : Test C → Test C → Type ℓ
  UniqueSlack up down =
    (∀ c → isProp (NextObservation up c)) ×
    (∀ c → isProp (PreviousRealization down c))

  -- Give the observer an actual choice in each direction at every
  -- state. Other choices may still give different histories.
  TotalSlack : Test C → Test C → Type ℓ
  TotalSlack up down =
    (∀ c → NextObservation up c) × (∀ c → PreviousRealization down c)

  -- Now both choices are available and can be reconstructed uniquely.
  TotalUniqueSlack : Test C → Test C → Type ℓ
  TotalUniqueSlack up down = TotalSlack up down × UniqueSlack up down

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : JourneyPair A M) (L : JourneyPair M C)
         (up down : Test M) where
  private
    module B = Budgeted U L up down
    module Both = DirectionalSkewView B.composite
    module Lower = DirectionalSkewView L

    -- Expose the lower witness first, just as we recover it.
    observations : Iso Both.O.ob
      (Σ[ o ∈ Lower.O.ob ] NextObservation U up (Lower.O.abstractState o))
    observations .Iso.fun (((o , u) , f) , p) = o , u , f , p
    observations .Iso.inv (o , u , f , p) = (((o , u) , f) , p)
    observations .Iso.sec _ = refl
    observations .Iso.ret _ = refl

    realizations : Iso Both.R.ob
      (Σ[ r ∈ Lower.R.ob ] PreviousRealization U down (Lower.R.abstractState r))
    realizations .Iso.fun (((u , r) , f) , p) = r , u , f , p
    realizations .Iso.inv (r , u , f , p) = (((u , r) , f) , p)
    realizations .Iso.sec _ = refl
    realizations .Iso.ret _ = refl

  -- Dropping the upper witness and the middle slack loses no
  -- information when that choice is unique at the upper layer.
  uniqueSlack→extensions : UniqueSlack U up down →
    isEmbedding (λ (w : Both.R.ob) → w .fst .fst .snd) ×
    isEmbedding (λ (w : Both.O.ob) → w .fst .fst .fst)
  uniqueSlack→extensions (next , prev) =
    isEmbedding-∘ (EmbeddingΣProp (λ r → prev (Lower.R.abstractState r)) .snd)
      (iso→isEmbedding realizations) ,
    isEmbedding-∘ (EmbeddingΣProp (λ o → next (Lower.O.abstractState o)) .snd)
      (iso→isEmbedding observations)

  module _ (outerUp outerDown : Test C) where
    private
      -- Keep the machine slack outside. The middle slack becomes part
      -- of the composite safe point witness. Nothing is discarded.
      nextInStages : ∀ c → Iso (NextObservation B.composite outerUp c)
        (Σ[ x ∈ NextObservation L outerUp c ]
          NextObservation U up (Lower.O.abstractState (x .fst)))
      nextInStages c .Iso.fun (w , d) = (Iso.fun observations w .fst , d) , Iso.fun observations w .snd
      nextInStages c .Iso.inv ((o , d) , u) = Iso.inv observations (o , u) , d
      nextInStages c .Iso.sec _ = refl
      nextInStages c .Iso.ret _ = refl

      prevInStages : ∀ c → Iso (PreviousRealization B.composite outerDown c)
        (Σ[ x ∈ PreviousRealization L outerDown c ]
          PreviousRealization U down (Lower.R.abstractState (x .fst)))
      prevInStages c .Iso.fun (w , d) = (Iso.fun realizations w .fst , d) , Iso.fun realizations w .snd
      prevInStages c .Iso.inv ((r , d) , u) = Iso.inv realizations (r , u) , d
      prevInStages c .Iso.sec _ = refl
      prevInStages c .Iso.ret _ = refl

    uniqueSlackCompose : UniqueSlack U up down →
      UniqueSlack L outerUp outerDown →
      UniqueSlack B.composite outerUp outerDown
    uniqueSlackCompose (nu , pu) (nl , pl) =
      (λ c → isOfHLevelRetractFromIso 1 (nextInStages c)
        (isPropΣ (nl c) λ x → nu (Lower.O.abstractState (x .fst)))) ,
      (λ c → isOfHLevelRetractFromIso 1 (prevInStages c)
        (isPropΣ (pl c) λ x → pu (Lower.R.abstractState (x .fst))))

    -- Existence composes independently. Supply the lower choice
    -- first, then use its abstract state to obtain the upper one.
    totalSlackCompose : TotalSlack U up down →
      TotalSlack L outerUp outerDown →
      TotalSlack B.composite outerUp outerDown
    totalSlackCompose (nu , pu) (nl , pl) =
      (λ c → Iso.inv (nextInStages c) (nl c , nu (Lower.O.abstractState (nl c .fst)))) ,
      (λ c → Iso.inv (prevInStages c) (pl c , pu (Lower.R.abstractState (pl c .fst))))

    totalUniqueSlackCompose : TotalUniqueSlack U up down →
      TotalUniqueSlack L outerUp outerDown →
      TotalUniqueSlack B.composite outerUp outerDown
    totalUniqueSlackCompose (tu , uu) (tl , ul) =
      totalSlackCompose tu tl , uniqueSlackCompose uu ul
