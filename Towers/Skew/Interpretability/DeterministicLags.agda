{-
  Strong interpretability composes if each layer can recover its
  lags. From a concrete state, look forward to an observation or
  back to a realization. In either direction allow at most one
  choice of safe point witness, transition and budget evidence.
  The stack inherits the bottom layer's tests on concrete transitions.

  Suppose the machine can finish a store before we inspect it.
  Its policy determines where to stop and how to read the bytecode
  state there. The bytecode policy then determines where to stop
  to read the source state. For realization we reconstruct the same
  two choices from the bottom up, tracing each lag backwards.
  Neither search requires us to undo any computation.

  StrongComposition needs uniqueness only where the layers meet.
  Here we check each layer independently at every concrete state.
  This gives the same guarantee for the stack, ready for the next
  layer. If both searches always succeed, that too is preserved.
-}
module Towers.Skew.Interpretability.DeterministicLags where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Embedding using (EmbeddingΣProp; iso→isEmbedding; isEmbedding-∘)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Budget using (module Budgeted)
open import Towers.Skew.Totality using (DirectPrefix)
open import Towers.Skew.Trips using (TransitionCorrespondence; compositeCorrespondence)
open import Towers.Skew.Interpretability.Strong
open import Towers.Skew.Interpretability.StrongComposition

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open DirectionalSkewView I

  -- From c, which observation can we reach?
  NextObservation : Test C → Category.ob C → Type ℓ
  NextObservation = DirectPrefix (observe I)

  -- Which realization could have led to c? The transition still
  -- runs forward. We fix its destination instead of its source.
  PreviousRealization : Test C → Category.ob C → Type ℓ
  PreviousRealization down c =
    Σ[ r ∈ R.ob ] Σ[ f ∈ C [ R.concreteState r , c ] ] down f

  DeterministicLags : Test C → Test C → Type ℓ
  DeterministicLags up down =
    (∀ c → isProp (NextObservation up c)) ×
    (∀ c → isProp (PreviousRealization down c))

  -- If a return must always be possible, require exactly one choice.
  UniqueLags : Test C → Test C → Type ℓ
  UniqueLags up down =
    (∀ c → isContr (NextObservation up c)) ×
    (∀ c → isContr (PreviousRealization down c))

  -- Strong interpretability covers the safe points themselves.
  -- The two tests govern how we get to and from them.
  StrongWithDeterministicLags : TransitionCorrespondence I → Test C → Test C → Type ℓ
  StrongWithDeterministicLags rel up down =
    StrongInterpretability I rel × DeterministicLags up down

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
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

  deterministicExtensions : DeterministicLags U up down → UniqueExtensions U L up down
  deterministicExtensions (next , prev) =
    isEmbedding-∘ (EmbeddingΣProp (λ r → prev (Lower.R.abstractState r)) .snd)
      (iso→isEmbedding realizations) ,
    isEmbedding-∘ (EmbeddingΣProp (λ o → next (Lower.O.abstractState o)) .snd)
      (iso→isEmbedding observations)

  module _ (outerUp outerDown : Test C) where
    private
      -- Keep the machine lag outside. The middle lag becomes part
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

      -- Both searches have the same proof. A choice in the stack
      -- is a lower choice followed by an upper choice. Use level 1
      -- for at most one choice, level 0 for exactly one.
      inStages : {X Y : Type ℓ} {Z : Y → Type ℓ} (n : HLevel) →
        Iso X (Σ Y Z) → isOfHLevel n Y → (∀ y → isOfHLevel n (Z y)) →
        isOfHLevel n X
      inStages n split lower upper =
        isOfHLevelRetractFromIso n split (isOfHLevelΣ n lower upper)

    deterministicLagsCompose : DeterministicLags U up down →
      DeterministicLags L outerUp outerDown →
      DeterministicLags B.composite outerUp outerDown
    deterministicLagsCompose (nu , pu) (nl , pl) =
      (λ c → inStages 1 (nextInStages c) (nl c) λ x → nu (Lower.O.abstractState (x .fst))) ,
      (λ c → inStages 1 (prevInStages c) (pl c) λ x → pu (Lower.R.abstractState (x .fst)))

    uniqueLagsCompose : UniqueLags U up down →
      UniqueLags L outerUp outerDown →
      UniqueLags B.composite outerUp outerDown
    uniqueLagsCompose (nu , pu) (nl , pl) =
      (λ c → inStages 0 (nextInStages c) (nl c) λ x → nu (Lower.O.abstractState (x .fst))) ,
      (λ c → inStages 0 (prevInStages c) (pl c) λ x → pu (Lower.R.abstractState (x .fst)))

    strongWithDeterministicLagsCompose :
      (hi : TransitionCorrespondence U) (lo : TransitionCorrespondence L) →
      StrongWithDeterministicLags U hi up down →
      StrongWithDeterministicLags L lo outerUp outerDown →
      StrongWithDeterministicLags B.composite
        (compositeCorrespondence U L up down hi lo) outerUp outerDown
    strongWithDeterministicLagsCompose hi lo (upper , middle) (lower , outer) =
      strongInterpretabilityCompose U L up down hi lo (upper .snd) lower
        (deterministicExtensions middle) ,
      deterministicLagsCompose middle outer

    -- The same closure result if every state must admit both searches.
    strongWithUniqueLagsCompose :
      (hi : TransitionCorrespondence U) (lo : TransitionCorrespondence L) →
      StrongInterpretability U hi × UniqueLags U up down →
      StrongInterpretability L lo × UniqueLags L outerUp outerDown →
      StrongInterpretability B.composite (compositeCorrespondence U L up down hi lo) ×
      UniqueLags B.composite outerUp outerDown
    strongWithUniqueLagsCompose hi lo (upper , middle) (lower , outer) =
      strongInterpretabilityCompose U L up down hi lo (upper .snd) lower
        (deterministicExtensions
          ((λ m → isContr→isProp (middle .fst m)) , (λ m → isContr→isProp (middle .snd m)))) ,
      uniqueLagsCompose middle outer
