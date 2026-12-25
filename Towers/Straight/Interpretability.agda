{-
  Interpretability and its variants ensure a concrete transition between two safe points
  can be interpreted as an abstract transition that the concrete transition "implements".

  The main soundness property of an implementation is some variant of Interpretability:
  Every sequence of observable effects from executing the concrete computation
  (inputs, outputs, printouts, packets emitted or received, missiles launched, etc.)
  must be interpretable as a valid effect that could have been observed
  had the abstract computation been running "directly".

  There are many different variants of Interpretability that different users
  may be interested in depending on their application, with no one-size-fits-all.
  These variants come in different strengths, sometimes incomparable,
  with the usual tradeoff that stronger guarantees tend to cost more.

  WeakInterpretability means that given initial and final bridge states,
  there always exists some explanation of how a concrete transition
  between their concrete states implements an abstract transition
  between their abstract states. But you aren't given a corresponding bridge transition.
  If you need to recover the abstract transition itself, this guarantee alone won't suffice.

  With SplitWeakInterpretability, given the two bridge states and the concrete transition,
  you get a bridge transition explaining what you saw,
  from which you can extract the abstract transition.
  But it may be any of many that are possible.
  It might not vary consistently across many calls across the execution of a computation.
  Agda guarantees that the same function applied to the same arguments will give the same answer.
  But different proofs may give different answers. And even with the same proof,
  interpreting two successive transitions separately may give a different answer
  from interpreting their composite. See Towers.Examples.Interpretability.TurnCount.

  With vanilla Interpretability, everyone who agrees on the initial and final bridge states
  agrees on what the concrete transition means.
  It's the variant of Interpretability that most people will want by default.

  With SplitInterpretability, you additionally get a transcript of the bridge transition;
  that transcript may not be canonical, but from it you can extract the canonical abstract
  transition, as well as details from the concrete transition.
  You can inspect that transcript or use it in other reflective computations.

  With FaithfulInterpretability, the concrete transition and the initial
  and final bridge states uniquely determine the bridge transition and
  hence the abstract transition. You can reconstruct both. In Agda,
  when a witness is unique we can recover it from the mere proof of its
  existence. Thus we need no separate SplitFaithfulInterpretability.

  With StrongInterpretability, you can reconstruct all that information
  from the concrete transition alone, provided both endpoints are safe
  points. You needn't even remember the initial and final bridge states.
  Again, we need no separate SplitStrongInterpretability.

  Except with StrongInterpretability, do not lose your bridge state.
  And whenever you have a choice of interpretations, remember which
  interpretation strategy you chose. That proof is the function you'll call.
  Merely prove that such a strategy exists, and you may be left with
  a certificate to hang on the wall.
-}
module Towers.Straight.Interpretability where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.Equiv using (idEquiv; equiv-proof)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Cubical.Functions.Embedding
  using (isEmbedding; isEmbedding→Inj; isEmbedding→hasPropFibers)
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Functor.Base using (Functor)
open import Cubical.Categories.Functor.Modal using (SplitFull)
open import Cubical.Categories.Functor.Properties using (isFullyFaithful→Faithful)
open import Cubical.Categories.Span.Relation as R using (isLocallyLeftUnique)
open import Cubical.Modalities.Family using (propTruncFamily; identityFamily)
open import Towers.Straight.Base

module _ {ℓ} where
  private variable
    A C : Computation {ℓ}

  -- A lift of a concrete transition is a bridge transition between the
  -- given bridge states that projects to it. Fullness says a lift exists.
  -- Compare Herlihy and Wing (Herlihy1990, §2.2), who require a legal
  -- sequential account that respects real-time order.
  WeakInterpretability : StraightImplementation A C → Type ℓ
  WeakInterpretability I = Functor.isFull (Bridge.concreteLeg I)

  -- Choose a lift for each input. Choosing once for a whole run can
  -- disagree with composing the choices for its parts. See Examples.Interpretability.TurnCount.
  SplitWeakInterpretability : StraightImplementation A C → Type ℓ
  SplitWeakInterpretability I = SplitFull (Bridge.concreteLeg I)

  -- All lifts agree on the abstract transition, so we can recover it
  -- without choosing a lift.
  Interpretability : StraightImplementation A C → Type ℓ
  Interpretability I = WeakInterpretability I × isLocallyLeftUnique I

  -- Choose a lift as well. Different transcripts must now describe
  -- the same abstract transition, though they can still differ in detail.
  SplitInterpretability : StraightImplementation A C → Type ℓ
  SplitInterpretability I = SplitWeakInterpretability I × isLocallyLeftUnique I

  -- The lift itself is unique. Full faithfulness gives us its inverse
  -- on transitions for each pair of bridge states.
  FaithfulInterpretability : StraightImplementation A C → Type ℓ
  FaithfulInterpretability I = Functor.isFullyFaithful (Bridge.concreteLeg I)

  -- We can recover the bridge states at both safe points. This gives
  -- a partial functor without deciding which concrete states are safe.
  -- See Straight.AsSkew.straightStrongInterpretability
  -- for the correspondence with the skew case when no slack is allowed.
  StrongInterpretability : StraightImplementation A C → Type ℓ
  StrongInterpretability I = isEmbedding (Bridge.concreteState I) × FaithfulInterpretability I

  -- Strong implies Faithful, which implies Split. Split implies both
  -- ordinary and SplitWeak, each of which implies Weak.
  module _ (I : StraightImplementation A C) where
    open Bridge I

    -- A chosen explanation remains usable without agreement.
    split→splitWeak : SplitInterpretability I → SplitWeakInterpretability I
    -- Keep the function that selects the lift.
    split→splitWeak = fst

    -- A choice of lift establishes existence for every request.
    splitWeak→weak : SplitWeakInterpretability I → WeakInterpretability I
    -- Truncate each answer separately.
    splitWeak→weak choose x y f = ∣ choose x y f ∣₁

    -- The abstract answer survives even if we discard the transcript.
    split→ordinary : SplitInterpretability I → Interpretability I
    -- Forget the choice of lift and retain agreement.
    split→ordinary (choose , agree) = splitWeak→weak choose , agree

    -- An agreed interpretation entails existence of a lift.
    ordinary→weak : Interpretability I → WeakInterpretability I
    -- Keep fullness of the concrete leg.
    ordinary→weak = fst

    -- A unique lift supplies both a transcript and agreement.
    faithful→split : FaithfulInterpretability I → SplitInterpretability I
    -- Choose the center of the fiber. All lifts equal that choice,
    -- so their abstract projections agree.
    faithful→split ff .fst x y f = ff x y .equiv-proof f .fst
    faithful→split ff .snd =
      R.faithfulRight→locallyLeftUnique I (isFullyFaithful→Faithful {F = concreteLeg} ff)

    -- A unique transcript determines the abstract transition.
    faithful→ordinary : FaithfulInterpretability I → Interpretability I
    -- Recover the transcript, then forget it.
    faithful→ordinary ff = split→ordinary (faithful→split ff)

  -- With endpoints supplied, the transition still has a unique lift.
  strong→faithful : (I : StraightImplementation A C) →
    StrongInterpretability I → FaithfulInterpretability I
  -- Discard the embedding on states.
  strong→faithful I = snd

  -- A concrete state has at most one observation, including the
  -- evidence that the bridge state represents it.
  observationUnique : (I : StraightImplementation A C) → isEmbedding (Bridge.concreteState I) →
    (c : Category.ob C) → isProp (Bridge.Observations I c)
  -- Observations are fibers of the embedding on states.
  observationUnique I h = isEmbedding→hasPropFibers h

  -- Two bridge states representing the same concrete state have
  -- the same abstract state.
  embedding→injective : (I : StraightImplementation A C) → isEmbedding (Bridge.concreteState I) → R.LeftUnique I
  -- Identify the bridge states before projecting to A.
  embedding→injective I h x y e = cong (Functor.F-ob (Bridge.abstractLeg I))
    (isEmbedding→Inj h x y e)

  -- Every transition lifts through the identity.
  weakInterpretabilityId : WeakInterpretability (idImpl A)
  -- Apply the identity law for spans with mere existence.
  weakInterpretabilityId {A = A} = R.TotalityLaws.locallyRightTotalId propTruncFamily {A = A}

  -- The identity gives every transition a unique abstract meaning.
  interpretabilityId : Interpretability (idImpl A)
  -- Combine existence with agreement of the two identity projections.
  interpretabilityId {A = A} = weakInterpretabilityId {A = A} , R.locallyLeftUniqueId {A = A}

  -- The identity also supplies the lift itself.
  splitWeakInterpretabilityId : SplitWeakInterpretability (idImpl A)
  -- Use the same identity law without truncation.
  splitWeakInterpretabilityId {A = A} = R.TotalityLaws.locallyRightTotalId identityFamily {A = A}

  -- We can keep the transcript and still guarantee agreement.
  splitInterpretabilityId : SplitInterpretability (idImpl A)
  -- Pair the chosen lift with uniqueness of the abstract image.
  splitInterpretabilityId {A = A} = splitWeakInterpretabilityId {A = A} , R.locallyLeftUniqueId {A = A}

  -- The original transition is the only possible transcript.
  faithfulInterpretabilityId : FaithfulInterpretability (idImpl A)
  -- On each hom-set the concrete projection is the identity.
  faithfulInterpretabilityId x y = idEquiv _ .snd

  -- For the identity we can also recover both endpoint states.
  strongInterpretabilityId : StrongInterpretability (idImpl A)
  -- Use the identity equivalence on state equalities and transitions.
  strongInterpretabilityId .fst x y = idEquiv _ .snd
  strongInterpretabilityId .snd x y = idEquiv _ .snd
