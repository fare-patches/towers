{-
  Skew interpretability generalizes straight interpretability
  by requiring us to account only for roundtrips from a realization
  point to an observation point.

  We needn't interpret arbitrary concrete transitions between
  bridge states, nor even between two observation points or
  two realization points.

  Nevertheless, all six variants of interpretability compose.
  The key is that the abstract transition accounting for a concrete
  run in the lower layer, preceded by the slack at realization and
  followed by the slack at observation, constitutes precisely
  the roundtrip we need to interpret in the upper layer.
-}
module Towers.Skew.Interpretability where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; fiber)
open import Cubical.Foundations.HLevels using (isContrΣ; isContrRetract; isPropRetract; isPropΣ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
import Cubical.HITs.PropositionalTruncation as PT
open import Towers.Bridge
open import Towers.Test using (Test)
open import Towers.Test public using (noSlack)
open import Towers.Skew.Base using (SkewImplementation)
open import Towers.Skew.Composition using (module Stack)
open import Towers.Crossability using (Departures)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I

  -- For fixed r and o we know a lift exists. Truncation hides the
  -- bridge transition and therefore its abstract projection.
  WeakInterpretability : Type ℓ
  WeakInterpretability = (r : R.ob) (o : O.ob) (f : C [ R.concreteState r , O.concreteState o ]) →
    PT.∥ fiber (concreteTransition {realizeAt r} {observeAt o}) f ∥₁

  -- Choose a lift for the supplied endpoints. Different choices
  -- may still report different abstract effects.
  SplitWeakInterpretability : Type ℓ
  SplitWeakInterpretability = (r : R.ob) (o : O.ob) (f : C [ R.concreteState r , O.concreteState o ]) →
    fiber (concreteTransition {realizeAt r} {observeAt o}) f

  -- For fixed endpoints, lifts of the same concrete transition
  -- must project to the same abstract transition.
  Agreement : Type ℓ
  Agreement = ∀ {r o} (g k : B [ realizeAt r , observeAt o ]) →
    concreteTransition g ≡ concreteTransition k → abstractTransition g ≡ abstractTransition k

  -- Every roundtrip has a lift and all its lifts agree on the abstract run.
  Interpretability : Type ℓ
  Interpretability = WeakInterpretability × Agreement

  -- The lift is available for inspection and its abstract effect
  -- agrees with that of every other lift.
  SplitInterpretability : Type ℓ
  SplitInterpretability = SplitWeakInterpretability × Agreement

  -- A machine run between these two points determines exactly one
  -- bridge transition. We only ask this of runs from R to O.
  FaithfulInterpretability : Type ℓ
  FaithfulInterpretability = (r : R.ob) (o : O.ob) →
    isEquiv (concreteTransition {realizeAt r} {observeAt o})

  -- From c, choose an observation point, the machine transition
  -- reaching it and evidence that this transition passes the test.
  NextObservation : Test C → Category.ob C → Type ℓ
  NextObservation = Departures observe

  -- All three must be unique together, including the evidence.
  -- A state with no admissible observation satisfies this condition.
  UniqueNextObservation : Test C → Type ℓ
  UniqueNextObservation up = ∀ c → isProp (NextObservation up c)

  -- When observation is possible, the machine state determines how
  -- to advance and what to report at each level of the tower.
  -- ObservationReachability supplies existence after a machine run
  -- from a realization point. The caller already knows that point.
  StrongInterpretability : Test C → Type ℓ
  StrongInterpretability up =
    UniqueNextObservation up × FaithfulInterpretability

  -- A chosen explanation remains usable without agreement.
  split→splitWeak : SplitInterpretability → SplitWeakInterpretability
  -- Keep the function that selects the lift.
  split→splitWeak = fst

  -- A choice of lift establishes existence for every request.
  splitWeak→weak : SplitWeakInterpretability → WeakInterpretability
  -- Truncate each answer separately.
  splitWeak→weak choose r o f = PT.∣ choose r o f ∣₁

  -- The abstract answer survives even if we discard the transcript.
  split→ordinary : SplitInterpretability → Interpretability
  -- Forget the choice of lift and retain agreement.
  split→ordinary (choose , agree) = splitWeak→weak choose , agree

  -- Agreement lets us report the abstract effect without choosing a lift.
  interpret : Interpretability → ∀ r o →
    C [ R.concreteState r , O.concreteState o ] → A [ R.abstractState r , O.abstractState o ]
  -- Eliminate mere existence into the set of abstract transitions.
  -- Agreement makes the projection independent of the lift.
  interpret (exists , agree) r o f =
    PT.rec→Set (Category.isSetHom A) (λ w → abstractTransition (w .fst))
      (λ p q → agree {r} {o} (p .fst) (q .fst) (p .snd ∙ sym (q .snd))) (exists r o f)

  -- A unique lift supplies both a transcript and agreement.
  faithful→split : FaithfulInterpretability → SplitInterpretability
  -- Choose the center of the fiber. All lifts equal that choice,
  -- so their abstract projections agree.
  faithful→split ff .fst r o f = ff r o .isEquiv.equiv-proof f .fst
  faithful→split ff .snd {r} {o} g k p =
    cong (λ w → abstractTransition (w .fst))
      (isContr→isProp (ff r o .isEquiv.equiv-proof _) (g , p) (k , refl))

  -- A unique transcript determines the abstract transition.
  faithful→ordinary : FaithfulInterpretability → Interpretability
  -- Recover the transcript, then forget it.
  faithful→ordinary ff = split→ordinary (faithful→split ff)

module _ {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M)
         (L : SkewImplementation M C) (up down : Test M) where
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    open Stack U L up down
    open Category M using (_⋆_)

  -- Every concrete roundtrip has an explanation through both layers.
  stackWeakInterpretability : WeakInterpretability U → WeakInterpretability L →
    WeakInterpretability stack
  -- Work under truncation. Prepend realization slack d to the lower
  -- answer and append observation slack u before asking the upper layer.
  stackWeakInterpretability hi lo (s , r , d , _) (v , o , u , _) f =
    PT.rec PT.squash₁ (λ { (l , pf) →
      PT.map (λ { (w , eq) → buildAbstractRoundtripViaConcrete d u w l eq , pf })
        (hi r o ((d ⋆ L.abstractTransition l) ⋆ u)) }) (lo s v f)

  -- The stack returns a chosen bridge run for each concrete roundtrip.
  stackSplitWeakInterpretability : SplitWeakInterpretability U → SplitWeakInterpretability L →
    SplitWeakInterpretability stack
  -- Combine the lower lift l and the upper lift w of the extended run.
  stackSplitWeakInterpretability hi lo (s , r , d , _) (v , o , u , _) f with lo s v f
  ... | l , pf with hi r o ((d ⋆ L.abstractTransition l) ⋆ u)
  ... | w , eq = buildAbstractRoundtripViaConcrete d u w l eq , pf

  -- Two explanations of a composite roundtrip agree on the abstract run.
  stackAgreement : Agreement U → Agreement L → Agreement stack
  -- Lower agreement fixes the intermediate run between d and u.
  -- The roundtrip equalities then let us apply upper agreement.
  stackAgreement a b {s , r , d , _} {v , o , u , _}
      (((w , l) , z) , h) (((t , m) , z′) , h′) p =
    a {r} {o} w t
      (sym (Iso.fun (abstractRoundtripViaConcrete d u w l) (z , h))
       ∙ cong (λ n → (d ⋆ n) ⋆ u) (b {s} {v} l m p)
       ∙ Iso.fun (abstractRoundtripViaConcrete d u t m) (z′ , h′))

  -- A concrete roundtrip has one abstract meaning across both layers.
  stackInterpretability : Interpretability U → Interpretability L → Interpretability stack
  -- Prove existence and agreement independently.
  stackInterpretability (hi , a) (lo , b) =
    stackWeakInterpretability hi lo , λ {r} {o} → stackAgreement a b {r} {o}

  -- We can retain both lifts without losing agreement on their meaning.
  stackSplitInterpretability : SplitInterpretability U → SplitInterpretability L → SplitInterpretability stack
  -- Pair the composed choices with the same agreement proof.
  stackSplitInterpretability (hi , a) (lo , b) =
    stackSplitWeakInterpretability hi lo , λ {r} {o} → stackAgreement a b {r} {o}

  -- The entire composite lift is unique for fixed crossing points.
  stackFaithfulInterpretability : FaithfulInterpretability U → FaithfulInterpretability L →
    FaithfulInterpretability stack
  -- The lower lift fixes the upper request. Both lifts are unique,
  -- and their roundtrip equality determines the common future's advance.
  stackFaithfulInterpretability hi lo (s , r , d , _) (v , o , u , _) .isEquiv.equiv-proof f =
    isContrRetract
      (λ { ((((w , l) , z) , h) , pf) → (l , pf) , w ,
        sym (Iso.fun (abstractRoundtripViaConcrete d u w l) (z , h)) })
      (λ { ((l , pf) , w , eq) → buildAbstractRoundtripViaConcrete d u w l eq , pf })
      (λ { ((((w , l) , z) , h) , pf) i →
        let c = Iso.ret (abstractRoundtripViaConcrete d u w l) (z , h) i
        in (((w , l) , c .fst) , c .snd) , pf })
      (isContrΣ (lo s v .isEquiv.equiv-proof f) λ { (l , _) →
        hi r o .isEquiv.equiv-proof ((d ⋆ L.abstractTransition l) ⋆ u) })

  -- At most one composite observation is admissible from a given
  -- concrete state, including both advances and their evidence.
  uniqueNextObservationCompose : (outerUp : Test C) →
    UniqueNextObservation U up → UniqueNextObservation L outerUp → UniqueNextObservation stack outerUp
  -- Group the lower observation with its advance first. Its endpoint
  -- fixes the intermediate state where upper uniqueness applies.
  uniqueNextObservationCompose _ hi lo c =
    isPropRetract (λ { ((v , w) , t) → (v , t) , w })
      (λ { ((v , t) , w) → (v , w) , t }) (λ _ → refl)
      (isPropΣ (lo c) λ x → hi (L.O.abstractState (x .fst)))

  -- Given the departure, the stack determines the next observation
  -- whenever one exists, and uniquely interprets the run to it.
  stackStrongInterpretability : (outerUp : Test C) →
    StrongInterpretability U up → StrongInterpretability L outerUp →
    StrongInterpretability stack outerUp
  -- Combine uniqueness of observation with uniqueness of the lift.
  stackStrongInterpretability outerUp (middle , hi) (outer , lo) =
    uniqueNextObservationCompose outerUp middle outer ,
    stackFaithfulInterpretability hi lo
