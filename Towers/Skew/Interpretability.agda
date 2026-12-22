{-
  We resume a program at r, run the machine, then observe at o.
  Given r, o and the machine run, what can we recover?

  WeakInterpretability promises that some bridge run explains it.
  Interpretability determines its abstract effect. FaithfulInterpretability
  determines the bridge run itself. StrongInterpretability also lets
  us recover r and o from the machine endpoints when such points exist.

  A split guarantee also supplies a particular bridge run. We can
  keep that run for replay even when several explanations are valid.
  All six guarantees compose. The lower layer explains the machine
  run. Before asking the upper layer to explain that answer, include
  the middle work done on resumption and on observation. Changing
  either crossing point can change the answer to the very same run
  (Examples.ObservationPolicies).
-}
module Towers.Skew.Interpretability where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; fiber; _≃_; idEquiv)
open import Cubical.Foundations.HLevels using (isContrΣ; isContrRetract)
open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding-∘; EmbeddingΣProp)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
import Cubical.HITs.PropositionalTruncation as PT
open import Towers.Implementation
open import Towers.Test using (Test)
open import Towers.Skew.Base
open import Towers.Skew.Slack public
open import Towers.Skew.Composition using (module Stack)
open import Towers.Skew.Interpretability.Strong public
import Towers.Interpretability as Ordinary

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I

  -- Only ask for lifts from a realization to an observation.
  -- The bridge transition already carries the abstract answer.
  WeakInterpretability : Type ℓ
  WeakInterpretability = (r : R.ob) (o : O.ob) (f : C [ R.concreteState r , O.concreteState o ]) →
    PT.∥ fiber (concreteTransition {realizeAt r} {observeAt o}) f ∥₁

  -- Choose a lift for the supplied endpoints. Different choices
  -- may still report different abstract effects.
  SplitWeakInterpretability : Type ℓ
  SplitWeakInterpretability = (r : R.ob) (o : O.ob) (f : C [ R.concreteState r , O.concreteState o ]) →
    fiber (concreteTransition {realizeAt r} {observeAt o}) f

  -- Two bridge runs can explain the same machine run. Do they
  -- agree on what the user saw?
  Agreement : Type ℓ
  Agreement = ∀ {r o} (g k : B [ realizeAt r , observeAt o ]) →
    concreteTransition g ≡ concreteTransition k → abstractTransition g ≡ abstractTransition k

  Interpretability : Type ℓ
  Interpretability = WeakInterpretability × Agreement

  -- The lift is available for inspection and its abstract effect
  -- agrees with that of every other lift.
  SplitInterpretability : Type ℓ
  SplitInterpretability = SplitWeakInterpretability × Agreement

  split→splitWeak : SplitInterpretability → SplitWeakInterpretability
  split→splitWeak = fst

  splitWeak→weak : SplitWeakInterpretability → WeakInterpretability
  splitWeak→weak choose r o f = PT.∣ choose r o f ∣₁

  split→ordinary : SplitInterpretability → Interpretability
  split→ordinary (choose , agree) = splitWeak→weak choose , agree

  -- Agreement lets us report the abstract effect without choosing a lift.
  interpret : Interpretability → ∀ r o →
    C [ R.concreteState r , O.concreteState o ] → A [ R.abstractState r , O.abstractState o ]
  interpret (exists , agree) r o f =
    PT.rec→Set (Category.isSetHom A) (λ w → abstractTransition (w .fst))
      (λ p q → agree {r} {o} (p .fst) (q .fst) (p .snd ∙ sym (q .snd))) (exists r o f)

  faithful→split : FaithfulInterpretability I → SplitInterpretability
  faithful→split ff .fst r o f = ff r o .isEquiv.equiv-proof f .fst
  faithful→split ff .snd {r} {o} g k p =
    cong (λ w → abstractTransition (w .fst))
      (isContr→isProp (ff r o .isEquiv.equiv-proof _) (g , p) (k , refl))

  faithful→ordinary : FaithfulInterpretability I → Interpretability
  faithful→ordinary ff = split→ordinary (faithful→split ff)

  -- A guarantee for every bridge transition applies in particular from R to O.
  bridgeWeakInterpretability : Ordinary.WeakInterpretability bridgeSpan → WeakInterpretability
  bridgeWeakInterpretability ok r o = ok (realizeAt r) (observeAt o)

  bridgeInterpretability : Ordinary.Interpretability bridgeSpan → Interpretability
  bridgeInterpretability (exists , agree) = bridgeWeakInterpretability exists ,
    λ {r} {o} → agree {realizeAt r} {observeAt o}

  bridgeSplitWeakInterpretability : Ordinary.SplitWeakInterpretability bridgeSpan → SplitWeakInterpretability
  bridgeSplitWeakInterpretability choose r o = choose (realizeAt r) (observeAt o)

  bridgeSplitInterpretability : Ordinary.SplitInterpretability bridgeSpan → SplitInterpretability
  bridgeSplitInterpretability (choose , agree) = bridgeSplitWeakInterpretability choose ,
    λ {r} {o} → agree {realizeAt r} {observeAt o}

  bridgeFaithfulInterpretability : Ordinary.FaithfulInterpretability bridgeSpan → FaithfulInterpretability I
  bridgeFaithfulInterpretability ok r o = ok (realizeAt r) (observeAt o)

  -- With identity slack, recovering the bridge state suffices if
  -- it has at most one name of each kind. A point may still serve both.
  bridgeStrongInterpretability :
    Ordinary.StrongInterpretability bridgeSpan → isEmbedding realizeAt → isEmbedding observeAt →
    StrongInterpretability I (identitySlack C) (identitySlack C)
  bridgeStrongInterpretability (emb , ff) r o =
    (ends , uniqueIdentitySlack I ends) , bridgeFaithfulInterpretability ff
    where
    ends : UniqueEndpoints I
    ends = isEmbedding-∘ {f = concreteState} {h = realizeAt} emb r ,
           isEmbedding-∘ {f = concreteState} {h = observeAt} emb o

-- When R and O both use all of B, these definitions agree directly.
module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  simpleWeakInterpretability : Ordinary.WeakInterpretability I ≃ WeakInterpretability (fromSimple I)
  simpleWeakInterpretability = idEquiv _

  simpleSplitWeakInterpretability : Ordinary.SplitWeakInterpretability I ≃ SplitWeakInterpretability (fromSimple I)
  simpleSplitWeakInterpretability = idEquiv _

  simpleSplitInterpretability : Ordinary.SplitInterpretability I ≃ SplitInterpretability (fromSimple I)
  simpleSplitInterpretability = idEquiv _

  simpleInterpretability : Ordinary.Interpretability I ≃ Interpretability (fromSimple I)
  simpleInterpretability = idEquiv _

  simpleFaithfulInterpretability : Ordinary.FaithfulInterpretability I ≃ FaithfulInterpretability (fromSimple I)
  simpleFaithfulInterpretability = idEquiv _

module _ {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M)
         (L : SkewImplementation M C) (up down : Test M) where
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    open Stack U L up down
    open Category M using (_⋆_)

  stackWeakInterpretability : WeakInterpretability U → WeakInterpretability L →
    WeakInterpretability stack
  stackWeakInterpretability hi lo (s , r , d , _) (v , o , u , _) f =
    PT.rec PT.squash₁ (λ { (l , pf) →
      PT.map (λ { (w , eq) → buildAbstractRoundtripViaConcrete d u w l eq , pf })
        (hi r o ((d ⋆ L.abstractTransition l) ⋆ u)) }) (lo s v f)

  -- Keep both chosen lifts. The middle request includes the
  -- realization slack d before the lower answer and u after it.
  stackSplitWeakInterpretability : SplitWeakInterpretability U → SplitWeakInterpretability L →
    SplitWeakInterpretability stack
  stackSplitWeakInterpretability hi lo (s , r , d , _) (v , o , u , _) f with lo s v f
  ... | l , pf with hi r o ((d ⋆ L.abstractTransition l) ⋆ u)
  ... | w , eq = buildAbstractRoundtripViaConcrete d u w l eq , pf

  -- Lower agreement fixes the middle transition, including both
  -- advances. Upper agreement then fixes the abstract effect.
  stackAgreement : Agreement U → Agreement L → Agreement stack
  stackAgreement a b {s , r , d , _} {v , o , u , _}
      (((w , l) , z) , h) (((t , m) , z′) , h′) p =
    a {r} {o} w t
      (sym (Iso.fun (abstractRoundtripViaConcrete d u w l) (z , h))
       ∙ cong (λ n → (d ⋆ n) ⋆ u) (b {s} {v} l m p)
       ∙ Iso.fun (abstractRoundtripViaConcrete d u t m) (z′ , h′))

  stackInterpretability : Interpretability U → Interpretability L → Interpretability stack
  stackInterpretability (hi , a) (lo , b) =
    stackWeakInterpretability hi lo , λ {r} {o} → stackAgreement a b {r} {o}

  stackSplitInterpretability : SplitInterpretability U → SplitInterpretability L → SplitInterpretability stack
  stackSplitInterpretability (hi , a) (lo , b) =
    stackSplitWeakInterpretability hi lo , λ {r} {o} → stackAgreement a b {r} {o}

  -- Recover the lower lift first. It fixes the request for the upper lift.
  stackFaithfulInterpretability : FaithfulInterpretability U → FaithfulInterpretability L →
    FaithfulInterpretability stack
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

  -- The concrete state determines the lower point. Its middle
  -- state then determines at most one choice of slack and upper
  -- point together. We never need UniqueEndpoints U separately.
  stackUniqueEndpoints : UniqueSlack U up down → UniqueEndpoints L → UniqueEndpoints stack
  stackUniqueEndpoints middle (r , o) =
    isEmbedding-∘ r (EmbeddingΣProp (λ s → middle .snd (L.R.abstractState s)) .snd) ,
    isEmbedding-∘ o (EmbeddingΣProp (λ v → middle .fst (L.O.abstractState v)) .snd)

  -- Above we need only unique slack and faithful interpretation.
  -- Below we need the full strong guarantee, including endpoints.
  stackStrongFrom : (outerUp outerDown : Test C) →
    UniqueSlack U up down → FaithfulInterpretability U → StrongInterpretability L outerUp outerDown →
    StrongInterpretability stack outerUp outerDown
  stackStrongFrom outerUp outerDown middle hi ((ends , outer) , lo) =
    (stackUniqueEndpoints middle ends ,
     uniqueSlackCompose U L up down outerUp outerDown middle outer) ,
    stackFaithfulInterpretability hi lo

  -- In particular two strong layers compose.
  stackStrongInterpretability : (outerUp outerDown : Test C) →
    StrongInterpretability U up down → StrongInterpretability L outerUp outerDown →
    StrongInterpretability stack outerUp outerDown
  stackStrongInterpretability outerUp outerDown ((_ , middle) , hi) =
    stackStrongFrom outerUp outerDown middle hi
