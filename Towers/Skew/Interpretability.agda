{-
  Fix the realization, the observation and the concrete transition
  between them. Interpretability says there is a transition in the
  implementation's history accounting for that execution, and all
  such transitions agree on what happened abstractly.

  If a service ends up idle after sending a receipt, its history
  must settle whether it sent one receipt or two. Two witnesses may
  still group the machine writes differently. Faithful interpretability
  also settles that choice. Strong interpretability recovers the
  endpoints and constrains the possible slack as well.

  In a simple implementation we can observe and resume at every bridge state.
  Its weak, ordinary and faithful grades are then the same definitions.
  The strong grade also needs the slack policy (see Strong).
-}
module Towers.Skew.Interpretability where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; fiber; _≃_; idEquiv)
open import Cubical.Foundations.HLevels using (isContrΣ; isContrRetract; isPropΣ; isPropRetract)
open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding-∘; EmbeddingΣProp)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Categories.Span.Cospan using (module CospanMaps)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
import Cubical.HITs.PropositionalTruncation as PT
open import Towers.Implementation
open import Towers.Test using (Test)
open import Towers.Skew.Crossings
open import Towers.Skew.Slack using (identitySlack)
open import Towers.Skew.Composition using (module Stack)
open import Towers.Skew.Interpretability.Strong public
import Towers.Interpretability as Aligned

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I
  open DirectionalSkewView I
  private
    start = atPoint realization
    stop = atPoint observation

  -- Only ask for lifts from a realization to an observation.
  -- The bridge transition already carries the abstract answer.
  WeakInterpretability : Type ℓ
  WeakInterpretability = (r : R.ob) (o : O.ob) (f : C [ R.concreteState r , O.concreteState o ]) →
    PT.∥ fiber (concreteTransition {start r} {stop o}) f ∥₁

  -- Two bridge runs can explain the same machine run. Do they
  -- agree on what the user saw?
  Agreement : Type ℓ
  Agreement = ∀ {r o} (g k : B [ start r , stop o ]) →
    concreteTransition g ≡ concreteTransition k → abstractTransition g ≡ abstractTransition k

  Interpretability : Type ℓ
  Interpretability = WeakInterpretability × Agreement

  -- Agreement lets us report the abstract effect without choosing a lift.
  interpret : Interpretability → ∀ r o →
    C [ R.concreteState r , O.concreteState o ] → A [ R.abstractState r , O.abstractState o ]
  interpret (exists , agree) r o f =
    PT.rec→Set (Category.isSetHom A) (λ w → abstractTransition (w .fst))
      (λ p q → agree {r} {o} (p .fst) (q .fst) (p .snd ∙ sym (q .snd))) (exists r o f)

  faithful→ordinary : FaithfulInterpretability I → Interpretability
  faithful→ordinary ff .fst r o f = PT.∣ ff r o .isEquiv.equiv-proof f .fst ∣₁
  faithful→ordinary ff .snd {r} {o} g k p =
    cong (λ w → abstractTransition (w .fst))
      (isContr→isProp (ff r o .isEquiv.equiv-proof _) (g , p) (k , refl))

  -- A guarantee for every bridge transition applies in particular from R to O.
  historyWeakInterpretability : Aligned.WeakInterpretability history → WeakInterpretability
  historyWeakInterpretability ok r o = ok (start r) (stop o)

  historyInterpretability : Aligned.Interpretability history → Interpretability
  historyInterpretability (exists , agree) = historyWeakInterpretability exists ,
    λ {r} {o} → agree {start r} {stop o}

  historyFaithfulInterpretability : Aligned.FaithfulInterpretability history → FaithfulInterpretability I
  historyFaithfulInterpretability ok r o = ok (start r) (stop o)

  -- With identity slack, recovering the history witness suffices if
  -- it has at most one name of each kind. A point may still serve both.
  historyStrongInterpretability :
    Aligned.StrongInterpretability history → ((k : Kind) → isEmbedding (atPoint k)) →
    StrongInterpretability I (identitySlack C) (identitySlack C)
  historyStrongInterpretability (emb , ff) names =
    (ends , uniqueIdentitySlack I ends) , historyFaithfulInterpretability ff
    where
    ends : UniqueEndpoints I
    ends = isEmbedding-∘ {f = concreteState} {h = start} emb (names realization) ,
           isEmbedding-∘ {f = concreteState} {h = stop} emb (names observation)

-- When R and O both use all of B, these definitions agree directly.
module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  alignedInterpretability : Aligned.Interpretability I ≃ Interpretability (aligned I)
  alignedInterpretability = idEquiv _

  alignedFaithfulInterpretability : Aligned.FaithfulInterpretability I ≃ FaithfulInterpretability (aligned I)
  alignedFaithfulInterpretability = idEquiv _

-- The lower layer explains the machine run. The upper layer must
-- explain the resulting bytecode run with both advances included.
module _ {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M)
         (L : SkewImplementation M C) (up down : Test M) where
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    open Stack U L up down
    open Category M using (_⋆_)

    -- The common future at the start is the lower state. At the end
    -- it is the upper state. Thus the lower run followed by u fixes
    -- the entire run between common futures, even if neither layer
    -- stays ahead throughout. If the two layers report middle runs
    -- p and q respectively, they must agree that d ⋆ q ⋆ u ≡ p.
    open CospanMaps M using (companionConjoint; Cell; companion; conjoint)

    account : ∀ {a b x y} (d : M [ U.concreteState a , L.abstractState x ])
      (u : M [ L.abstractState y , U.concreteState b ]) (w : U.B [ a , b ]) (l : L.B [ x , y ]) →
      Iso (Cell (companion d) (conjoint u) (U.concreteTransition w) (L.abstractTransition l))
          ((d ⋆ L.abstractTransition l) ⋆ u ≡ U.concreteTransition w)
    account d u w l = companionConjoint d u (U.concreteTransition w) (L.abstractTransition l)

    -- Pair the two layer runs with the induced run of common futures.
    join : ∀ {a b x y} (d : M [ U.concreteState a , L.abstractState x ])
      (u : M [ L.abstractState y , U.concreteState b ]) (w : U.B [ a , b ]) (l : L.B [ x , y ]) →
      U.concreteTransition w ≡ (d ⋆ L.abstractTransition l) ⋆ u →
      SkewImplementation.B stack [ (((a , x) , _) , companion d .snd) ,
                                    (((b , y) , _) , conjoint u .snd) ]
    join d u w l eq = ((w , l) , c .fst) , c .snd
      where c = Iso.inv (account d u w l) (sym eq)

  stackWeakInterpretability : WeakInterpretability U → WeakInterpretability L →
    WeakInterpretability stack
  stackWeakInterpretability hi lo (s , r , d , _) (v , o , u , _) f =
    PT.rec PT.squash₁ (λ { (l , pf) →
      PT.map (λ { (w , eq) → join d u w l eq , pf })
        (hi r o ((d ⋆ L.abstractTransition l) ⋆ u)) }) (lo s v f)

  -- Lower agreement fixes the middle transition, including both
  -- advances. Upper agreement then fixes the abstract effect.
  stackInterpretability : Interpretability U → Interpretability L → Interpretability stack
  stackInterpretability (hi , _) (lo , _) .fst = stackWeakInterpretability hi lo
  stackInterpretability (_ , a) (_ , b) .snd {s , r , d , _} {v , o , u , _}
      (((w , l) , z) , h) (((t , m) , z′) , h′) p =
    a {r} {o} w t
      (sym (Iso.fun (account d u w l) (z , h))
       ∙ cong (λ n → (d ⋆ n) ⋆ u) (b {s} {v} l m p)
       ∙ Iso.fun (account d u t m) (z′ , h′))

  -- Recover the lower lift first. It fixes the request for the upper lift.
  stackFaithfulInterpretability : FaithfulInterpretability U → FaithfulInterpretability L →
    FaithfulInterpretability stack
  stackFaithfulInterpretability hi lo (s , r , d , _) (v , o , u , _) .isEquiv.equiv-proof f =
    isContrRetract
      (λ { ((((w , l) , z) , h) , pf) → (l , pf) , w ,
        sym (Iso.fun (account d u w l) (z , h)) })
      (λ { ((l , pf) , w , eq) → join d u w l eq , pf })
      (λ { ((((w , l) , z) , h) , pf) i →
        let c = Iso.ret (account d u w l) (z , h) i
        in (((w , l) , c .fst) , c .snd) , pf })
      (isContrΣ (lo s v .isEquiv.equiv-proof f) λ { (l , _) →
        hi r o .isEquiv.equiv-proof ((d ⋆ L.abstractTransition l) ⋆ u) })

  -- Keep the machine advance outside. The bytecode advance becomes
  -- part of the composite observation or realization point.
  totalSlackCompose : (outerUp outerDown : Test C) →
    TotalSlack U up down → TotalSlack L outerUp outerDown → TotalSlack stack outerUp outerDown
  totalSlackCompose _ _ (next , prev) (next′ , prev′) .fst c with next′ c
  ... | v , t = (v , next (L.abstractState (L.atPoint observation v))) , t
  totalSlackCompose _ _ (next , prev) (next′ , prev′) .snd c with prev′ c
  ... | s , t = (s , prev (L.abstractState (L.atPoint realization s))) , t

  -- Group each machine point with its own advance first. Uniqueness
  -- below then fixes the state where we apply uniqueness above.
  uniqueSlackCompose : (outerUp outerDown : Test C) →
    UniqueSlack U up down → UniqueSlack L outerUp outerDown → UniqueSlack stack outerUp outerDown
  uniqueSlackCompose _ _ (next , prev) (next′ , prev′) =
    (λ c → isPropRetract (λ { ((v , w) , t) → (v , t) , w })
       (λ { ((v , t) , w) → (v , w) , t }) (λ _ → refl)
       (isPropΣ (next′ c) λ x → next (L.abstractState (L.atPoint observation (x .fst))))) ,
     (λ c → isPropRetract (λ { ((s , w) , t) → (s , t) , w })
       (λ { ((s , t) , w) → (s , w) , t }) (λ _ → refl)
       (isPropΣ (prev′ c) λ x → prev (L.abstractState (L.atPoint realization (x .fst)))))

  -- Recover the lower point from the machine state, then use the
  -- upper slack policy to recover the rest of the composite point.
  stackStrongInterpretability : (outerUp outerDown : Test C) →
    StrongInterpretability U up down → StrongInterpretability L outerUp outerDown →
    StrongInterpretability stack outerUp outerDown
  stackStrongInterpretability outerUp outerDown
      ((_ , middle) , hi) (((r , o) , outer) , lo) =
    ((isEmbedding-∘ r (EmbeddingΣProp (λ s → middle .snd (L.abstractState (L.atPoint realization s))) .snd) ,
      isEmbedding-∘ o (EmbeddingΣProp (λ v → middle .fst (L.abstractState (L.atPoint observation v))) .snd)) ,
     uniqueSlackCompose outerUp outerDown middle outer) ,
    stackFaithfulInterpretability hi lo
