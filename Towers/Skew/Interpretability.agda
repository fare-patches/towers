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

  For an aligned implementation both kinds of safe point use the
  original span. The comparisons below check all three guarantees
  against the aligned definitions. ForPair handles the more general
  question of testing an independently supplied correspondence.
-}
module Towers.Skew.Interpretability where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; equivFun)
open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding-∘)
open import Towers.Implementation
open import Towers.Test using (Test)
open import Towers.Skew.Crossings
open import Towers.Skew.Slack using (identitySlack)
import Towers.Interpretability as Aligned
import Towers.Skew.Interpretability.ForPair as Pair
import Towers.Skew.Interpretability.Aligned as Compare
import Towers.Skew.Interpretability.Strong as Strong
open Strong public using
  (includePointFullyFaithful; atPointInjective
  ; uniqueEndpoints→fullEmbedding; strong→includePointFullEmbedding)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  -- Some history arrow explains the concrete run from r to o.
  -- The proof hides the arrow. To record a chosen account, obtain
  -- an actual Answer as in Towers.Skew.Trips. See HerlihyWing1990 §2.2.
  WeakInterpretability = Pair.WeakInterpretability (crossings I) (correspondence I)
  -- If two history arrows explain the same run with the same endpoints,
  -- they report the same abstract effect. Agreement alone allows no answers.
  Agreement = Pair.Agreement (crossings I) (correspondence I)
  -- Determinate interpretation recovers the abstract effect from the
  -- run and its endpoints. A receipt count can be recoverable even
  -- when the grouping of writes into receipts is ambiguous.
  Interpretability = Pair.Interpretability (crossings I) (correspondence I)
  -- Compute that common effect without selecting a history arrow.
  interpret = Pair.interpret (crossings I) (correspondence I)
  -- A previously saved answer has exactly the effect we recompute.
  interpretAgrees = Pair.interpretAgrees (crossings I) (correspondence I)
  -- The run and both endpoint witnesses also determine the history
  -- arrow. We can reconstruct the grouping instead of logging it.
  FaithfulInterpretability = Pair.FaithfulInterpretability (crossings I) (correspondence I)
  -- Keep the guarantee about the effect alone.
  faithful→ordinary = Pair.faithful→ordinary (crossings I) (correspondence I)

  -- Each direction has its own slack policy. A choice can be
  -- unique without being available at every machine state.
  UniqueSlack = Strong.UniqueSlack (crossings I)
  TotalSlack = Strong.TotalSlack (crossings I)

  -- At known safe points we can also recover the endpoint witnesses.
  -- The two tests allow at most one slack choice in each direction.
  -- This concerns reconstruction. Keeping an earlier decision as a
  -- run grows is a separate requirement (Golab2011).
  StrongInterpretability : Test C → Test C → Type ℓ
  StrongInterpretability = Strong.StrongInterpretability (crossings I) (correspondence I)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  alignedInterpretability : Aligned.Interpretability I ≃ Interpretability (aligned I)
  alignedInterpretability = Compare.alignedInterpretability I

  alignedFaithfulInterpretability :
    Aligned.FaithfulInterpretability I ≃ FaithfulInterpretability (aligned I)
  alignedFaithfulInterpretability = Compare.alignedFaithfulInterpretability I

  alignedStrongInterpretability : Aligned.StrongInterpretability I ≃
    StrongInterpretability (aligned I) (identitySlack C) (identitySlack C)
  alignedStrongInterpretability = Strong.alignedStrongInterpretability I

-- Any guarantee about runs between arbitrary witnesses of the history
-- applies in particular from a realization to an observation. The
-- converse would also have to cover unmarked entries. Strong recovery
-- additionally depends on the names of points and the slack policy.
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    open SkewImplementation I
    start = atPoint realization
    stop = atPoint observation

  historyWeakInterpretability : Aligned.WeakInterpretability history → WeakInterpretability I
  historyWeakInterpretability ok r o =
    equivFun (Compare.alignedWeakInterpretability history) ok (start r) (stop o)

  historyInterpretability : Aligned.Interpretability history → Interpretability I
  historyInterpretability ok =
    historyWeakInterpretability (ok .fst) ,
    λ r o → equivFun (Compare.alignedInterpretability history) ok .snd (start r) (stop o)

  historyFaithfulInterpretability :
    Aligned.FaithfulInterpretability history → FaithfulInterpretability I
  historyFaithfulInterpretability ok r o =
    Compare.alignedFaithful history ok (start r) (stop o)

  -- With identity slack, recovering the history witness suffices if
  -- it has at most one name of each kind. A point may still serve both.
  historyStrongInterpretability :
    Aligned.StrongInterpretability history → ((k : Kind) → isEmbedding (atPoint k)) →
    StrongInterpretability I (identitySlack C) (identitySlack C)
  historyStrongInterpretability (emb , ff) names =
    (ends , Strong.uniqueIdentitySlack (crossings I) ends) , historyFaithfulInterpretability ff
    where
    ends : Strong.UniqueEndpoints (crossings I)
    ends = isEmbedding-∘ {f = concreteState} {h = start} emb (names realization) ,
           isEmbedding-∘ {f = concreteState} {h = stop} emb (names observation)

open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Foundations.HLevels using (isContrΣ; isContrRetract; isPropΣ; isPropRetract)
open import Cubical.Functions.Embedding using (EmbeddingΣProp)
import Cubical.HITs.PropositionalTruncation as PT
open import Towers.Skew.Composition using (module Stack)

-- The lower layer explains the machine run. The upper layer must
-- explain the resulting bytecode run with both advances included.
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
    PT.rec PT.squash₁ (λ { (_ , l , pf , _) →
      PT.map (λ { (h , w , eq , ph) → h , ((w , l) , sym eq) , pf , ph })
        (hi r o ((d ⋆ L.abstractTransition l) ⋆ u)) }) (lo s v f)

  -- Lower agreement fixes the middle transition. Upper agreement
  -- then fixes the abstract answer, even if the bridge runs differ.
  stackInterpretability : Interpretability U → Interpretability L → Interpretability stack
  stackInterpretability (hi , _) (lo , _) .fst = stackWeakInterpretability hi lo
  stackInterpretability (_ , a) (_ , b) .snd (s , r , d , _) (v , o , u , _) f
      (h , ((w , l) , eq) , pf , ph) (k , ((t , m) , eq′) , pf′ , pk) =
    a r o ((d ⋆ L.abstractTransition m) ⋆ u)
      (h , w , sym eq ∙ cong (λ n → (d ⋆ n) ⋆ u)
        (b s v f (_ , l , pf , refl) (_ , m , pf′ , refl)) , ph)
      (k , t , sym eq′ , pk)

  -- A unique lower answer followed by a unique upper answer fixes
  -- both bridge transitions. Their agreement in M is a proposition.
  stackFaithfulInterpretability : FaithfulInterpretability U → FaithfulInterpretability L →
    FaithfulInterpretability stack
  stackFaithfulInterpretability hi lo (s , r , d , _) (v , o , u , _) f =
    isContrRetract
      (λ { (h , ((w , l) , eq) , pf , ph) →
        (L.abstractTransition l , l , pf , refl) , (h , w , sym eq , ph) })
      (λ { ((_ , l , pf , _) , (h , w , eq , ph)) → h , ((w , l) , sym eq) , pf , ph })
      (λ _ → refl)
      (isContrΣ (lo s v f) λ { (_ , l , _ , _) → hi r o ((d ⋆ L.abstractTransition l) ⋆ u) })

  -- Keep the machine advance outside. The bytecode advance becomes
  -- part of the marked point. No search for matching states is needed.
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
