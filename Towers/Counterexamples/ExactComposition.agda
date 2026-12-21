{-
  Requiring two layers to stop at exactly the same middle state
  can leave the composite with no observations or realizations.
  Both concrete legs can still be full embeddings. Neither
  embedding promises that any witnesses exist.

  Two flags can be set independently. The lower layer observes
  at 00 and realizes at 11. The upper layer uses 10 for both.
  Neither pair matches, yet 00 → 10 and 10 → 11 are possible.
  Towers.Examples.DisjointSafePoints uses those transitions to connect the layers.

  Here the pullback requires equality. The positive results show
  how to reach a common state by doing extra concrete work below,
  provided the appropriate lower span can lift the middle transition
  exactly and the concrete budget covers both stages.
-}
module Towers.Counterexamples.ExactComposition where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Bool using (true≢false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding using (isEmbedding-∘)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.PathPullback
  using (module PathPullback)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.Categories.Span.Relation using (fullyFaithfulLeftCompose)
open import Towers.Implementation
open import Towers.Test
open import Towers.Realizability using (StrongRealizability; liftAlong)
open import Towers.Interpretability using (fullEmbeddingCompose)
open import Towers.Skew.Base
open import Towers.Skew.Lag using (After; bind)
open import Towers.Skew.SpotTrip using (SameStateSpotTrip)
import Towers.Counterexamples.FullEmbeddings as E
open import Towers.Skew.Totality using (TotalObservation)

open SkewImplementation

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  -- Match realizations from U to L and observations from L to U.
  -- Neither match records an intervening middle transition.
  composeExact : SkewImplementation A C
  composeExact .realize = realize U I⋆ realize L
  composeExact .observe = observe L I⋆ observe U

  embeddingsExact : E.hasFullEmbeddings U → E.hasFullEmbeddings L →
    E.hasFullEmbeddings composeExact
  embeddingsExact (ur , uo) (lr , lo) =
    fullEmbeddingCompose (realize U) (realize L) ur lr ,
    isEmbedding-∘ (lo .fst) (P.embedding₁ (uo .fst)) ,
    fullyFaithfulLeftCompose (observe L) (observe U) (lo .snd) (uo .snd)
    where module P = PathPullback (View.awayLeg (observe L)) (View.homeLeg (observe U))

  private
    below = converseSpan (observe L)
    module VL = View below
    module VC = View (converseSpan (observe composeExact))

  -- The lift must start at the actual lower observation. A lift in
  -- the realization span alone cannot be used here for a skew layer.
  totalObservationExactCompose :
    {middle : Test M} {first second combined : Test C} →
    ComposableTests {C = C} first second combined →
    StrongRealizability (converseSpan (observe L)) middle second →
    TotalObservation U middle → TotalObservation L first →
    TotalObservation composeExact combined
  totalObservationExactCompose {middle} {first} {second} {combined}
    combine lifting hi lo c =
    bind C {S = first} {T = second} {U = combined} combine (lo c) finish
    where
    finish : (z : Category.ob C) → VL.AwayWitness z →
      After C second VC.AwayWitness z
    finish z (v , p) with hi (VL.homeState v)
    ... | m , d , sd , u , q with lifting v d sd
    ... | w , g , sg , e , _ =
      subst (After C second VC.AwayWitness) p
        (VL.awayState w , VL.awayTransition g , sg , ((w , u) , e ∙ sym q) , refl)

  -- First resume below. From that particular representative, lift the
  -- middle transition required to resume above. The resulting concrete
  -- budget may be larger than either input budget.
  sameStateSpotTripExactCompose :
    {middle : Test M} {first second combined : Test C} →
    ComposableTests {C = C} first second combined →
    StrongRealizability (realize L) middle second →
    SameStateSpotTrip (reverseSkew U) middle → SameStateSpotTrip (reverseSkew L) first →
    SameStateSpotTrip (reverseSkew composeExact) combined
  sameStateSpotTripExactCompose {middle} {second = second}
    combine liftMiddle hi lo
    ((v , u) , p) with hi u | lo v
  ... | r , e , d , sd | s , q , g , sg
    with liftAlong (realize L) {middle} {second} liftMiddle s (q ∙ p) d sd
  ... | w , k , sk , match , _ =
    ((r , w) , sym match) , e , (g ⋆⟨ C ⟩ SkewView.Going.awayTransition L k) ,
    combine g _ sg sk

private
  open import Towers.Counterexamples.Fixtures.TwoFlags
  exact = composeExact upper lower

-- The last component would identify the middle states 00 and 10.
noExactObservation : SkewView.Coming.ob exact → ⊥
noExactObservation z =
  true≢false (sym (cong (λ (x : Category.ob M) → x .fst) (z .snd)))

-- In the opposite direction it would identify 10 and 11.
noExactRealization : SkewView.Going.ob exact → ⊥
noExactRealization z =
  true≢false (sym (cong (λ (x : Category.ob M) → x .snd) (z .snd)))
