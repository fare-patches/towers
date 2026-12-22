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
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
open import Towers.Test
open import Towers.Realizability using (StrongRealizability; liftAlong)
open import Towers.Experiments.Independent.Pair
open import Towers.Skew.Slack using (After; bind)
open import Towers.Experiments.Independent.SpotTrip using (SameStateSpotTrip)
open import Towers.Skew.Totality using (TotalAfter)

open JourneyPair

-- Force the two layers to meet without any slack.
private
  compose : ∀ {ℓ} {A M C : Computation {ℓ}} →
    JourneyPair A M → JourneyPair M C → JourneyPair A C
  compose U L .realize = realize U I⋆ realize L
  compose U L .observe = observe L I⋆ observe U

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : JourneyPair A M) (L : JourneyPair M C) where
  private composeExact = compose U L

  private
    below = converseSpan (observe L)
    module VL = Journey below
    module VC = Journey (converseSpan (observe composeExact))

  -- The lift must start at the actual lower observation. A lift in
  -- the realization span alone cannot be used here for a skew layer.
  totalObservationExactCompose :
    {middle : Test M} {first second combined : Test C} →
    ComposableTests {C = C} first second combined →
    StrongRealizability (converseSpan (observe L)) middle second →
    TotalAfter (observe U) middle → TotalAfter (observe L) first →
    TotalAfter (observe composeExact) combined
  totalObservationExactCompose {middle} {first} {second} {combined}
    combine lifting hi lo c =
    bind C {S = first} {T = second} {U = combined} combine (lo c) finish
    where
    finish : (z : Category.ob C) → VL.Origins z →
      After C second VC.Origins z
    finish z (v , p) with hi (VL.homeState v)
    ... | m , d , sd , u , q with lifting v d sd
    ... | w , g , sg , e , _ =
      subst (After C second VC.Origins) p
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
  exact = compose upper lower

-- The last component would identify the middle states 00 and 10.
noExactObservation : SkewView.Coming.ob exact → ⊥
noExactObservation z =
  true≢false (sym (cong (λ (x : Category.ob M) → x .fst) (z .snd)))

-- In the opposite direction it would identify 10 and 11.
noExactRealization : SkewView.Going.ob exact → ⊥
noExactRealization z =
  true≢false (sym (cong (λ (x : Category.ob M) → x .snd) (z .snd)))
