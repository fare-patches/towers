{-
  Requiring two layers to stop at exactly the same intermediate state
  can leave the composite with no observations or realizations.
  Both concrete legs can still be full embeddings. Neither
  embedding promises that any witnesses exist.

  Two flags can be set independently. The lower layer observes
  at 00 and realizes at 11. The upper layer uses 10 for both.
  Neither pair matches, yet 00 → 10 and 10 → 11 are possible.
  Towers.Examples.DisjointCrossingPoints uses those transitions to connect the layers.

  Here the pullback requires equality. The positive results show
  how to reach a common state by doing extra concrete work below,
  provided the appropriate lower span can lift the intermediate transition
  exactly and the concrete budget covers both stages.
-}
module Towers.Examples.ExactComposition where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Bool using (true≢false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Straight.Base
open import Towers.Test
open import Towers.Straight.Realizability using (StrongRealizability; liftAlong)
open import Towers.Appendix.Totality using (TotalCrossability)

open import Towers.Skew.Base
open import Towers.Appendix.ReturnCosts using (module Resume)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  private
    observation = observe L I⋆ observe U
    realization = realize U I⋆ realize L

    below = converseSpan (observe L)
    module VL = Journey below

  -- The lift must start at the actual lower observation. A lift in
  -- the realization span alone cannot be used here for a skew layer.
  totalObservationReachabilityExactCompose :
    {middle : Test M} {first second combined : Test C} →
    ComposableTests {C = C} first second combined →
    StrongRealizability (converseSpan (observe L)) middle second →
    TotalCrossability (observe U) middle → TotalCrossability (observe L) first →
    TotalCrossability observation combined
  -- Reach the lower point first, then lift the upper advance exactly below.
  totalObservationReachabilityExactCompose combine lifting hi lo run p with lo run p
  ... | v , f , sf with hi (Category.id M {VL.homeState v}) tt*
  ... | u , d , sd with lifting v d sd
  ... | w , g , sg , e , _ =
    ((w , u) , e) , (f ⋆⟨ C ⟩ VL.awayTransition g) , combine f _ sf sg

  -- First resume below. From that particular representative, lift the
  -- intermediate transition required to resume above. The resulting concrete
  -- budget may be larger than either input budget.
  sameStateSpotTripExactCompose :
    {middle : Test M} {first second combined : Test C} →
    ComposableTests {C = C} first second combined →
    StrongRealizability (realize L) middle second →
    Resume.SameStateSpotTrip U middle → Resume.SameStateSpotTrip L first →
    (x : Journey.B.ob observation) →
    Σ[ y ∈ Journey.B.ob realization ]
      (Journey.homeState realization y ≡ Journey.awayState observation x) ×
      (Σ[ h ∈ C [ Journey.homeState observation x , Journey.awayState realization y ] ] combined h)
  -- Lift the extra intermediate work before combining the concrete costs.
  sameStateSpotTripExactCompose {middle} {second = second}
    combine liftMiddle hi lo
    ((v , u) , p) with hi u | lo v
  ... | r , e , d , sd | s , q , g , sg
    with liftAlong (realize L) {middle} {second} liftMiddle s (q ∙ p) d sd
  ... | w , k , sk , match , _ =
    ((r , w) , sym match) , e , (g ⋆⟨ C ⟩ Journey.awayTransition (realize L) k) ,
    combine g _ sg sk

open import Towers.Examples.Fixtures.TwoFlags


-- The last component would identify the intermediate states 00 and 10.
noExactObservation : Journey.B.ob (observe lower I⋆ observe upper) → ⊥
-- Project the alleged equality to the first flag.
noExactObservation z =
  true≢false (sym (cong (λ (x : Category.ob M) → x .fst) (z .snd)))

-- In the opposite direction it would identify 10 and 11.
noExactRealization : Journey.B.ob (realize upper I⋆ realize lower) → ⊥
-- Project to the second flag instead.
noExactRealization z =
  true≢false (sym (cong (λ (x : Category.ob M) → x .snd) (z .snd)))
