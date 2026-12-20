{-
  Exact composition requires matching middle states. With independently
  chosen safe points it can lose every observation and realization.
  The two flags below admit a forward transition through 10, yet
  neither 00 nor 11 equals 10. Towers.Examples.Skew checks that comma
  composition can use both transitions.

  Exact matching preserves soundness even in this empty case. The
  positive results for observation and resumption require the lower
  layer to realize the transition needed to reach a shared safe point.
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
open import Towers.Soundness using (soundCompose)
open import Towers.Skew.Base
open import Towers.Skew.Lag using (After; bind)
open import Towers.Skew.Resumption using (Resumption)
open import Towers.Skew.Soundness using (isSkewSound)
open import Towers.Skew.Totality using (TotalObservation)

open SkewImplementation

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  composeExact : SkewImplementation A C
  composeExact .realize = realize U I⋆ realize L
  composeExact .observe = observe L I⋆ observe U

  skewSoundExact : isSkewSound U → isSkewSound L →
    isSkewSound composeExact
  skewSoundExact (ur , uo) (lr , lo) =
    soundCompose (realize U) (realize L) ur lr ,
    isEmbedding-∘ (lo .fst) (P.embedding₁ (uo .fst)) ,
    fullyFaithfulLeftCompose (observe L) (observe U) (lo .snd) (uo .snd)
    where module P = PathPullback (View.j (observe L)) (View.φ (observe U))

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
    finish : (z : Category.ob C) → VL.ObservationWitness z →
      After C second VC.ObservationWitness z
    finish z (v , p) with hi (VL.φ ⟅ v ⟆)
    ... | m , d , sd , u , q with lifting v d sd
    ... | w , g , sg , e , _ =
      subst (After C second VC.ObservationWitness) p
        (VL.concrete w , VL.effect g , sg , ((w , u) , e ∙ sym q) , refl)

  -- First resume below. From that particular representative, lift the
  -- middle transition required to resume above. The resulting concrete
  -- budget may be larger than either input budget.
  resumeCompose : {middle : Test M} {first second combined : Test C} →
    ComposableTests {C = C} first second combined →
    StrongRealizability (realize L) middle second →
    Resumption U middle → Resumption L first →
    Resumption composeExact combined
  resumeCompose {middle} {second = second} combine liftMiddle hi lo
    ((v , u) , p) with hi u | lo v
  ... | r , e , d , sd | s , q , g , sg
    with liftAlong (realize L) {middle} {second} liftMiddle s (q ∙ p) d sd
  ... | w , k , sk , match , _ =
    ((r , w) , sym match) , e , (g ⋆⟨ C ⟩ View.effect (realize L) k) ,
    combine g _ sg sk

private
  open import Towers.Counterexamples.Fixtures.TwoFlags
  exact = composeExact upper lower

noExactObservation : View.O.ob (observe exact) → ⊥
noExactObservation z =
  true≢false (sym (cong (λ (x : Category.ob M) → x .fst) (z .snd)))

noExactRealization : View.O.ob (realize exact) → ⊥
noExactRealization z =
  true≢false (sym (cong (λ (x : Category.ob M) → x .snd) (z .snd)))
