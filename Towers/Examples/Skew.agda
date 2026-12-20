{-
  Two flags can be set independently and never cleared. The upper layer
  uses 10 in both directions. The lower layer observes at 00 and realizes
  at 11. Neither exact composite has a single witness. The comma composite
  retains 00 → 10 on the way up and 10 → 11 on the way down.
-}
module Towers.Examples.Skew where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functors.Constant
open import Cubical.Categories.Instances.BinProduct
import Cubical.Categories.Span.Base as S
open import Towers.Counterexamples.Fixtures.Effects using (Silent)
open import Towers.Counterexamples.Fixtures.Return using (Bottom)
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Exact using (composeExact)
open import Towers.Skew.Realization
open import Towers.Skew.Budget
open import Towers.Skew.Totality
open import Towers.Skew.Forward
open import Towers.Skew.Soundness
open import Towers.Skew.EffectMeaning
open import Towers.Skew.AlignedAdjunction using (alignedObservation)
open import Towers.Observation.Properties using (observableId)

open SkewImplementation
open TransitionRealization

private
  M = Bottom ×C Bottom

  mid : Category.ob M
  mid = true , false

  upper : SkewImplementation Silent M
  upper = aligned (S.span Silent (𝟙⟨ Silent ⟩) (Constant Silent M mid))

  lower : SkewImplementation M Silent
  lower .observe =
    S.span Silent (𝟙⟨ Silent ⟩) (Constant Silent M (false , false))
  lower .realize = S.span Silent (Constant Silent M (true , true)) (𝟙⟨ Silent ⟩)

  -- Exact composition requires matching middle states. Here the
  -- upper safe point lies strictly between the two lower ones.
  exact = composeExact upper lower

noExactObservation : View.O.ob (observe exact) → ⊥
noExactObservation z =
  true≢false (sym (cong (λ (x : Category.ob M) → x .fst) (z .snd)))

noExactRealization : View.O.ob (realize exact) → ⊥
noExactRealization z =
  true≢false (sym (cong (λ (x : Category.ob M) → x .snd) (z .snd)))

private
  E : TransitionRealization upper
  E .realizeTransition _ _ _ = Category.id M {mid}
  E .before _ _ _ = refl
  E .after _ _ _ = refl

  D : TransitionRealization lower
  D .realizeTransition _ _ _ = tt
  D .before _ _ _ = refl
  D .after _ _ _ = refl

-- Observation can set only the first flag, realization only the second.
-- The upper layer changes neither flag. The lower layer must
-- accept the combined effect of setting both flags.
private
  up down idle : Test M
  up {x} {y} _ = x .snd ≡ y .snd
  down {x} {y} _ = x .fst ≡ y .fst
  idle {x} {y} _ = x ≡ y

  module B = Budgeted upper lower up down

  twoFlags : Test M
  twoFlags {x} {y} h =
    Σ[ m ∈ Category.ob M ] Σ[ s ∈ M [ x , m ] ] Σ[ t ∈ M [ m , y ] ]
      up s × down t × (s ⋆⟨ M ⟩ t ≡ h)

  silent : Test Silent
  silent _ = Unit

  first : M [ (false , false) , mid ]
  first = (λ _ → tt) , (λ ())

  second : M [ mid , (true , true) ]
  second = (λ x → x) , (λ _ → tt)

simple : SimpleRealization (B.realization E D) silent silent
simple = B.simpleRealizationCompose E D {silent} {idle} {up} {twoFlags} {silent}
  (λ _ _ p q → p ∙ cong snd q)
  (λ s t p q → _ , s , t , p , q , refl)
  (λ _ _ _ _ → refl) (λ _ _ _ _ → tt)

neitherAllowanceAlone :
  (up (first ⋆⟨ M ⟩ second) ⊎ down (first ⋆⟨ M ⟩ second)) → ⊥
neitherAllowanceAlone (inl p) = true≢false (sym p)
neitherAllowanceAlone (inr p) = true≢false (sym p)

-- Even an unlimited prefix cannot get from 11 back to 10. Going up
-- we only encounter 00, which can reach 10 by setting the first flag.
noUpperCoverage : (S : Test M) → TotalObservation upper S → ⊥
noUpperCoverage S cover with cover (true , true)
... | z , f , _ , _ , p =
  subst (λ m → M [ (true , true) , m ]) (sym p) f .snd tt

observeAll : TotalObservation B.composite silent
observeAll = totalAfterCompose (observe lower) (observe upper) {silent} {up}
  (λ _ → tt , tt , tt , tt , refl)
  (λ _ → mid , first , refl , tt , refl)

-- Going down we only encounter 10. It can reach 11 by setting the
-- second flag. Requiring this from 00 would exceed the allowance.
realizeAll : TotalRealization B.composite silent
realizeAll = totalAfterCompose (realize upper) (realize lower) {silent} {down}
  (λ _ → tt , tt , tt , tt , refl)
  (λ _ → (true , true) , second , refl , tt , refl)

-- Each side sees the entire concrete computation faithfully.
-- They nevertheless disagree on the meaning of its sole state.
lowerSound : isSkewSound lower
lowerSound = ((λ _ _ → idEquiv _ .snd) , (λ _ _ → idEquiv _ .snd)) ,
  (λ _ _ → idEquiv _ .snd) , (λ _ _ → idEquiv _ .snd)

-- Even with no work requested, reporting 00 after realizing 11
-- would have to clear both flags.
noTransitionObservation : TransitionObservation lower → ⊥
noTransitionObservation read = observeTransition lower read tt tt tt .fst tt

noForwardObservation :
  (rel : TransitionCorrespondence lower) (S : Test Silent) →
  ForwardObservation lower rel S → ⊥
noForwardObservation rel S report with report tt {tt} tt
... | _ , _ , _ , h , _ = h .fst tt

-- Two identity layers on M. The realization lag sets the first
-- flag. After no concrete work, observation sets the second flag.
-- The abstract effect must include both changes.
private
  flags = idImpl M
  layer = aligned flags
  module F = Budgeted layer layer down up

  read = alignedObservation flags (skewSoundId M .fst .snd)
  reports = observedEffects layer read

  setSecond : ForwardObservation layer reports down
  setSecond = recoverAtCheckpoint layer {reports} {down}
    (skewSoundId M .snd .fst)
    (observedMeaning layer read)
    (λ r {z} f → (z .fst , true) , ((λ x → x) , (λ _ → tt)) , refl ,
      ∣ (z .fst , true) , refl ∣₁)

  bothFlags : ForwardObservation F.composite
    (compositeEffects layer layer down up
      reports (alignedEffects flags)) idle
  bothFlags = forwardCompose layer layer down up
    reports (alignedEffects flags) {idle}
    setSecond (alignedForward flags {idle} (observableId M idle refl))

  initial : View.O.ob (realize F.composite)
  initial = ((((false , false) , mid) , first) , refl)

bothFlagsReported :
  bothFlags initial {mid} (Category.id M) .snd .snd .snd .fst ≡
  (first ⋆⟨ M ⟩ second)
bothFlagsReported = refl

-- Supply both checkpoints directly. No concrete work occurs between
-- them, but the composed observation must still report both lags.
bothLagsObserved :
  observeTransition F.composite
    (F.observation (observationId M) (observationId M))
    initial (((mid , (true , true)) , second) , refl) (Category.id M) ≡
    (first ⋆⟨ M ⟩ second)
bothLagsObserved = refl
