{-
  On a → b → c both legs omit b. Realizing a → b can take us to c.
  The subsequent b → c has then already been performed.
-}
module Towers.Examples.Residual where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
open import Cubical.Categories.Instances.FullSubcategory
import Cubical.Categories.Span.Base as S
open import Towers.Implementation
open import Towers.Test
open import Towers.Observation.Base using (Observability)
open import Towers.Skew.Alignment
open import Towers.Skew.Base
open import Towers.Skew.Forward
open import Towers.Skew.Discrepancy
open import Towers.Skew.Residual
open import Towers.Examples.Fixtures.Chain

private
  endpoint : Point → Type₀
  endpoint a = Unit
  endpoint b = ⊥
  endpoint c = Unit

  partial : Implementation M M
  partial = S.span (FullSubcategory M endpoint)
        (FullInclusion M endpoint) (FullInclusion M endpoint)

  near : Point → Point → Type₀
  near a c = ⊥
  near _ _ = Unit

  idle small : Test M
  idle {x} {y} _ = x ≡ y
  small {x} {y} _ = near x y

  finish : Observability partial small
  finish x {a} f = (a , tt) , f , ≤-refl , tt , isProp≤ _ _
  finish x {b} f =
    (c , tt) , ≤-trans f ≤-sucℕ , ≤-sucℕ , tt , isProp≤ _ _
  finish x {c} f = (c , tt) , f , ≤-refl , tt , isProp≤ _ _

  lag : M [ b , c ]
  lag = ≤-sucℕ

  atEnd : View.O.ob partial
  atEnd = (c , tt)

unobservable : View.ObservationWitness partial b → ⊥
unobservable ((x , e) , p) = subst endpoint p e

unrealizable : View.ObservationWitness (S.converseSpan partial) b → ⊥
unrealizable = unobservable

-- Starting at the supplied representative costs nothing in either direction.
immediate : ∀ x →
  BoundedReturn (aligned partial) (alignedEffects partial) idle idle x
immediate = alignedReturn partial idle idle refl refl

-- Pay for the initial lag exactly once.
tripBound : near b c
tripBound = forwardTrip (aligned partial) {alignedEffects partial}
  {small} {idle}
  {small} {idle} (λ {x} {y} {z} f g sf p →
    subst (near x) p sf)
  {b} (atEnd , lag , tt) immediate .snd

private
  join : ComposableTests {C = M} idle small small
  join {x} {y} {z} f g p sg = subst (λ w → near w z) (sym p) sg

  -- Take both transitions in the realization direction. The shared
  -- witness can immediately serve as the next observation.
  start = continueAfterLag (reverseSkew (aligned partial))
    {alignedEffects (S.converseSpan partial)} {idle} {small} {small}
    join (alignedForward (S.converseSpan partial) {small} finish)
    (a , tt) {a} {b} ≤-refl zero-≤
    (residualId M idle refl {a} {b} zero-≤)

  result = continueAfterLag (reverseSkew (aligned partial))
    {alignedEffects (S.converseSpan partial)} {idle} {small} {small}
    join (alignedForward (S.converseSpan partial) {small} finish)
    (start .fst) {b} {c} (start .snd .snd .fst) lag
    (c , ≤-refl , ≤-refl , refl , isProp≤ _ _)

alreadyDone : result .snd .fst ≡ Category.id M {c}
alreadyDone = isProp≤ _ _

-- A concrete transition to b stores b → c in the observation apex. The
-- opposite switch immediately realizes c and retains precisely this lag.
private
  ids : ∀ {x} → small (Category.id M {x})
  ids {a} = tt
  ids {b} = tt
  ids {c} = tt

  switches : ExactSwitches partial small small
  switches = switchBoth partial small small (finish , finish)

  observed = switches .fst (((a , (a , tt)) , ≤-refl) , tt) {b} zero-≤
  resumed = returnAtPrefix (S.converseSpan partial) small small ids
    (observed .fst)

storedLag : observed .fst .fst .snd ≡ lag
storedLag = refl

resumedEffect : resumed .snd .snd .snd .fst ≡ lag
resumedEffect = refl
