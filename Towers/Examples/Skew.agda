{-
  Two flags can be set independently and never cleared. The upper layer
  uses 10 in both directions. The lower layer observes at 00 and realizes
  at 11. Neither exact composite has a single witness. The comma composite
  retains 00 → 10 on the way up and 10 → 11 on the way down.
-}
module Towers.Examples.Skew where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Sigma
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
open import Towers.Skew.RoundTrip
open import Towers.Skew.Composition
open import Towers.Skew.Budget

open SkewImplementation
open RoundTrip
open Execution
open Triangles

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

  exact = composeExact upper lower
  composite = composeSkew upper lower

noExactObservation : View.O.ob (observe exact) → ⊥
noExactObservation z =
  true≢false (sym (cong (λ (x : Category.ob M) → x .fst) (z .snd)))

noExactRealization : View.O.ob (realize exact) → ⊥
noExactRealization z =
  true≢false (sym (cong (λ (x : Category.ob M) → x .snd) (z .snd)))

private
  hi : RoundTrip upper tt
  hi .start = tt
  hi .finish = tt
  hi .prefix = tt
  hi .suffix = tt
  hi .delay = Category.id M {mid}

  lo : ∀ a → RoundTrip lower a
  lo a .start = tt
  lo a .finish = tt
  lo a .prefix = (λ _ → tt) , (λ _ → tt)
  lo a .suffix = (λ ()) , (λ ())
  lo a .delay = tt

  E : Execution upper
  E .run _ _ _ = Category.id M {mid}
  E .before _ _ _ = refl
  E .after _ _ _ = refl

  D : Execution lower
  D .run _ _ _ = tt
  D .before _ _ _ = refl
  D .after _ _ _ = refl

  hiLaws : Triangles upper E hi
  hiLaws .realization _ _ = tt , refl , refl
  hiLaws .observation _ _ = tt , refl , refl

  emptyPath : ∀ {X : Type₀} {f g : ⊥ → X} → f ≡ g
  emptyPath = funExt (λ ())

  loLaws : ∀ a → Triangles lower D (lo a)
  loLaws a .realization _ _ = tt , refl , refl
  loLaws a .observation _ h =
    tt , ΣPathP (emptyPath , emptyPath) , refl

  open CommaAdjunction

  hiAdj : CommaAdjunction upper
  hiAdj .unit _ = hi
  hiAdj .counit = E
  hiAdj .triangles _ = hiLaws

  loAdj : CommaAdjunction lower
  loAdj .unit = lo
  loAdj .counit = D
  loAdj .triangles = loLaws

adjunction : CommaAdjunction composite
adjunction = composeAdjunction upper lower hiAdj loAdj

-- Observation can set only the first flag, realization only the second.
-- No flag changes during the upper execution. The lower layer must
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
  first = lo mid .suffix

  second : M [ mid , (true , true) ]
  second = lo mid .prefix

budgeted : CommaAdjunction B.composite
budgeted = B.adjunction hiAdj loAdj (λ _ → refl) (λ _ → refl)

simple : SimpleExecution (budgeted .counit) silent silent
simple = B.simpleExecutionCompose E D {silent} {idle} {up} {twoFlags} {silent}
  (λ _ _ p q → p ∙ cong snd q)
  (λ s t p q → _ , s , t , p , q , refl)
  (λ _ _ _ _ → refl) (λ _ _ _ _ → tt)

neitherAllowanceAlone :
  (up (first ⋆⟨ M ⟩ second) ⊎ down (first ⋆⟨ M ⟩ second)) → ⊥
neitherAllowanceAlone (inl p) = true≢false (sym p)
neitherAllowanceAlone (inr p) = true≢false (sym p)
