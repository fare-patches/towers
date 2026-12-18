module Towers.Terminal where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Sigma
open import Towers.Counterexample
open import Towers.Implementation
import Cubical.Categories.Span as S
open import Towers.Progress

-- The abstract system never makes progress. The single strict concrete step
-- reaches an invisible terminal state. Stuttering steps preserve
-- observation and terminality, and dead-end freedom holds vacuously.
abstractMotion : Progress Middle ℓ-zero
abstractMotion .Progress.isProgress _ = ⊥
abstractMotion .Progress.idIsNotProgress x = x
abstractMotion .Progress.transˡ _ _ x = x
abstractMotion .Progress.transʳ _ _ x = x

strict : Progress Bottom ℓ-zero
strict .Progress.isProgress {a} {b} _ = (Label a → ⊥) × Label b
strict .Progress.idIsNotProgress (n , p) = n p
strict .Progress.transˡ f g (n , p) = (λ x → n (f x)) , p
strict .Progress.transʳ f g (n , p) = n , g p

module Example = Dynamics (upper I⋆ lower) abstractMotion strict

preserves : Example.PreservesObservation
preserves {false} {false} _ _ o = o
preserves {false} {true} f no _ = Cubical.Data.Empty.rec (no ((λ x → x) , tt))
preserves {true} _ _ o = Cubical.Data.Empty.rec (invisible o)

deadEndFree : Example.IsDeadEndFree
deadEndFree _ (_ , _ , ())

fails : Example.IsTerminationSound → ⊥
fails sound = invisible (sound start {true} (λ _ → tt)
  (λ { (_ , _ , (n , _)) → n tt }) .fst)

-- The diagram's A^s conclusion also holds for stuttering transitions.
open import Towers.Diagrams
diagram-preserves : Diagrams.Forward (upper I⋆ lower)
  (λ {x} {y} f → Progress.isProgress abstractMotion {x} {y} f → ⊥)
  (λ f → Progress.isProgress strict f → ⊥)
diagram-preserves x {false} f nf =
  start , (((λ _ → tt) , f) , refl) , (λ p → p) , refl , refl
diagram-preserves x {true} f nf =
  Cubical.Data.Empty.rec (invisible (preserves f nf (x , refl)))

-- The concrete event is always enabled, so termination soundness holds
-- vacuously. Its abstract effect is always the identity.
open import Towers.Ambiguity using (Effects; _∙ₑ_)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Bool using (true≢false)
open import Cubical.Categories.Functor.Base using (Functor; 𝟙⟨_⟩)

event : Progress Effects ℓ-zero
event .Progress.isProgress f = f ≡ false
event .Progress.idIsNotProgress = true≢false
event .Progress.transˡ true g p = p
event .Progress.transˡ false g p = refl
event .Progress.transʳ f g p = cong (λ a → a ∙ₑ g) p

spin : Implementation Bottom Effects
spin .S.Span.apex = Effects
spin .S.Span.right = 𝟙⟨ Effects ⟩
spin .S.Span.left .Functor.F-ob _ = false
spin .S.Span.left .Functor.F-hom _ x = x
spin .S.Span.left .Functor.F-id = refl
spin .S.Span.left .Functor.F-seq _ _ = refl

module Spin = Dynamics spin strict event

terminationSound : Spin.IsTerminationSound
terminationSound x f stop = Cubical.Data.Empty.rec (stop (tt , false , refl))

noProgress : Spin.IsDeadEndFree → ⊥
noProgress free with free tt (true , (λ ()) , (λ x → x) , tt) true
... | _ , _ , _ , _ , _ , _ , impossible = impossible

open import Towers.Runs using (module Runs)

-- The tree containing every transition can always take another event.
notLive : Runs.IsLive spin Spin.AA.isProgress Spin.CC.isProgress → ⊥
notLive live = live tt (λ _ → Unit) tt
  (λ _ _ → tt , false , refl , tt) (λ _ _ _ → tt) .snd .snd .snd .snd
