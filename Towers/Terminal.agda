module Towers.Terminal where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Sigma
open import Towers.Counterexample
open import Towers.Implementation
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
preserves {false} {true} f no _ = tt , no ((λ x → x) , tt)
preserves {true} _ _ (_ , ())

deadEndFree : Example.IsDeadEndFree
deadEndFree _ (_ , _ , ())

fails : Example.IsTerminationSound → ⊥
fails sound = sound (false , tt , tt) {true} (λ _ → tt)
  (λ { (_ , _ , (n , _)) → n tt }) .fst .snd

-- The diagram's A^s conclusion also holds for stuttering transitions.
open import Towers.Diagrams
diagram-preserves : Diagrams.Forward (upper I⋆ lower)
  (λ {x} {y} f → Progress.isProgress abstractMotion {x} {y} f → ⊥)
  (λ f → Progress.isProgress strict f → ⊥)
diagram-preserves x f nf = preserves f nf (x .snd) , λ p → p

-- The concrete event is always enabled, so termination soundness holds
-- vacuously. Its abstract effect is always the identity.
open import Towers.Ambiguity using (Effects; _∙ₑ_)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Bool using (true≢false)
open import Cubical.Categories.Functor.Base using (Functor)

event : Progress Effects ℓ-zero
event .Progress.isProgress f = f ≡ false
event .Progress.idIsNotProgress = true≢false
event .Progress.transˡ true g p = p
event .Progress.transˡ false g p = refl
event .Progress.transʳ f g p = cong (λ a → a ∙ₑ g) p

spin : Impl.Implementation {ℓP = ℓ-zero} {ℓP' = ℓ-zero} {ℓP'' = ℓ-zero}
  Bottom Effects
spin .Impl.Implementation.isObservable _ = Unit
spin .Impl.Implementation.isSimpleA-hom _ = Unit
spin .Impl.Implementation.isSimpleC-hom _ = Unit
spin .Impl.Implementation.Φ .Functor.F-ob _ = false
spin .Impl.Implementation.Φ .Functor.F-hom _ x = x
spin .Impl.Implementation.Φ .Functor.F-id = refl
spin .Impl.Implementation.Φ .Functor.F-seq _ _ = refl

module Spin = Dynamics spin strict event

terminationSound : Spin.IsTerminationSound
terminationSound x f stop = Cubical.Data.Empty.rec (stop (tt , false , refl))

noProgress : Spin.IsDeadEndFree → ⊥
noProgress free = free (tt , tt) (true , (λ ()) , (λ x → x) , tt) true
  .snd .snd .snd .snd

open import Towers.Runs using (module Runs)

-- The tree containing every transition can always take another event.
notLive : Runs.IsLive spin Spin.AA.isProgress Spin.CC.isProgress → ⊥
notLive live = live (tt , tt) (λ _ → Unit) tt
  (λ _ _ → tt , false , refl , tt) (λ _ _ _ → tt) .snd .snd .snd .snd
