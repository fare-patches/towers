{-
  What can we conclude when the concrete computation stops?
  Three examples separate termination soundness from dead-end
  freedom, liveness and the ability to translate transitions
  between represented states.

  First the concrete computation stops where we cannot observe
  it, although no abstract progress was required. Then a machine
  can keep ticking forever without advancing the abstract state.
  Its termination guarantee is vacuous because it never stops.

  Finally a machine represents only an unset flag. Every transition
  between represented states translates exactly in both directions,
  yet the abstract computation can set the flag and the machine
  cannot. The adjunction in Skew.AlignedAdjunction relates fixed
  endpoints. It cannot supply the missing destination.
-}
module Towers.Counterexamples.TerminationSoundness where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Sigma
open import Towers.Counterexamples.Fixtures.Return
open import Towers.Implementation
import Cubical.Categories.Span as S
open import Towers.Progress

private
  -- The abstract computation never makes progress. The only concrete
  -- step reaches an invisible terminal state. Dead-end freedom is vacuous.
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

  module Composite = Dynamics (upper I⋆ lower) abstractMotion strict

-- The premise asks for abstract progress. abstractMotion makes
-- that premise impossible, regardless of what happens below.
deadEndFree : Composite.DeadEndFreedom
deadEndFree _ (_ , _ , ())

-- Termination soundness would have to supply an observation of
-- the final concrete state true, which the composite lacks.
unobservableStop : Composite.TerminationSoundness → ⊥
unobservableStop sound = invisible (sound start {true} (λ _ → tt)
  (λ { (_ , _ , (n , _)) → n tt }) .fst)

-- The concrete event is always enabled, so termination soundness holds
-- vacuously. Its abstract effect is always the identity.
open import Towers.Counterexamples.Fixtures.Effects using (Effects)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Bool using (true≢false)
open import Cubical.Categories.Functor.Base using (Functor; 𝟙⟨_⟩)
open import Cubical.Categories.Category using (Category)

private
  -- No factorization of the identity contains the idempotent event.
  event : Progress Effects ℓ-zero
  event = atomicProgress Effects (λ f → f ≡ false) exclude 0
    where
    exclude : ∀ {x} →
      ContainsAtLeast Effects (λ f → f ≡ false) 1
        (Category.id Effects {x}) → ⊥
    exclude (_ , _ , false , _ , _ , _ , _ , p) = true≢false (sym p)
    exclude (_ , _ , true , false , _ , _ , _ , p) = true≢false (sym p)
    exclude (_ , _ , true , true , _ , _ , p , _) = true≢false p

  tick : Progress.isProgress event {tt} {tt} false
  tick = containsStep Effects (λ f → f ≡ false) {tt} {tt} false refl

  spin : Implementation Bottom Effects
  spin .S.Span.apex = Effects
  spin .S.Span.right = 𝟙⟨ Effects ⟩
  spin .S.Span.left .Functor.F-ob _ = false
  spin .S.Span.left .Functor.F-hom _ x = x
  spin .S.Span.left .Functor.F-id = refl
  spin .S.Span.left .Functor.F-seq _ _ = refl

  module Spin = Dynamics spin strict event

terminationSound : Spin.TerminationSoundness
terminationSound x f stop = Cubical.Data.Empty.rec (stop (tt , false , tick))

spinViolatesDeadEndFreedom : Spin.DeadEndFreedom → ⊥
spinViolatesDeadEndFreedom free
  with free tt (true , (λ ()) , (λ x → x) , tt) true
... | _ , _ , _ , _ , _ , _ , impossible = impossible

open import Towers.Liveness.Base using (Liveness)

-- The family containing every transition can always take another event.
spinIsNotLive : Liveness spin strict event → ⊥
spinIsNotLive live with live ((tt , tt) , true) (λ _ → Unit) tt
                     (λ _ _ → tt , false , tick , tt)
... | _ , _ , _ , _ , progress = progress

open import Cubical.Categories.Instances.FullSubcategory
  using (FullSubcategory; FullInclusion)
open import Cubical.Categories.NaturalTransformation.Base using (idTrans)
open import Cubical.Foundations.Equiv using (idEquiv)
open import Towers.Soundness.Base using (isSound)
open import Towers.Skew.Base using (aligned)
open import Towers.Skew.ExactSwitching using (identityLag)
open import Towers.Skew.RoundtripRecovery using (AdjunctionUpToSimple)
open import Towers.Skew.AlignedAdjunction using (alignedAdjunction)

-- Only false is represented. All effects between represented states
-- translate exactly, but the abstract step to true has nowhere to go.
private
  stopped = FullSubcategory Bottom Visible

  stuck : Implementation Bottom stopped
  stuck = S.span stopped (FullInclusion _ _) (𝟙⟨ stopped ⟩)

stuckSound : isSound stuck
stuckSound .fst _ _ = idEquiv _ .snd
stuckSound .snd _ _ = idEquiv _ .snd

stuckAdjunction : AdjunctionUpToSimple (aligned stuck)
  (identityLag Bottom) (λ {x} {y} → identityLag stopped {x} {y})
  (𝟙⟨ stopped ⟩) (idTrans (𝟙⟨ stopped ⟩))
stuckAdjunction = alignedAdjunction stuck (stuckSound .snd)
  (𝟙⟨ stopped ⟩) (idTrans (𝟙⟨ stopped ⟩))
  (λ _ _ → idEquiv _ .snd) _ _ (λ _ → refl , refl) (λ _ → refl , refl)

-- At false the concrete computation has nowhere to go. The
-- abstract computation can still set the flag, so its only
-- possible interpretation cannot be terminal.
stuckStopsTooSoon : (D : Progress stopped ℓ-zero) →
  Dynamics.TerminationSoundness stuck strict D → ⊥
stuckStopsTooSoon D sound
  with sound (false , tt) (Category.id stopped) terminal
  where
  terminal : ComputationDynamics.Terminal stopped D (false , tt)
  terminal ((true , ()) , f , p)
  terminal ((false , tt) , f , p) = Progress.idIsNotProgress D
    {false , tt} (subst (Progress.isProgress D {false , tt} {false , tt})
      (funExt (λ ())) p)
... | ((false , tt) , _) , stop = stop (true , (λ ()) , (λ x → x) , tt)
