{-
  The abstract state carries a flag that can be set but never cleared.
  The concrete computation omits the flag. Both distinguish an event
  from doing nothing, even when the endpoints agree.
-}
module Towers.Examples.Adjunction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functors.Constant
open import Cubical.Categories.NaturalTransformation.Base
open import Towers.Implementation
open import Towers.Skew.Graphs
open import Towers.Skew.Realization
open import Towers.Test
open import Towers.Skew.Counit
open import Towers.Skew.Transposition
open import Towers.Counterexamples.Fixtures.Return using (Bottom)
open import Towers.Counterexamples.Fixtures.Effects using (Effects; Silent)

open TransitionRealization

-- Observation reports a set flag. Realization forgets the flag but
-- retains a separate event. Returning may set the flag, never the event.
private
  A = Bottom ×C Effects
  report = Constant Effects Bottom true ,F 𝟙⟨ Effects ⟩
  erase = Snd Bottom Effects
  layer = graphs report erase
  finish = report ∘F erase

  setFlag : NatTrans (𝟙⟨ A ⟩) finish
  setFlag .NatTrans.N-ob _ = (λ _ → tt) , true
  setFlag .NatTrans.N-hom f =
    ΣPathP (refl , Category.⋆IdR Effects (f .snd))

  simple : Test A
  simple f = f .snd ≡ true

  idle : Test Effects
  idle f = f ≡ true

open AdjunctionUpToSimple

delayed : AdjunctionUpToSimple layer simple idle finish setFlag
delayed .down .realizeTransition _ _ h = h .snd
delayed .down .before _ _ _ = refl
delayed .down .after _ _ _ = refl
delayed .up .realizeTransition _ _ f = (λ _ → tt) , f
delayed .up .before _ _ _ = refl
delayed .up .after _ _ _ = refl
delayed .abstractSimple _ = refl
delayed .concreteSimple _ = refl
delayed .abstractRoundTrip _ _ h =
  ΣPathP (refl , sym (Category.⋆IdR Effects (h .snd)))
delayed .concreteRoundTrip _ _ f = sym (Category.⋆IdR Effects f)

-- From true there is no transition to false, even for a silent effect.
noExactInterpretation : TransitionInterpretation layer (𝟙⟨ A ⟩) → ⊥
noExactInterpretation up =
  (up .realizeTransition tt (false , tt) true) .fst tt

-- A counit still exists. Realizing an event preserves it.
eventSurvives :
  toCounit layer (delayed .down) ⟦ (tt , (true , tt)) ,
    ((λ x → x) , false) ⟧ ≡ false
eventSurvives = refl

-- A Baumann-style unit would also have to supply a transition from
-- some reported meaning to the unset state. No observation can do so.
noUnitEndpoint : (c : Category.ob Effects) →
  A [ report ⟅ c ⟆ , (false , tt) ] → ⊥
noUnitEndpoint c h = h .fst tt

-- The realization span is unsound. Its concrete leg identifies the event
-- with the identity, violating faithfulness. A normalized
-- counit exists, but no silent advance can restore the lost distinction.
private
  lossy = graphs (Constant Silent Effects tt) (Constant Effects Silent tt)

  eraseEvent : TransitionRealization lossy
  eraseEvent .realizeTransition _ _ _ = tt
  eraseEvent .before _ _ _ = refl
  eraseEvent .after _ _ _ = refl

lossyCounit : NormalizedCounit lossy
lossyCounit = toCounit lossy eraseEvent

noSilentRoundTrip :
  (T : Functor Effects Effects) (δ : NatTrans (𝟙⟨ Effects ⟩) T) →
  AdjunctionUpToSimple lossy idle (λ _ → Unit) T δ → ⊥
noSilentRoundTrip T δ e =
  true≢false (sym (e .abstractSimple tt) ∙
    sym (e .abstractRoundTrip tt tt true) ∙ e .abstractRoundTrip tt tt false)
