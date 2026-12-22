{-
  A round trip can change the state and still account for every
  event. We exhibit a translation that does this, contrast it with
  one that loses an event, and check that the first kind of recovery
  can survive composition.

  Experimental. The computational motivation remains insufficient.
  Open question. Can a bisimulation ignore the flag update while still
  requiring the other computation to match each event?

  A machine need not store a flag if the debugger always reports
  it as set. An independent event still matters. We allow setting
  the flag on return, but the return itself may never add that event.

  The first example gives an adjunction up to a simple advance.
  The second can realize transitions but cannot recover the erased
  event by a silent advance. The last two constructions exercise
  Experiments.Adjunction.AdjunctionComposition and Experiments.Adjunction.InterpretationViaObservation respectively.
-}
module Towers.Experiments.Adjunction.Examples where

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
open import Towers.Experiments.Independent.Pair
open import Towers.Experiments.Adjunction.Functors
open import Towers.Experiments.Adjunction.Excursion
open import Towers.Test
open import Towers.Experiments.Adjunction.Excursion.Properties
open import Towers.Experiments.Adjunction.Base
open import Towers.Counterexamples.Fixtures.Return using (Bottom)
open import Towers.Counterexamples.Fixtures.Events using (Events; Silent)

open Excursion

-- Observation reports a set flag. Realization forgets the flag but
-- retains a separate event. Returning may set the flag, never the event.
private
  A = Bottom ×C Events
  report = Constant Events Bottom true ,F 𝟙⟨ Events ⟩
  erase = Snd Bottom Events
  layer = fromFunctors report erase
  finish = report ∘F erase

  setFlag : NatTrans (𝟙⟨ A ⟩) finish
  setFlag .NatTrans.N-ob _ = (λ _ → tt) , true
  setFlag .NatTrans.N-hom f =
    ΣPathP (refl , Category.⋆IdR Events (f .snd))

  simple : Test A
  simple f = f .snd ≡ true

  idle : Test Events
  idle f = f ≡ true

open AdjunctionUpToSimple

-- down keeps the event component of h. up supplies the flag
-- transition and keeps the same event f. finish sets the flag,
-- so both translations agree on what the return may add.
delayed : AdjunctionUpToSimple layer simple idle finish setFlag
delayed .down .takeHome _ _ h = h .snd
delayed .down .before _ _ _ = refl
delayed .down .after _ _ _ = refl
delayed .up .takeHome _ _ f = (λ _ → tt) , f
delayed .up .before _ _ _ = refl
delayed .up .after _ _ _ = refl
delayed .abstractSimple _ = refl
delayed .concreteSimple _ = refl
delayed .abstractRoundtrip _ _ h =
  ΣPathP (refl , sym (Category.⋆IdR Events (h .snd)))
delayed .concreteRoundtrip _ _ f = sym (Category.⋆IdR Events f)

-- From true there is no transition to false, even silently.
noExactInterpretation : TransitionInterpretation layer (𝟙⟨ A ⟩) → ⊥
noExactInterpretation up =
  (up .takeHome tt (false , tt) true) .fst tt

-- The component at this request preserves the event.
eventSurvives :
  toNaturalTransformation (reverseSkew layer) (delayed .down) ⟦ (tt , (true , tt)) ,
    ((λ x → x) , false) ⟧ ≡ false
eventSurvives = refl

-- A unit as in Baumann2025 would need a transition from
-- some reported meaning to the unset state. No observation can do so.
noReportReachesUnset : (c : Category.ob Events) →
  A [ report ⟅ c ⟆ , (false , tt) ] → ⊥
noReportReachesUnset c h = h .fst tt

-- The concrete leg of realization identifies the event
-- with the identity, violating faithfulness. The excursion still translates transitions,
-- but no silent advance can restore the lost distinction.
private
  lossy = fromFunctors (Constant Silent Events tt) (Constant Events Silent tt)

  eraseEvent : ExcursionThroughAbstract lossy
  eraseEvent .takeHome _ _ _ = tt
  eraseEvent .before _ _ _ = refl
  eraseEvent .after _ _ _ = refl

lossyTransformation : ExcursionNaturalTransformation (reverseSkew lossy)
lossyTransformation = toNaturalTransformation (reverseSkew lossy) eraseEvent

-- Both silence and the event become the only concrete transition.
-- Even an arbitrary function back would have to give that one input
-- two different answers. One recovery law alone detects the loss.
noSilentReturn : (there : Events [ tt , tt ] → Silent [ tt , tt ])
  (back : Silent [ tt , tt ] → Events [ tt , tt ])
  (advance : Events [ tt , tt ]) → idle {tt} {tt} advance →
  Roundtrip Events Silent {tt} {tt} {tt} {tt} {tt} there back advance → ⊥
noSilentReturn there back advance silent recover =
  true≢false (sym silent ∙ sym (recover true) ∙ recover false)

noSilentRoundtrip :
  (T : Functor Events Events) (δ : NatTrans (𝟙⟨ Events ⟩) T) →
  AdjunctionUpToSimple lossy idle (λ _ → Unit) T δ → ⊥
noSilentRoundtrip T δ e =
  noSilentReturn (e .down .takeHome tt tt) (interpretTransition e tt tt)
    (δ ⟦ tt ⟧) (e .abstractSimple tt) (e .abstractRoundtrip tt tt)

open import Cubical.Foundations.Equiv using (idEquiv; isEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Categories.Span.Base using (span)
open import Towers.Experiments.Adjunction.Budget
open import Towers.Experiments.Adjunction.AlignedAdjunction
open import Towers.Experiments.Adjunction.AdjunctionComposition

-- The upper layer represents only set flags. The lower identity
-- layer may set the flag on return. Neither slack transition may consume the event.
private
  atSet = span Events (𝟙⟨ Events ⟩) report
  top = aligned atSet
  bottom = aligned (idImpl A)
  hi = alignedAdjunction atSet
    (λ _ _ → isoToIsEquiv (iso (Functor.F-hom report) snd
      (λ _ → refl) (λ _ → refl)))
    (𝟙⟨ Events ⟩) (idTrans (𝟙⟨ Events ⟩)) (λ _ _ → idEquiv _ .snd)
    idle simple (λ _ → refl) (λ _ → refl)
  lo = alignedAdjunction (idImpl A) (λ _ _ → idEquiv _ .snd)
    finish setFlag (λ _ _ → idEquiv _ .snd) simple simple
    (λ _ → refl) (λ _ → refl)

  module B = Budgeted top bottom simple simple
  module K = StackAdjunctions top bottom simple simple hi lo
  open K.AdvanceSlack

  advanceSlack : K.AdvanceSlack
  advanceSlack .next r = Functor.F-hom finish (r .fst .snd)
  advanceSlack .admitted r = r .snd
  advanceSlack .square r = NatTrans.N-hom setFlag (r .fst .snd)
  advanceSlack .natural g = cong (Functor.F-hom finish) (g .snd)

  -- Once the destination flag is set, only the event distinguishes
  -- transitions. Removing the two silent slack transitions leaves precisely that event.
  uniqueFactorization : ∀ o r → isEquiv (K.wrap o r)
  uniqueFactorization o r = isoToIsEquiv
    (iso (K.wrap o r) (λ f → (λ _ → tt) , f .snd)
    (λ f → ΣPathP (refl , clean (f .snd)))
    (λ k → ΣPathP (refl , clean (k .snd))))
    where
    clean : ∀ b → (K.wrap o r ((λ _ → tt) , b)) .snd ≡ b
    clean b =
      let _⋆_ = Category._⋆_ Events
      in cong₂ (λ s t → ((s ⋆ b) ⋆ t) ⋆ true) (o .snd) (r .snd) ∙
         Category.⋆IdR Events (b ⋆ true) ∙ Category.⋆IdR Events b

stacked : AdjunctionUpToSimple B.composite idle simple
  (K.shift advanceSlack) (K.advance advanceSlack)
stacked = K.adjunctionCompose advanceSlack uniqueFactorization

-- Observe by setting the flag. A concrete event still comes back as
-- an event, even though the incoming flag change cannot be undone.
observedEvent :
  interpretTransition stacked
    ((((false , tt) , tt) , ((λ _ → tt) , true)) , refl)
    (((tt , (true , tt)) , ((λ _ → tt) , true)) , refl)
    ((λ _ → tt) , false) ≡ false
observedEvent = refl

open import Towers.Experiments.Adjunction.InterpretationViaObservation

-- Realization keeps the flag, observation reports it set. Each
-- interpretation is sound on its own. The delay actually sets the
-- concrete flag, reconciling their meanings without erasing the event.
private
  safePointLayer = fromFunctors finish (𝟙⟨ A ⟩)

-- Here the machine actually stores the flag. To interpret a
-- transition, first set it at the destination. At that safe point
-- we can observe the required meaning without further change.
safePointAdjunction : AdjunctionUpToSimple safePointLayer simple simple
  finish setFlag
safePointAdjunction .down .takeHome o r h =
  setFlag ⟦ o ⟧ ⋆⟨ A ⟩ h
safePointAdjunction .down .before {o} {o′} f r h =
  sym (Category.⋆Assoc A (setFlag ⟦ o ⟧) (Functor.F-hom finish f) h) ∙
  cong (λ k → k ⋆⟨ A ⟩ h) (sym (NatTrans.N-hom setFlag f)) ∙
  Category.⋆Assoc A f (setFlag ⟦ o′ ⟧) h
safePointAdjunction .down .after o g h =
  sym (Category.⋆Assoc A (setFlag ⟦ o ⟧) h g)
safePointAdjunction .up =
  interpretViaObservation safePointLayer (λ _ _ → idEquiv _ .snd)
    finish finish
    (record { N-ob = NatTrans.N-ob setFlag
            ; N-hom = NatTrans.N-hom setFlag })
    (record { N-ob = NatTrans.N-ob (idTrans finish)
            ; N-hom = NatTrans.N-hom (idTrans finish) })
safePointAdjunction .abstractSimple _ = refl
safePointAdjunction .concreteSimple _ = refl
safePointAdjunction .abstractRoundtrip _ _ h =
  ΣPathP (refl , Category.⋆IdR Events _)
safePointAdjunction .concreteRoundtrip _ _ f =
  ΣPathP (refl , Category.⋆IdR Events _)
