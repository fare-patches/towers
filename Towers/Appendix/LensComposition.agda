{-
  Batching requests survives straight composition. In particular,
  we can first give each layer its own memory of slack and then
  compose the two enriched bridges. Each layer keeps its own budget.

  The upper layer chooses the same run either way. That fixes the
  entire request seen by the lower layer, which therefore also
  chooses the same run. We assume that equality of abstract and
  intermediate states carries no information.

  This theorem concerns repeated edits. A skew stack also supports
  crossing in the other direction, with separate observation points.
-}
module Towers.Appendix.LensComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Instances.PathPullback using (module PathPullback)
open import Towers.Straight.Base
open import Towers.Straight.Realizability using (StrongRealizabilityForAllTransitions)
open import Towers.Appendix.DeltaLens
open import Towers.Appendix.LensLaws

module _ {ℓ} {A M C : Computation {ℓ}} (U : Bridge A M) (L : Bridge M C)
         (setA : isSet (Category.ob A)) (setM : isSet (Category.ob M))
         (hi : DeltaLens U) (lo : DeltaLens L) where
  private
    module U = Bridge U
    module L = Bridge L
    module H = Laws.Selected U hi
    module D = Laws.Selected L lo
    module K = Bridge (U I⋆ L)
    module P = PathPullback U.concreteLeg L.abstractLeg

    -- Read a composite run in each of the two bridges.
    above : ∀ {x} → Run K.B x → Run U.B (x .fst .fst)
    above (y , h) = y .fst .fst , h .fst .fst

    below : ∀ {x} → Run K.B x → Run L.B (x .fst .snd)
    below (y , h) = y .fst .snd , h .fst .snd

    -- The equality at departure aligns the two intermediate accounts.
    feed : (x : K.B.ob) → Run U.B (x .fst .fst) →
      Run M (L.abstractState (x .fst .snd))
    feed x (y , h) = subst (Run M) (x .snd) (U.concreteState y , U.concreteTransition h)

    match : (x : K.B.ob) (u : Run K.B x) →
      feed x (above u) ≡ Laws.request L (below u)
    match x (y , h) = fromPathP {A = λ i → Run M (x .snd i)}
      (λ i → y .snd i , h .snd i)

    pick : StrongRealizabilityForAllTransitions (U I⋆ L)
    pick x {a} f _ =
      let u , h , _ , eq = DeltaLens.realize hi (x .fst .fst) f tt*
          m = feed x (u , h)
          v , k = D.answer (x .fst .snd) m
          align = toPathP {A = λ i → Run M (x .snd i)}
            {x = U.concreteState u , U.concreteTransition h}
            {y = Laws.request L (v , k)} (sym (D.correct (x .fst .snd) m))
      in ((u , v) , λ i → align i .fst) , ((h , k) , λ i → align i .snd) , tt* , eq

    allowed : (x : K.B.ob) → Run K.B x → Type ℓ
    allowed x u = H.Picks (above u) × D.Picks (below u)

    -- Agreement on the upper run fixes the intermediate request and
    -- hence the lower run. The matching paths are then immaterial.
    unique : (x : K.B.ob) (u v : Run K.B x) → allowed x u → allowed x v →
      Laws.request (U I⋆ L) u ≡ Laws.request (U I⋆ L) v → u ≡ v
    unique x u v (hu , du) (hv , dv) e i =
      y i , ((p i .snd , q i .snd) , squares i)
      where
      p : above u ≡ above v
      p = sym hu ∙ cong (H.answer _) e ∙ hv
      q : below u ≡ below v
      q = sym du ∙ cong (D.answer _) (sym (match x u) ∙ cong (feed x) p ∙ match x v) ∙ dv
      y : u .fst ≡ v .fst
      y = Σ≡Prop (λ _ → setM _ _) (λ j → p j .fst , q j .fst)
      squares : PathP (λ j → PathP (λ k → M [ x .snd k , y j .snd k ])
        (U.concreteTransition (p j .snd)) (L.abstractTransition (q j .snd)))
        (u .snd .snd) (v .snd .snd)
      squares = isProp→PathP (λ j → P.isPropHomPath x (y j) (p j .snd , q j .snd)) _ _

  -- Exact choices in both layers compose without an extra compatibility test.
  deltaLensCompose : DeltaLens (U I⋆ L)
  deltaLensCompose = Laws.fromRuns (U I⋆ L) pick allowed
    (λ x f → H.picks _ f , D.picks _ (feed x (H.answer _ f)))
    (λ x → H.picksId _ , D.picksId _)
    (λ h k a b → H.closed setA (h .fst .fst) (k .fst .fst) (a .fst) (b .fst) ,
                 D.closed setM (h .fst .snd) (k .fst .snd) (a .snd) (b .snd))
    unique
