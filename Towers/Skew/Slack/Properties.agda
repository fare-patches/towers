{-
  We add zero slack to a crossing or forget slack already there.
  This lets us use an ordinary crossing wherever slack is allowed.
  Going back, we recover the original crossing but may lose the
  state from which we started or at which we stopped.

  Suppose a debugger can read a variable just after a store.
  The input slack records how to get there from the interruption
  point. Forget it and we still have the observation, but we
  lose the record of where we interrupted the computation.

  Slack.Span defines withSlack by composing with the identity
  before the crossing and withOutputSlack by composing with it
  afterwards. Inserting either identity layer preserves both
  states if its budget allows doing nothing. On removal, the
  stored slack relates the old and new states on the affected side.

  Fix a transition between the original crossings. For withSlack,
  if the final crossing has zero slack, prepend the initial slack
  to the transition at home. For withOutputSlack, if the initial
  crossing has zero slack, append the final slack to the transition
  away. Each gives the unique extension to the specified crossings.

  Why isn't the identity neutral here? The very same freedom to
  stop before a safe point that makes withSlack useful also prevents
  us from simply erasing an identity layer. Inserting zero slack
  and then forgetting it recovers the crossing. Forgetting slack
  and then inserting an empty one need not recover the starting
  state (or, for withOutputSlack, the final state).

  These comparisons with the identity are called unitors. Insertion
  gives a map of spans on either side. On the categories of witnesses,
  removal is left adjoint to insertion on the left and right adjoint
  on the right. The slack transitions form natural transformations.

  In Szlachanyi2012, Definition 2.1, one map inserts and the other
  removes. Baumann2025, §2.5, allows slack on removal via lax maps
  of spans. Here the slack must also pass a test.
  See Counterexamples.IdentityLayer for a case
  where strict removal fails.
-}
module Towers.Skew.Slack.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Adjoint using (module NaturalBijection)
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Span.Map using (SpanMap)
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Slack.Span using (withSlack; withOutputSlack; alreadySafe)

open Functor
open NatTrans
open SpanMap
open NaturalBijection
open _⊣_
open Iso

module _ {ℓ} {Home Away : Computation {ℓ}} (I : Implementation Home Away) where
  private
    open View I
    module Home = Category Home
    module Away = Category Away

  -- Pair x with its home state and an empty prefix.
  insertLeft : (P : Test Home) → (∀ {x} → P (Home.id {x})) →
    SpanMap I (withSlack I P)
  insertLeft P ids .map .F-ob = alreadySafe I P ids
  insertLeft P ids .map .F-hom f =
    (homeTransition f , f) , Home.⋆IdL _ ∙ sym (Home.⋆IdR _)
  insertLeft P ids .map .F-id = ΣPathP
    (ΣPathP (homeLeg .F-id , refl) , isProp→PathP (λ _ → Home.isSetHom _ _) _ _)
  insertLeft P ids .map .F-seq f g = ΣPathP
    (ΣPathP (homeLeg .F-seq f g , refl) , isProp→PathP (λ _ → Home.isSetHom _ _) _ _)
  insertLeft P ids .leg₁ = Functor≡ (λ _ → refl) (λ _ → refl)
  insertLeft P ids .leg₂ = Functor≡ (λ _ → refl) (λ _ → refl)

  module _ (P : Test Home) where
    private module L = View (withSlack I P)

    -- z packages ((a , x) , d) with evidence that P allows d.
    -- Keep x. The home state moves from a to homeState x along d.
    removeLeft : Functor L.W W
    removeLeft .F-ob z = z .fst .fst .snd
    removeLeft .F-hom f = f .fst .snd
    removeLeft .F-id = refl
    removeLeft .F-seq _ _ = refl

    -- The slack is already in z. The commuting square already in f
    -- gives naturality, with the equality read in reverse.
    leftSlack : NatTrans L.homeLeg (homeLeg ∘F removeLeft)
    leftSlack .N-ob z = z .fst .snd
    leftSlack .N-hom f = sym (f .snd)

    leftSlackSimple : ∀ z → P (leftSlack ⟦ z ⟧)
    leftSlackSimple z = z .snd

    -- Start at z and finish with zero slack. Given the original
    -- transition g, the home computation must first take the slack
    -- stored in z and then the home transition of g.
    leftAdjunction : (ids : ∀ {x} → P (Home.id {x})) →
      removeLeft ⊣ (insertLeft P ids .map)
    leftAdjunction _ .adjIso {c = z} .fun g =
      ((leftSlack ⟦ z ⟧ Home.⋆ homeTransition g) , g) , sym (Home.⋆IdR _)
    leftAdjunction _ .adjIso .inv f = f .fst .snd
    leftAdjunction _ .adjIso .sec ((u , g) , p) =
      ΣPathP (ΣPathP (p ∙ Home.⋆IdR u , refl) ,
        isProp→PathP (λ _ → Home.isSetHom _ _) _ _)
    leftAdjunction _ .adjIso .ret _ = refl
    leftAdjunction _ .adjNatInD {c = z} f k =
      ΣPathP (ΣPathP (cong (Home._⋆_ (leftSlack ⟦ z ⟧)) (F-seq homeLeg f k) ∙
        sym (Home.⋆Assoc _ _ _) , refl) ,
        isProp→PathP (λ _ → Home.isSetHom _ _) _ _)
    leftAdjunction _ .adjNatInC _ _ = refl

  -- Pair x with its away state and an empty suffix.
  insertRight : (S : Test Away) → (∀ {x} → S (Away.id {x})) →
    SpanMap I (withOutputSlack I S)
  insertRight S ids .map .F-ob x = (((x , awayState x) , Away.id) , ids)
  insertRight S ids .map .F-hom f =
    (f , awayTransition f) , Away.⋆IdL _ ∙ sym (Away.⋆IdR _)
  insertRight S ids .map .F-id = ΣPathP
    (ΣPathP (refl , awayLeg .F-id) , isProp→PathP (λ _ → Away.isSetHom _ _) _ _)
  insertRight S ids .map .F-seq f g = ΣPathP
    (ΣPathP (refl , awayLeg .F-seq f g) , isProp→PathP (λ _ → Away.isSetHom _ _) _ _)
  insertRight S ids .leg₁ = Functor≡ (λ _ → refl) (λ _ → refl)
  insertRight S ids .leg₂ = Functor≡ (λ _ → refl) (λ _ → refl)

  module _ (S : Test Away) where
    private module R = View (withOutputSlack I S)

    -- Here z packages ((x , c) , d) with evidence that S allows d.
    -- Keep x. Now d goes from awayState x to c.
    removeRight : Functor R.W W
    removeRight .F-ob z = z .fst .fst .fst
    removeRight .F-hom f = f .fst .fst
    removeRight .F-id = refl
    removeRight .F-seq _ _ = refl

    rightSlack : NatTrans (awayLeg ∘F removeRight) R.awayLeg
    rightSlack .N-ob z = z .fst .snd
    rightSlack .N-hom f = sym (f .snd)

    rightSlackSimple : ∀ z → S (rightSlack ⟦ z ⟧)
    rightSlackSimple z = z .snd

    -- Start with zero slack and finish at z. Given the original
    -- transition g, the away computation must first take the away
    -- transition of g and then the slack stored in z.
    rightAdjunction : (ids : ∀ {x} → S (Away.id {x})) →
      (insertRight S ids .map) ⊣ removeRight
    rightAdjunction _ .adjIso .fun f = f .fst .fst
    rightAdjunction _ .adjIso {d = z} .inv g =
      (g , (awayTransition g Away.⋆ rightSlack ⟦ z ⟧)) , Away.⋆IdL _
    rightAdjunction _ .adjIso .sec _ = refl
    rightAdjunction _ .adjIso .ret ((g , v) , p) =
      ΣPathP (ΣPathP (refl , sym p ∙ Away.⋆IdL v) ,
        isProp→PathP (λ _ → Away.isSetHom _ _) _ _)
    rightAdjunction _ .adjNatInD _ _ = refl
    rightAdjunction _ .adjNatInC {d = z} g h =
      ΣPathP (ΣPathP (refl ,
        cong (λ f → f Away.⋆ rightSlack ⟦ z ⟧) (F-seq awayLeg h g) ∙
        Away.⋆Assoc _ _ _) , isProp→PathP (λ _ → Away.isSetHom _ _) _ _)
