{-
  We add an empty lag to a crossing or forget a lag already there.
  This lets us use an ordinary crossing wherever a lag is allowed.
  Going back, we recover the original crossing but may lose the
  state from which we started or at which we stopped.

  Suppose a debugger can read a variable just after a store.
  An input lag records how to get there from the interruption
  point. Forget it and we still have the observation, but we
  lose the record of where we interrupted the computation.

  Lagging.Span defines withLag by composing with the identity
  before the crossing and withOutputLag by composing with it
  afterwards. Inserting either identity layer preserves both
  states if its budget allows doing nothing. On removal, the
  stored lag relates the old and new states on the affected side.

  Fix a transition between the original crossings. For withLag,
  if the final crossing has empty lag, prepend the initial lag
  to the transition at home. For withOutputLag, if the initial
  crossing has empty lag, append the final lag to the transition
  away. Each gives the unique extension to the specified crossings.

  Why isn't the identity neutral here? The very same freedom to
  stop before a safe point that makes withLag useful also prevents
  us from simply erasing an identity layer. Inserting an empty lag
  and then forgetting it recovers the crossing. Forgetting a lag
  and then inserting an empty one need not recover the starting
  state (or, for withOutputLag, the final state).

  These comparisons with the identity are called unitors. Insertion
  gives a map of spans on either side. On the categories of witnesses,
  removal is left adjoint to insertion on the left and right adjoint
  on the right. The lags form natural transformations.

  In Szlachanyi2012, Definition 2.1, one map inserts and the other
  removes. Baumann2025, §2.5, allows a lag on removal via lax maps
  of spans. Here the lag must also pass a test.
  See Counterexamples.IdentityLayer for a case
  where strict removal fails.
-}
module Towers.Skew.Lagging.Properties where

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
open import Towers.Skew.Lagging.Span using (withLag; withOutputLag; alreadySafe)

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
    SpanMap I (withLag I P)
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
    private module L = View (withLag I P)

    -- z packages ((a , x) , d) with evidence that P allows d.
    -- Keep x. The home state moves from a to homeState x along d.
    removeLeft : Functor L.W W
    removeLeft .F-ob z = z .fst .fst .snd
    removeLeft .F-hom f = f .fst .snd
    removeLeft .F-id = refl
    removeLeft .F-seq _ _ = refl

    -- The lag is already in z. The commuting square already in f
    -- gives naturality, with the equality read in reverse.
    leftLag : NatTrans L.homeLeg (homeLeg ∘F removeLeft)
    leftLag .N-ob z = z .fst .snd
    leftLag .N-hom f = sym (f .snd)

    leftLagSimple : ∀ z → P (leftLag ⟦ z ⟧)
    leftLagSimple z = z .snd

    -- Start at z and finish with an empty lag. Given the original
    -- transition g, the home computation must first take the lag
    -- stored in z and then the home transition of g.
    leftAdjunction : (ids : ∀ {x} → P (Home.id {x})) →
      removeLeft ⊣ (insertLeft P ids .map)
    leftAdjunction _ .adjIso {c = z} .fun g =
      ((leftLag ⟦ z ⟧ Home.⋆ homeTransition g) , g) , sym (Home.⋆IdR _)
    leftAdjunction _ .adjIso .inv f = f .fst .snd
    leftAdjunction _ .adjIso .sec ((u , g) , p) =
      ΣPathP (ΣPathP (p ∙ Home.⋆IdR u , refl) ,
        isProp→PathP (λ _ → Home.isSetHom _ _) _ _)
    leftAdjunction _ .adjIso .ret _ = refl
    leftAdjunction _ .adjNatInD {c = z} f k =
      ΣPathP (ΣPathP (cong (Home._⋆_ (leftLag ⟦ z ⟧)) (F-seq homeLeg f k) ∙
        sym (Home.⋆Assoc _ _ _) , refl) ,
        isProp→PathP (λ _ → Home.isSetHom _ _) _ _)
    leftAdjunction _ .adjNatInC _ _ = refl

  -- Pair x with its away state and an empty suffix.
  insertRight : (S : Test Away) → (∀ {x} → S (Away.id {x})) →
    SpanMap I (withOutputLag I S)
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
    private module R = View (withOutputLag I S)

    -- Here z packages ((x , c) , d) with evidence that S allows d.
    -- Keep x. Now d goes from awayState x to c.
    removeRight : Functor R.W W
    removeRight .F-ob z = z .fst .fst .fst
    removeRight .F-hom f = f .fst .fst
    removeRight .F-id = refl
    removeRight .F-seq _ _ = refl

    rightLag : NatTrans (awayLeg ∘F removeRight) R.awayLeg
    rightLag .N-ob z = z .fst .snd
    rightLag .N-hom f = sym (f .snd)

    rightLagSimple : ∀ z → S (rightLag ⟦ z ⟧)
    rightLagSimple z = z .snd

    -- Start with an empty lag and finish at z. Given the original
    -- transition g, the away computation must first take the away
    -- transition of g and then the lag stored in z.
    rightAdjunction : (ids : ∀ {x} → S (Away.id {x})) →
      (insertRight S ids .map) ⊣ removeRight
    rightAdjunction _ .adjIso .fun f = f .fst .fst
    rightAdjunction _ .adjIso {d = z} .inv g =
      (g , (awayTransition g Away.⋆ rightLag ⟦ z ⟧)) , Away.⋆IdL _
    rightAdjunction _ .adjIso .sec _ = refl
    rightAdjunction _ .adjIso .ret ((g , v) , p) =
      ΣPathP (ΣPathP (refl , sym p ∙ Away.⋆IdL v) ,
        isProp→PathP (λ _ → Away.isSetHom _ _) _ _)
    rightAdjunction _ .adjNatInD _ _ = refl
    rightAdjunction _ .adjNatInC {d = z} g h =
      ΣPathP (ΣPathP (refl ,
        cong (λ f → f Away.⋆ rightLag ⟦ z ⟧) (F-seq awayLeg h g) ∙
        Away.⋆Assoc _ _ _) , isProp→PathP (λ _ → Away.isSetHom _ _) _ _)
