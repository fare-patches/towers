{-
  When abstract states form a set, a delta lens exists on I if and
  only if one exists on withSlack I (noSlack A). We construct both
  translations and leave open whether they are inverse to each other.

  This recovers a lens on the original span. If that span was R,
  we get R back. Removing slack does not make realization points
  available for observation. See Straight.AsSkew for that distinction.

  At each bridge state we can insert an empty advance. Conversely,
  every stored advance comes with evidence that it is an identity.
  Use that evidence to move the start of a request and then discard
  the extra state. We assume the abstract states form a set when
  applying the closure law of Appendix.LensLaws.
-}
module Towers.Appendix.NoSlackLens where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base using (Functor)
open import Towers.Straight.Base
open import Towers.Test using (noSlack)
open import Towers.Straight.Realizability using (StrongRealizabilityForAllTransitions)
open import Towers.Appendix.DeltaLens
open import Towers.Appendix.LensLaws
open import Towers.Appendix.SlackSpan using (withSlack; crossHere)

module _ {ℓ} {A C : Computation {ℓ}} (I : Bridge A C) where
  private
    open Bridge I
    module A = Category A
    W = withSlack I (noSlack A)
    module W = Bridge W
    here = crossHere I (noSlack A) (refl , refl)

    -- All presentations of the empty advance to b are equal.
    Advance : A.ob → Type ℓ
    Advance b = Σ[ a ∈ A.ob ] Σ[ p ∈ A [ a , b ] ] noSlack A p

    shrink : (b : A.ob) (s : Advance b) → s ≡ (b , A.id , refl , refl)
    shrink b (a , p , e , d) =
      J (λ a e → (p : A [ a , b ]) (d : PathP (λ i → A [ a , e i ]) p A.id) →
          (PathP (λ _ → Advance b) (a , p , e , d) (b , A.id , refl , refl)))
        (λ p d i → b , d i , refl , λ j → d (i ∨ j)) e p d

    -- Once we fix the represented state, it suffices to work with
    -- the empty advance and transport the result back.
    atStart : ∀ {ℓ'} (P : W.B.ob → Type ℓ') →
      ((x : B.ob) → P (here x)) → (w : W.B.ob) → P w
    atStart P base (((a , x) , p) , s) =
      subst (λ t → P (((t .fst , x) , t .snd .fst) , t .snd .snd))
        (sym (shrink (abstractState x) (a , p , s))) (base x)

    forget : (w : W.B.ob) → Run W.B w → Run B (w .fst .fst .snd)
    forget _ (y , h) = y .fst .fst .snd , h .fst .snd

    insert : (x : B.ob) → Run B x → Run W.B (here x)
    insert x (y , h) = here y , ((abstractTransition h , h) ,
      A.⋆IdL _ ∙ sym (A.⋆IdR _))

    -- Forgetting and reinserting an advance preserves the whole run.
    roundtrip : (x : B.ob) (r : Run W.B (here x)) → insert x (forget (here x) r) ≡ r
    roundtrip x (w , h) = atStart (λ y → (g : W.B [ here x , y ]) →
      insert x (forget (here x) (y , g)) ≡ (y , g))
      (λ y → λ { ((f , k) , e) → ΣPathP (refl , Σ≡Prop (λ _ → A.isSetHom _ _)
        (λ i → (sym (A.⋆IdL _) ∙ e ∙ A.⋆IdR _) i , k)) }) w h

  module _ (setA : isSet A.ob) where
    -- Use the original chosen run and store an identity at its endpoint.
    addNoSlack : DeltaLens I → DeltaLens W
    addNoSlack lens = Laws.fromRuns W pick allowed ok
      (λ w → D.picksId (w .fst .fst .snd))
      (λ h k → D.closed setA (h .fst .snd) (k .fst .snd)) unique
      where
      module D = Laws.Selected I lens
      allowed : (w : W.B.ob) → Run W.B w → Type ℓ
      allowed w r = D.Picks (forget w r)

      -- Transport the selected run together with its exactness proof.
      liftAt : (w : W.B.ob) (f : Run A (W.abstractState w)) →
        Σ[ r ∈ Run W.B w ] (Laws.request W {w} r ≡ f) × allowed w r
      liftAt = atStart (λ w → (f : Run A (W.abstractState w)) →
        Σ[ r ∈ Run W.B w ] (Laws.request W {w} r ≡ f) × allowed w r)
        (λ x f → insert x (D.answer x f) , D.correct x f , D.picks x f)

      pick : StrongRealizabilityForAllTransitions W
      pick w {b} f _ = let (y , h) , e , _ = liftAt w (b , f)
                       in y , h , tt* , (λ i → e i .fst) , (λ i → e i .snd)

      ok : (w : W.B.ob) (f : Run A (W.abstractState w)) →
        allowed w (Laws.Choice.answer W pick w f)
      ok w f = liftAt w f .snd .snd

      unique : (w : W.B.ob) (u v : Run W.B w) → allowed w u → allowed w v →
        Laws.request W {w} u ≡ Laws.request W {w} v → u ≡ v
      unique = atStart (λ w → (u v : Run W.B w) → allowed w u → allowed w v →
        Laws.request W {w} u ≡ Laws.request W {w} v → u ≡ v)
        (λ x u v a b e →
          let p = roundtrip x u
              q = roundtrip x v
              m = cong (Laws.request W {here x}) p ∙ e ∙ sym (cong (Laws.request W {here x}) q)
          in sym p ∙ cong (insert x) (sym a ∙ cong (D.answer x) m ∙ b) ∙ q)

    -- Read the lens at empty advances and forget the stored identities.
    removeNoSlack : DeltaLens W → DeltaLens I
    removeNoSlack lens = Laws.fromRuns I pick allowed ok ids seq unique
      where
      module D = Laws.Selected W lens
      open Functor
      allowed : (x : B.ob) → Run B x → Type ℓ
      allowed x r = D.Picks (insert x r)

      pick : StrongRealizabilityForAllTransitions I
      pick x {b} f _ =
        let r = D.answer (here x) (b , f)
            y , h = forget (here x) r
            e = cong (Laws.request W {here x}) (roundtrip x r) ∙ D.correct (here x) (b , f)
        in y , h , tt* , (λ i → e i .fst) , (λ i → e i .snd)

      ok : (x : B.ob) (f : Run A (abstractState x)) →
        allowed x (Laws.Choice.answer I pick x f)
      ok x f = subst (D.Picks {here x}) (sym (roundtrip x (D.answer (here x) f)))
        (D.picks (here x) f)

      -- The two projections determine a commuting square.
      ids : (x : B.ob) → allowed x (x , B.id)
      ids x = subst (D.Picks {here x})
        (ΣPathP (refl , Σ≡Prop (λ _ → A.isSetHom _ _)
          (λ i → abstractLeg .F-id (~ i) , B.id))) (D.picksId (here x))

      seq : ∀ {x y z} (h : B [ x , y ]) (k : B [ y , z ]) →
        allowed x (y , h) → allowed y (z , k) → allowed x (z , h B.⋆ k)
      seq {x} {y} {z} h k a b = subst (D.Picks {here x})
        (ΣPathP (refl , Σ≡Prop (λ _ → A.isSetHom _ _)
          (λ i → abstractLeg .F-seq h k (~ i) , h B.⋆ k)))
        (D.closed setA (insert x (y , h) .snd) (insert y (z , k) .snd) a b)

      unique : (x : B.ob) (u v : Run B x) → allowed x u → allowed x v →
        Laws.request I u ≡ Laws.request I v → u ≡ v
      unique x u v a b e =
        cong (forget (here x)) (sym a ∙ cong (D.answer (here x)) e ∙ b)
