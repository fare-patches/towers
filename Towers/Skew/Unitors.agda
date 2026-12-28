{-
  Adding an identity layer to a skew implementation can change
  where we can observe or resume the computation.

  An identity layer pairs each state with itself. Stack two such
  layers and allow enough slack to set a flag as we cross from
  one to the other. We can now realize a state with the flag clear
  by a state with the flag set. Neither layer alone allows that.
  See Examples.IdentityLayer.

  If we allow no slack at the new boundary, adding an identity
  layer above or below preserves exactly the crossing points and
  the runs between them. We call these comparisons unitors.

  The bridge of the two identity layers still pairs the clear
  flag with the set flag. They have a common future in which
  the flag is set. The slack tests only decide where we can cross.
  More generally, if any transition changes state, no choice of
  unit on either side can preserve the whole bridge up to an
  isomorphism of spans.
-}
module Towers.Skew.Unitors where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv)
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (idSpan)
open import Cubical.Categories.Span.Map using (SpanMap; SpanIso→SpanMap)
open import Cubical.Categories.Span.Cospan using (composeViaCospan)
open import Towers.Bridge
open import Towers.Test
open import Towers.Skew.Base using (SkewImplementation)
open import Towers.Skew.Composition using (module Stack)
open import Towers.Skew.Associativity using (module Regroup)

open Functor
open SpanMap

-- One notion of comparison suffices for both associativity and the two
-- unit laws at crossings. Its bridge functor need not hit unmarked
-- states. Full faithfulness still gives an inverse on runs between
-- any two images, including runs from one kind of crossing to the other.
record CrossingComparison {ℓ} {A C : Computation {ℓ}}
       (S T : SkewImplementation A C) : Type ℓ where
  private
    module S = SkewImplementation S
    module T = SkewImplementation T
  field
    inclusion : SpanMap S.bridge T.bridge
    fullyFaithful : isFullyFaithful (inclusion .map)
    realizations : Iso S.RealizationPoint T.RealizationPoint
    observations : Iso S.ObservationPoint T.ObservationPoint
    realizes : ∀ r → inclusion .map ⟅ S.realizeAt r ⟆ ≡ T.realizeAt (Iso.fun realizations r)
    observes : ∀ o → inclusion .map ⟅ S.observeAt o ⟆ ≡ T.observeAt (Iso.fun observations o)

open CrossingComparison

-- Regrouping works for arbitrary tests and even has an inverse on
-- the entire bridge. The two tests at each boundary stay fixed.
module _ {ℓ} {A M N C : Computation {ℓ}}
         (U : SkewImplementation A M) (V : SkewImplementation M N)
         (W : SkewImplementation N C) (O R : Test M) (P Q : Test N) where
  private
    module G = Regroup U V W O R P Q
    open Stack using (stack)

  associator : CrossingComparison
    (stack (stack U V O R) W P Q) (stack U (stack V W P Q) O R)
  associator .inclusion = SpanIso→SpanMap G.bridgeAssoc
  associator .fullyFaithful _ _ = isoToIsEquiv
    (iso (G.regroup .F-hom) (G.undo .F-hom) (λ _ → refl) (λ _ → refl))
  associator .realizations = G.realizationAssoc
  associator .observations = G.observationAssoc
  associator .realizes = G.realizeAtAssoc
  associator .observes = G.observeAtAssoc

-- The diagonal bridge lets us cross at every state in either direction.
diagonal : ∀ {ℓ} (M : Computation {ℓ}) → SkewImplementation M M
diagonal M .SkewImplementation.bridge = idSpan M
diagonal M .SkewImplementation.RealizationPoint = Category.ob M
diagonal M .SkewImplementation.ObservationPoint = Category.ob M
diagonal M .SkewImplementation.realizeAt x = x
diagonal M .SkewImplementation.observeAt x = x

private
  module _ {ℓ} (M : Computation {ℓ}) where
    open Category M

    -- At an inserted state both advances to the common future are
    -- identities. Each square then identifies its two other sides.
    copy : ∀ {x y} (f : Hom[ x , y ]) → id ⋆ f ≡ f ⋆ id
    copy f = ⋆IdL f ∙ sym (⋆IdR f)

    cancel : ∀ {x y} {f g : Hom[ x , y ]} → id ⋆ f ≡ g ⋆ id → f ≡ g
    cancel {f = f} {g} e = sym (⋆IdL f) ∙ e ∙ ⋆IdR g

    square : ∀ {x y} {f g : Hom[ x , y ] × Hom[ x , y ]} → isProp (f ≡ g)
    square = isSet× isSetHom isSetHom _ _

    -- With one endpoint fixed, the other endpoint, the idle run
    -- and its noSlack certificate together form a singleton.
    incoming : (y : ob) → isContr (Σ[ x ∈ ob ] Σ[ f ∈ Hom[ x , y ] ] noSlack M f)
    incoming y .fst = y , id , refl , refl
    incoming y .snd (x , f , p , q) i =
      p i , h i .fst , (λ j → p (i ∧ j)) , λ j → h i .snd (~ j)
      where
      h : PathP (λ i → singlP (λ j → Hom[ p i , p (i ∧ ~ j) ]) id)
                (id , refl) (f , λ j → q (~ j))
      h = isProp→PathP (λ _ → isPropSinglP) _ _

    outgoing : (x : ob) → isContr (Σ[ y ∈ ob ] Σ[ f ∈ Hom[ x , y ] ] noSlack M f)
    outgoing x .fst = x , id , refl , refl
    outgoing x .snd (y , f , p , q) i =
      p (~ i) , q (~ i) , (λ j → p (~ i ∨ j)) , λ j → q (~ i ∨ j)

module Insert {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module I = SkewImplementation I
    module A = Category A
    module C = Category C

  -- Copy the abstract run into the new layer and the common future.
  left : SpanMap I.bridge (composeViaCospan (idSpan A) I.bridge)
  left .map .F-ob b = ((I.abstractState b , b) , _) , A.id , A.id
  left .map .F-hom f = ((u , f) , u) , ≡-× (copy A u) (copy A u)
    where u = I.abstractTransition f
  left .map .F-id = ΣPathP (ΣPathP (ΣPathP (e , refl) , e) ,
    isProp→PathP (λ _ → square A) _ _)
    where e = I.abstractLeg .F-id
  left .map .F-seq f g = ΣPathP (ΣPathP (ΣPathP (e , refl) , e) ,
    isProp→PathP (λ _ → square A) _ _)
    where e = I.abstractLeg .F-seq f g
  left .leg₁ = Functor≡ (λ _ → refl) (λ _ → refl)
  left .leg₂ = Functor≡ (λ _ → refl) (λ _ → refl)

  -- The original run determines both copies by the two squares.
  leftFullyFaithful : isFullyFaithful (left .map)
  leftFullyFaithful x y = isoToIsEquiv (iso (left .map .F-hom)
    (λ h → h .fst .fst .snd)
    (λ { (((u , f) , v) , e) →
      let p = sym (cancel A (cong snd e))
      in ΣPathP (ΣPathP (ΣPathP (p ∙ cancel A (cong fst e) , refl) , p) ,
           isProp→PathP (λ _ → square A) _ _) }) (λ _ → refl))

  -- On the right we copy the concrete run instead.
  right : SpanMap I.bridge (composeViaCospan I.bridge (idSpan C))
  right .map .F-ob b = ((b , I.concreteState b) , _) , C.id , C.id
  right .map .F-hom f = ((f , u) , u) , ≡-× (copy C u) (copy C u)
    where u = I.concreteTransition f
  right .map .F-id = ΣPathP (ΣPathP (ΣPathP (refl , e) , e) ,
    isProp→PathP (λ _ → square C) _ _)
    where e = I.concreteLeg .F-id
  right .map .F-seq f g = ΣPathP (ΣPathP (ΣPathP (refl , e) , e) ,
    isProp→PathP (λ _ → square C) _ _)
    where e = I.concreteLeg .F-seq f g
  right .leg₁ = Functor≡ (λ _ → refl) (λ _ → refl)
  right .leg₂ = Functor≡ (λ _ → refl) (λ _ → refl)

  rightFullyFaithful : isFullyFaithful (right .map)
  rightFullyFaithful x y = isoToIsEquiv (iso (right .map .F-hom)
    (λ h → h .fst .fst .fst)
    (λ { (((f , u) , v) , e) →
      let p = sym (cancel C (cong fst e))
      in ΣPathP (ΣPathP (ΣPathP (refl , p ∙ cancel C (cong snd e)) , p) ,
           isProp→PathP (λ _ → square C) _ _) }) (λ _ → refl))

  -- Both kinds of crossing are preserved whenever zero slack is allowed.
  module Left (O R : Test A) (idleO : ∀ {x} → O (A.id {x}))
              (idleR : ∀ {x} → R (A.id {x})) where
    module Composite = SkewImplementation (Stack.stack (diagonal A) I O R)

    realize : I.RealizationPoint → Composite.RealizationPoint
    realize r = r , I.R.abstractState r , A.id , idleR

    observe : I.ObservationPoint → Composite.ObservationPoint
    observe o = o , I.O.abstractState o , A.id , idleO

    realizeAt : ∀ r → left .map ⟅ I.realizeAt r ⟆ ≡ Composite.realizeAt (realize r)
    realizeAt _ = refl

    observeAt : ∀ o → left .map ⟅ I.observeAt o ⟆ ≡ Composite.observeAt (observe o)
    observeAt _ = refl

  module Right (O R : Test C) (idleO : ∀ {x} → O (C.id {x}))
               (idleR : ∀ {x} → R (C.id {x})) where
    module Composite = SkewImplementation (Stack.stack I (diagonal C) O R)

    realize : I.RealizationPoint → Composite.RealizationPoint
    realize r = I.R.concreteState r , r , C.id , idleR

    observe : I.ObservationPoint → Composite.ObservationPoint
    observe o = I.O.concreteState o , o , C.id , idleO

    realizeAt : ∀ r → right .map ⟅ I.realizeAt r ⟆ ≡ Composite.realizeAt (realize r)
    realizeAt _ = refl

    observeAt : ∀ o → right .map ⟅ I.observeAt o ⟆ ≡ Composite.observeAt (observe o)
    observeAt _ = refl

  -- Without slack we can also remove the copy at every crossing.
  -- Full faithfulness above covers all four kinds of runs between them.
  module NoSlack where
    module L = Left (noSlack A) (noSlack A) (refl , refl) (refl , refl)
    module R = Right (noSlack C) (noSlack C) (refl , refl) (refl , refl)

    leftRealization : Iso I.RealizationPoint L.Composite.RealizationPoint
    leftRealization = iso L.realize fst
      (λ { (r , s) i → r , incoming A (I.R.abstractState r) .snd s i }) (λ _ → refl)

    leftObservation : Iso I.ObservationPoint L.Composite.ObservationPoint
    leftObservation = iso L.observe fst
      (λ { (o , s) i → o , outgoing A (I.O.abstractState o) .snd s i }) (λ _ → refl)

    rightRealization : Iso I.RealizationPoint R.Composite.RealizationPoint
    rightRealization = iso R.realize (λ p → p .snd .fst)
      (λ { (c , r , s) i →
        let t = outgoing C (I.R.concreteState r) .snd (c , s) i
        in t .fst , r , t .snd }) (λ _ → refl)

    rightObservation : Iso I.ObservationPoint R.Composite.ObservationPoint
    rightObservation = iso R.observe (λ p → p .snd .fst)
      (λ { (c , o , s) i →
        let t = incoming C (I.O.concreteState o) .snd (c , s) i
        in t .fst , o , t .snd }) (λ _ → refl)

    leftUnitor : CrossingComparison I (Stack.stack (diagonal A) I (noSlack A) (noSlack A))
    leftUnitor .inclusion = left
    leftUnitor .fullyFaithful = leftFullyFaithful
    leftUnitor .realizations = leftRealization
    leftUnitor .observations = leftObservation
    leftUnitor .realizes = L.realizeAt
    leftUnitor .observes = L.observeAt

    rightUnitor : CrossingComparison I (Stack.stack I (diagonal C) (noSlack C) (noSlack C))
    rightUnitor .inclusion = right
    rightUnitor .fullyFaithful = rightFullyFaithful
    rightUnitor .realizations = rightRealization
    rightUnitor .observations = rightObservation
    rightUnitor .realizes = R.realizeAt
    rightUnitor .observes = R.observeAt

-- Any candidate unit must work in particular when stacked with the
-- diagonal. We need only maps of spans in both directions, without
-- asking that they be inverse or that they preserve crossing points.
module UnitObstruction {ℓ} (M : Computation {ℓ}) (J : Bridge M M) where
  private
    open Category M
    D = idSpan M
    DJ = composeViaCospan D J
    JD = composeViaCospan J D

    -- A map to the diagonal identifies the two outside states.
    agree : {S : Bridge M M} → SpanMap S D → (b : Bridge.B.ob S) →
      Bridge.abstractState S b ≡ Bridge.concreteState S b
    agree drop b = (λ i → drop .leg₁ (~ i) ⟅ b ⟆) ∙ (λ i → drop .leg₂ i ⟅ b ⟆)

  -- Insert at y. Prepend f to the first advance to the common future.
  -- The concrete state is unchanged, so removal identifies x with y.
  rightUnitForcesEquality : SpanMap D DJ → SpanMap DJ D →
    ∀ {x y} → Hom[ x , y ] → x ≡ y
  rightUnitForcesEquality put drop {x} {y} f =
    let w = put .map ⟅ y ⟆
        p = λ i → put .leg₁ i ⟅ y ⟆
        u = subst (λ a → Hom[ x , a ]) (sym p) f
        z : Bridge.B.ob DJ
        z = ((x , w .fst .fst .snd) , w .fst .snd) , u ⋆ w .snd .fst , w .snd .snd
    in agree drop z ∙ (λ i → put .leg₂ i ⟅ y ⟆)

  -- On the left change only the second advance, keeping the abstract
  -- state fixed. Both arguments work regardless of the crossing tests.
  leftUnitForcesEquality : SpanMap D JD → SpanMap JD D →
    ∀ {x y} → Hom[ x , y ] → x ≡ y
  leftUnitForcesEquality put drop {x} {y} f =
    let w = put .map ⟅ y ⟆
        p = λ i → put .leg₂ i ⟅ y ⟆
        u = subst (λ a → Hom[ x , a ]) (sym p) f
        z : Bridge.B.ob JD
        z = ((w .fst .fst .fst , x) , w .fst .snd) , w .snd .fst , u ⋆ w .snd .snd
    in sym (agree drop z) ∙ (λ i → put .leg₁ i ⟅ y ⟆)

-- If the test admits a change of state, even at a crossing the two
-- copies can disagree. A map back to the diagonal would erase it.
module CrossingObstruction {ℓ} (M : Computation {ℓ}) (O R : Test M) where
  private
    module D = SkewImplementation (Stack.stack (diagonal M) (diagonal M) O R)

  removeRealization : SpanMap D.realize (idSpan M) →
    ∀ {x y} (f : M [ x , y ]) → R f → x ≡ y
  removeRealization drop {x} {y} f r =
    let b : D.RealizationPoint
        b = y , x , f , r
    in (λ i → drop .leg₁ (~ i) ⟅ b ⟆) ∙ (λ i → drop .leg₂ i ⟅ b ⟆)

  removeObservation : SpanMap D.observe (idSpan M) →
    ∀ {x y} (f : M [ x , y ]) → O f → x ≡ y
  removeObservation drop {x} {y} f o =
    let b : D.ObservationPoint
        b = x , y , f , o
    in (λ i → drop .leg₁ (~ i) ⟅ b ⟆) ∙ (λ i → drop .leg₂ i ⟅ b ⟆)
