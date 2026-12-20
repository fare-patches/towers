{-
  Grouping three layers in either order gives the same answer to a
  switch request, including the work at both interfaces. Inserting
  an identity layer is also possible if its budget allows doing
  nothing. Removing it is a separate problem.

  For example, group a compiler with a bytecode interpreter first,
  or group the interpreter with a machine emulator first. A debugger
  still has to account for the same bytecode and machine transitions.
  Changing the parentheses changes only where we store them.

  Reassociation is an isomorphism of spans. Both unit maps here
  insert a layer. In Szlachanyi2012, Definition 2.1, one inserts and
  one removes. Baumann2025, §2.5, allows the endpoint to change by
  the lag itself on removal. See Skew.Unitors for that comparison.
-}
module Towers.Skew.Laws where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (SpanIso; spanIso)
open import Cubical.Categories.Span.Map using (SpanMap)
open import Towers.Implementation
open import Towers.Test
open import Towers.Comma using (restrictedCommaCompose)
open import Towers.Skew.Budget
open import Towers.Skew.Base
open import Towers.Skew.Forward
open import Towers.Skew.Switch

open Functor
open SpanMap

module _ {ℓ} {A M N C : Computation {ℓ}}
         (U : Implementation A M) (V : Implementation M N)
         (L : Implementation N C) (P : Test M) (Q : Test N) where
  private
    left = restrictedCommaCompose (restrictedCommaCompose U V P) L Q
    right = restrictedCommaCompose U (restrictedCommaCompose V L Q) P

    -- x, y, z are the three layer witnesses. Keep d in M with its
    -- evidence p and e in N with q. Move the two agreements s and t
    -- with their respective interfaces when regrouping f, g and h.
    reassociate : Functor (View.O left) (View.O right)
    reassociate .F-ob ((((((x , y) , d) , p) , z) , e) , q) =
      (((x , (((y , z) , e) , q)) , d) , p)
    reassociate .F-hom ((((f , g) , s) , h) , t) = ((f , ((g , h) , t)) , s)
    reassociate .F-id = ΣPathP
      (ΣPathP (refl , ΣPathP (refl , Category.isSetHom N _ _ _ _)) ,
       isProp→PathP (λ _ → Category.isSetHom M _ _) _ _)
    reassociate .F-seq _ _ = ΣPathP
      (ΣPathP (refl , ΣPathP (refl , Category.isSetHom N _ _ _ _)) ,
       isProp→PathP (λ _ → Category.isSetHom M _ _) _ _)

    undo : Functor (View.O right) (View.O left)
    undo .F-ob (((x , (((y , z) , e) , q)) , d) , p) =
      ((((((x , y) , d) , p) , z) , e) , q)
    undo .F-hom ((f , ((g , h) , t)) , s) = ((((f , g) , s) , h) , t)
    undo .F-id = ΣPathP
      (ΣPathP (ΣPathP (refl , Category.isSetHom M _ _ _ _) , refl) ,
       isProp→PathP (λ _ → Category.isSetHom N _ _) _ _)
    undo .F-seq _ _ = ΣPathP
      (ΣPathP (ΣPathP (refl , Category.isSetHom M _ _ _ _) , refl) ,
       isProp→PathP (λ _ → Category.isSetHom N _ _) _ _)

  lagAssoc : SpanIso left right
  lagAssoc = spanIso reassociate undo
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  private
    open View I
    module A = Category A
    module C = Category C

  -- Pair x with its abstract state and an empty abstract prefix.
  insertLeft : (P : Test A) → (∀ {x} → P (A.id {x})) →
    SpanMap I (restrictedCommaCompose (idImpl A) I P)
  insertLeft P ids .map .F-ob x = (((φ ⟅ x ⟆ , x) , A.id) , ids)
  insertLeft P ids .map .F-hom f =
    (φ .F-hom f , f) , A.⋆IdL _ ∙ sym (A.⋆IdR _)
  insertLeft P ids .map .F-id = ΣPathP
    (ΣPathP (φ .F-id , refl) , isProp→PathP (λ _ → A.isSetHom _ _) _ _)
  insertLeft P ids .map .F-seq f g = ΣPathP
    (ΣPathP (φ .F-seq f g , refl) , isProp→PathP (λ _ → A.isSetHom _ _) _ _)
  insertLeft P ids .leg₁ = Functor≡ (λ _ → refl) (λ _ → refl)
  insertLeft P ids .leg₂ = Functor≡ (λ _ → refl) (λ _ → refl)

  -- Pair x with its concrete state and an empty concrete lag.
  insertRight : (S : Test C) → (∀ {x} → S (C.id {x})) →
    SpanMap I (restrictedCommaCompose I (idImpl C) S)
  insertRight S ids .map .F-ob x = (((x , concrete x) , C.id) , ids)
  insertRight S ids .map .F-hom f =
    (f , effect f) , C.⋆IdL _ ∙ sym (C.⋆IdR _)
  insertRight S ids .map .F-id = ΣPathP
    (ΣPathP (refl , j .F-id) , isProp→PathP (λ _ → C.isSetHom _ _) _ _)
  insertRight S ids .map .F-seq f g = ΣPathP
    (ΣPathP (refl , j .F-seq f g) , isProp→PathP (λ _ → C.isSetHom _ _) _ _)
  insertRight S ids .leg₁ = Functor≡ (λ _ → refl) (λ _ → refl)
  insertRight S ids .leg₂ = Functor≡ (λ _ → refl) (λ _ → refl)

-- The two spans associate in opposite orders. Each effect witness
-- retains both intermediate transitions and all three layer proofs.
open SkewImplementation
open SpanIso using (forward; backward)

module SwitchLaws {ℓ} {A M N C : Computation {ℓ}}
    (U : SkewImplementation A M) (V : SkewImplementation M N)
    (L : SkewImplementation N C) (upM downM : Test M) (upN downN : Test N)
    (u : TransitionCorrespondence U)
    (v : TransitionCorrespondence V)
    (l : TransitionCorrespondence L)
    where
  private
    module UV = Budgeted U V upM downM
    module VL = Budgeted V L upN downN
    module X = Budgeted UV.composite L upN downN
    module Y = Budgeted U VL.composite upM downM
    uv = compositeEffects U V upM downM u v
    vl = compositeEffects V L upN downN v l
    x = compositeEffects UV.composite L upN downN uv l
    y = compositeEffects U VL.composite upM downM u vl
    module R = View (realize X.composite)

  -- X groups U with V first, Y groups V with L first. On the way
  -- up we encounter L first, so observationAssoc goes from Y to X.
  realizationAssoc : SpanIso (realize X.composite) (realize Y.composite)
  realizationAssoc = lagAssoc (realize U) (realize V) (realize L) downM downN

  observationAssoc : SpanIso (observe Y.composite) (observe X.composite)
  observationAssoc = lagAssoc (observe L) (observe V) (observe U) upN upM

  -- Repackage an answer without choosing new work. Keep the recovery
  -- k, the report h, the intermediate transitions n and m, and the
  -- three explanations t, s and p.
  answerAssoc : (output : Test A) (recovery : Test C) →
    (r : R.O.ob) {z : Category.ob C} (f : C [ R.concrete r , z ]) →
    Iso (SwitchAnswer X.composite x output recovery r f)
        (SwitchAnswer Y.composite y output recovery
          (realizationAssoc .forward ⟅ r ⟆) f)
  answerAssoc _ _ _ _ .Iso.fun (o , k , sk , h , sh , n , t , m , s , p) =
    (observationAssoc .backward ⟅ o ⟆) , k , sk , h , sh , m , (n , t , s) , p
  answerAssoc _ _ _ _ .Iso.inv (o , k , sk , h , sh , m , (n , t , s) , p) =
    (observationAssoc .forward ⟅ o ⟆) , k , sk , h , sh , n , t , m , s , p
  answerAssoc _ _ _ _ .Iso.sec _ = refl
  answerAssoc _ _ _ _ .Iso.ret _ = refl

  module _ {input recovery : Test C} {workN middleN : Test N}
           {workM middleM : Test M} {output : Test A}
           (addM : ComposableTests {C = M} downM workM middleM)
           (addN : ComposableTests {C = N} downN workN middleN)
           (upper : BoundedSwitch U u middleM output upM)
           (center : BoundedSwitch V v middleN workM upN)
           (below : BoundedSwitch L l input workN recovery) where
    private
      top = switchCompose U V upM downM u v
        {middleN} {upN} {workM} {middleM} {output} addM upper center
      bottom = switchCompose V L upN downN v l
        {input} {recovery} {workN} {middleN} {workM} addN center below
      first = switchCompose UV.composite L upN downN uv l
        {input} {recovery} {workN} {middleN} {output} addN top below
      second = switchCompose U VL.composite upM downM u vl
        {input} {recovery} {workM} {middleM} {output} addM upper bottom

    -- first and second use the very same three switching procedures.
    -- After repacking the answer they compute identically, hence refl.
    switchAssoc : (r : R.O.ob) {z : Category.ob C}
      (f : C [ R.concrete r , z ]) (sf : input f) →
      Iso.fun (answerAssoc output recovery r f) (first r f sf) ≡
      second (realizationAssoc .forward ⟅ r ⟆) f sf
    switchAssoc r f sf = refl
