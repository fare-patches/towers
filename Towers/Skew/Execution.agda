{-
  A request can be split at any intermediate abstract state. Realizing
  there, advancing to the chosen observation and continuing has exactly
  the same concrete effect as running the whole request at once.

  On chosen representatives this gives a translation preserving
  composition. Preserving identities is a separate condition.
-}
module Towers.Skew.Execution where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Liveness.Staggered using (staggered)
open import Towers.Skew.Base
open import Towers.Skew.RoundTrip

open SkewImplementation
open RoundTrip
open RequestExecution
open Triangles
open RoundTripStructure

module _ {ℓ} {A C : Computation {ℓ}} {I : SkewImplementation A C}
         (trips : RoundTripStructure I) where
  private
    module R = View (realize I)
    module O = View (observe I)
    module T = View (staggered (realize I) (observe I))
    module A = Category A
    module C = Category C
    E = trips .counit
    t = trips .unit

  -- Only the realization triangle and naturality in the destination
  -- are needed for this factorization.
  runThrough : ∀ o r {a}
    (h : A [ O.concrete o , a ]) (k : A [ a , R.φ ⟅ r ⟆ ]) →
    E .run o r (h A.⋆ k) ≡
      E .run o (t a .start) (h A.⋆ t a .prefix) C.⋆
      (t a .delay C.⋆ E .run (t a .finish) r (t a .suffix A.⋆ k))
  runThrough o r {a} h k =
    let g , p , q = trips .triangles a .realization r k
        u = h A.⋆ t a .prefix
    in cong (E .run o r)
         (cong (h A.⋆_) (sym p) ∙
          sym (A.⋆Assoc h (t a .prefix) (Functor.F-hom R.φ g))) ∙
       E .after o g u ∙ cong (E .run o (t a .start) u C.⋆_) q

  representative : A.ob → C.ob
  representative a = R.concrete (t a .start)

  translate : ∀ {a b} → A [ a , b ] → C [ representative a , representative b ]
  translate {a} {b} h = t a .delay C.⋆
    E .run (t a .finish) (t b .start) (t a .suffix A.⋆ (h A.⋆ t b .prefix))

  translateSeq : ∀ {a b c} (h : A [ a , b ]) (k : A [ b , c ]) →
    translate (h A.⋆ k) ≡ translate h C.⋆ translate k
  translateSeq {a} {b} {c} h k =
    let o = t a .finish
        r = t c .start
        s = t a .suffix
        p = t c .prefix
        rewriteRequest = cong (s A.⋆_) (A.⋆Assoc h k p) ∙
                         sym (A.⋆Assoc s h (k A.⋆ p))
    in cong (t a .delay C.⋆_) (
         cong (E .run o r) rewriteRequest ∙
         runThrough o r (s A.⋆ h) (k A.⋆ p) ∙
         cong (λ z → E .run o (t b .start) z C.⋆ translate k)
              (A.⋆Assoc s h (t b .prefix))) ∙
       sym (C.⋆Assoc (t a .delay) _ (translate k))

  translateIdempotent : ∀ a → let e = translate (A.id {a}) in e C.⋆ e ≡ e
  translateIdempotent a =
    sym (translateSeq (A.id {a}) A.id) ∙ cong translate (A.⋆IdL A.id)

  compiler : (∀ a → translate (A.id {a}) ≡ C.id) → Functor A C
  compiler ids .Functor.F-ob = representative
  compiler ids .Functor.F-hom = translate
  compiler ids .Functor.F-id = ids _
  compiler ids .Functor.F-seq = translateSeq

  -- A witness of naturality for each request. Its two components
  -- need not be functorial choices of apex morphisms.
  roundTripPoint : A.ob → T.O.ob
  roundTripPoint a = (t a .start , t a .finish) , t a .delay

  unitSquare : ∀ {a b} (h : A [ a , b ]) →
    Σ[ w ∈ T.O [ roundTripPoint a , roundTripPoint b ] ]
      (t a .prefix A.⋆ Functor.F-hom T.φ w ≡ h A.⋆ t b .prefix) ×
      (T.effect w A.⋆ t b .suffix ≡ t a .suffix A.⋆ h) ×
      (R.effect (w .fst .fst) ≡ translate h)
  unitSquare {a} {b} h =
    let g , p , u =
          trips .triangles a .realization (t b .start) (h A.⋆ t b .prefix)
        f , q , v =
          trips .triangles b .observation (t a .finish) (t a .suffix A.⋆ h)
        k = E .run (t a .finish) (t b .start)
        d = t a .delay
        e = t b .delay
        square = cong (d C.⋆_) v ∙
          sym (C.⋆Assoc d (k ((t a .suffix A.⋆ h) A.⋆ t b .prefix)) e) ∙
          cong (C._⋆ e)
            (cong (λ z → d C.⋆ k z) (A.⋆Assoc (t a .suffix) h (t b .prefix)) ∙
             sym u)
    in ((g , f) , square) , p , q , u
