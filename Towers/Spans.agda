module Towers.Spans where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory using (FullInclusion)
import Cubical.Categories.Span as S
open import Towers.Implementation

module _ {ℓ} where
 open Impl {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ}

 asSpan : ∀ {A C} → Implementation A C → S.Span A C
 asSpan {C = C} I = S.span O Φ (FullInclusion C isObservable)
   where open Implementation _ _ I

 -- In the specialized composite the two middle states agree by construction.
 -- The general composite stores their equality and the matching effect.
 module Bridge {A M C : Category ℓ ℓ} (U : Implementation A M) (L : Implementation M C) where
  module H = Implementation _ _ U
  module B = Implementation _ _ L
  module D = Implementation _ _ (U I∘ L)
  module P = S.Matching (S.Span.right (asSpan U)) B.Φ
  module Generic = S.Composition (asSpan U) (asSpan L)

  point : D.O.ob → P.Obj
  point (x , lx , ux) = (_ , ux) , (x , lx) , refl

  embed : Functor D.O P.apex
  embed .Functor.F-ob = point
  embed .Functor.F-hom {x , lx , ux} {y , ly , uy} f =
    (Functor.F-hom B.Φ {x , lx} {y , ly} f , f) , refl
  embed .Functor.F-id {x} = Σ≡Prop (P.unique (point x) (point x)) (λ i → Functor.F-id B.Φ {(point x) .snd .fst} i , Category.id C)
  embed .Functor.F-seq {x} {y} {z} f g = Σ≡Prop (P.unique (point x) (point z))
    (λ i → Functor.F-seq B.Φ {(point x) .snd .fst} {(point y) .snd .fst} {(point z) .snd .fst} f g i , (f ⋆⟨ C ⟩ g))

  -- Move the upper witness along the middle path, retaining its meaning.
  normalize : (w : P.Obj) → Σ[ z ∈ D.O.ob ] Functor.F-ob embed z ≡ w
  normalize ((m , um) , x , p) =
    (x .fst , x .snd , subst H.isObservable p um) ,
    (λ i → (p (~ i) , subst-filler H.isObservable p um (~ i)) , x , λ j → p (~ i ∨ j))

  -- The general pullback and the specialized domain have equivalent
  -- object types and equivalent hom-sets, even for nontrivial witnesses.
  objects : Iso D.O.ob P.Obj
  objects = iso point (λ w → normalize w .fst) (λ w → normalize w .snd)
    (λ { (x , lx , ux) i → x , lx , substRefl {B = H.isObservable} ux i })

  effects : (x y : D.O.ob) →
    Iso (D.O.Hom[ x , y ]) (P.apex [ point x , point y ])
  effects x y = iso (Functor.F-hom embed {x} {y}) (λ g → g .fst .snd)
    (λ { ((u , f) , match) → Σ≡Prop (P.unique (point x) (point y))
         (λ i → match (~ i) , f) }) (λ _ → refl)

  abstract-leg : S.Span.left (S.compose (asSpan U) (asSpan L)) ∘F embed ≡ D.Φ
  abstract-leg = Functor≡ (λ _ → refl) (λ _ → refl)

  concrete-leg : S.Span.right (S.compose (asSpan U) (asSpan L)) ∘F embed ≡
    S.Span.right (asSpan (U I∘ L))
  concrete-leg = Functor≡ (λ _ → refl) (λ _ → refl)

  total : S.Covers H.Φ → S.Covers B.Φ → S.Covers D.Φ
  total hi lo a with Generic.covers-left hi lo a
  ... | w , p with normalize w
  ... | z , q = z , cong (λ u → H.Φ ⟅ u .fst ⟆) q ∙ p

  cofull : S.Lifts H.Φ → S.Lifts B.Φ → S.Lifts D.Φ
  cofull hi lo x y h with Generic.lifts-left hi lo (embed ⟅ x ⟆) (embed ⟅ y ⟆) h
  ... | ((u , f) , match) , p =
    f , cong (Functor.F-hom H.Φ {(embed ⟅ x ⟆) .fst} {(embed ⟅ y ⟆) .fst}) (sym match) ∙ p
