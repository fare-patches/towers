module Towers.Spans where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory using (FullInclusion)
import Cubical.Categories.Span as S
open import Cubical.Categories.Span.Properties using (SpanIso)
open import Cubical.Categories.Span.Map using (SpanCat; SpanMap)
open import Cubical.Categories.Span.Inverse using (spanMapIso)
open import Cubical.WildCat.Base using (WildCatIso)
open import Cubical.Categories.Limits.Pullback.Path using (module PathPullback)
open import Towers.Implementation

module _ {ℓ} where
 open Impl {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ}

 asSpan : ∀ {A C} → Implementation A C → S.Span A C ℓ ℓ
 asSpan {C = C} I = S.span O Φ (FullInclusion C isObservable)
   where open Implementation _ _ I

 -- In the specialized composite the two middle states agree by construction.
 -- The general composite stores their equality and the matching effect.
 module Bridge {A M C : Category ℓ ℓ}
               (U : Implementation A M) (L : Implementation M C) where
  module H = Implementation _ _ U
  module B = Implementation _ _ L
  module D = Implementation _ _ (U I⋆ L)
  module P = PathPullback (S.Span.right (asSpan U)) B.Φ
  module Generic = S.SpanComposition S.split (asSpan U) (asSpan L)

  module Cone = P.Universal D.O

  -- Project the specialized composite to the two original domains.
  upper : Functor D.O H.O
  upper .Functor.F-ob (x , lx , ux) = (B.Φ ⟅ x , lx ⟆) , ux
  upper .Functor.F-hom {x , lx , _} {y , ly , _} =
    Functor.F-hom B.Φ {x , lx} {y , ly}
  upper .Functor.F-id {x , lx , _} = Functor.F-id B.Φ {x , lx}
  upper .Functor.F-seq {x , lx , _} {y , ly , _} {z , lz , _} =
    Functor.F-seq B.Φ {x , lx} {y , ly} {z , lz}

  lowerLeg : Functor D.O B.O
  lowerLeg .Functor.F-ob (x , lx , _) = x , lx
  lowerLeg .Functor.F-hom f = f
  lowerLeg .Functor.F-id = refl
  lowerLeg .Functor.F-seq _ _ = refl

  comparison : Cone.Cone
  comparison = upper , lowerLeg , Functor≡ (λ _ → refl) (λ _ → refl)

  embed : Functor D.O P.apex
  embed = Cone.pair comparison

  comparison-law : Cone.cone embed ≡ comparison
  comparison-law = Cone.β comparison

  point = Functor.F-ob embed

  -- Move the upper witness along the middle path, retaining its meaning.
  normalize : (w : P.Obj) → Σ[ z ∈ D.O.ob ] Functor.F-ob embed z ≡ w
  normalize (((m , um) , x) , p) =
    (x .fst , x .snd , subst H.isObservable p um) ,
    (λ i → ((p (~ i) , subst-filler H.isObservable p um (~ i)) , x) ,
           λ j → p (~ i ∨ j))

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

  abstract-leg :
    S.Span.left (S.composeSpan (asSpan U) (asSpan L)) ∘F embed ≡ D.Φ
  abstract-leg = Functor≡ (λ _ → refl) (λ _ → refl)

  concrete-leg : S.Span.right (S.composeSpan (asSpan U) (asSpan L)) ∘F embed ≡
    S.Span.right (asSpan (U I⋆ L))
  concrete-leg = Functor≡ (λ _ → refl) (λ _ → refl)

  -- Normalization changes the upper witness, leaving the lower arrow intact.
  project : Functor P.apex D.O
  project .Functor.F-ob w = normalize w .fst
  project .Functor.F-hom g = g .fst .snd
  project .Functor.F-id = refl
  project .Functor.F-seq _ _ = refl

  comparisonIso :
    SpanIso (asSpan (U I⋆ L)) (S.composeSpan (asSpan U) (asSpan L))
  comparisonIso .SpanIso.forward = embed
  comparisonIso .SpanIso.backward = project
  comparisonIso .SpanIso.retract = Functor≡ (Iso.ret objects) (λ _ → refl)
  comparisonIso .SpanIso.section = Functor≡ (Iso.sec objects)
    (λ { {x} {y} ((u , f) , match) → ΣPathPProp (P.unique x y)
         (λ i → match (~ i) , f) })
  comparisonIso .SpanIso.triangle₁ = abstract-leg
  comparisonIso .SpanIso.triangle₂ = concrete-leg

  comparisonMapIso :
    WildCatIso (SpanCat A C ℓ ℓ)
      (asSpan (U I⋆ L)) (S.composeSpan (asSpan U) (asSpan L))
  comparisonMapIso = spanMapIso comparisonIso

  total : S.SplitSurjectiveOb H.Φ → S.SplitSurjectiveOb B.Φ →
    S.SplitSurjectiveOb D.Φ
  total hi lo a =
    let w , p = Generic.covers₁ hi lo a
        back = WildCatIso.inv comparisonMapIso
    in (SpanMap.map back ⟅ w ⟆) , (λ i → SpanMap.leg₁ back i ⟅ w ⟆) ∙ p

  locallyTotal : S.SplitFull H.Φ → S.SplitFull B.Φ → S.SplitFull D.Φ
  locallyTotal hi lo x y h
    with Generic.lifts₁ hi lo (embed ⟅ x ⟆) (embed ⟅ y ⟆) h
  ... | ((u , f) , match) , p =
    f , cong (Functor.F-hom H.Φ {(upper ⟅ x ⟆)} {(upper ⟅ y ⟆)}) (sym match) ∙ p
