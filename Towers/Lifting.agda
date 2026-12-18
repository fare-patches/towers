module Towers.Lifting where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
import Towers.Structural as Structural
open import Towers.Climbing
open import Towers.Spans
import Cubical.Categories.Span as S

module _ {ℓ} where

 module Lifting {A C : Category ℓ ℓ} (I : Implementation A C) where
  open View I hiding (IsPrefixComplete)
  open Properties I

  -- Local totality fixes both representatives.
  -- Like IsComplete, this supplies witnesses without truncation.
  SplitLocallyTotal = Structural.SplitLocallyTotal I

  -- Identities between equal meanings require transport in Cubical Agda.
  IsConvertible = (x y : O.ob) (p : Φ ⟅ x ⟆ ≡ Φ ⟅ y ⟆) →
    Σ[ f ∈ O.Hom[ x , y ] ] Functor.F-hom Φ {x} {y} f ≡
      subst (λ a → A [ Φ ⟅ x ⟆ , a ]) p (Category.id A)

  locallyTotal→convertible : SplitLocallyTotal → IsConvertible
  locallyTotal→convertible locallyTotal x y p =
    locallyTotal x y (subst (λ a → A [ Φ ⟅ x ⟆ , a ]) p (Category.id A))
  -- Local totality additionally supplies
  -- conversion between representations, with identity abstract effect.
  private
   whisker : ∀ {a b c} (f : A [ a , b ]) (p : b ≡ c) →
     (f ⋆⟨ A ⟩ subst (λ d → A [ b , d ]) p (Category.id A)) ≡
       subst (λ d → A [ a , d ]) p f
   whisker {a} {b} f = J (λ c p →
     (f ⋆⟨ A ⟩ subst (λ d → A [ b , d ]) p (Category.id A)) ≡
       subst (λ d → A [ a , d ]) p f)
     (cong (λ t → f ⋆⟨ A ⟩ t)
       (substRefl {B = λ d → A [ b , d ]} (Category.id A)) ∙
      Category.⋆IdR A f ∙ sym (substRefl {B = λ d → A [ a , d ]} f))

  complete-convertible→locallyTotal : IsCompleteForAllTransitions →
    IsConvertible → SplitLocallyTotal
  complete-convertible→locallyTotal comp convert x y h
    with comp x h tt*
  ... | z , f , _ , p , q with convert z y p
  ... | g , r = (f ⋆⟨ O ⟩ g) , (Functor.F-seq Φ {x} {z} {y} f g ∙
    cong (λ t → Functor.F-hom Φ {x} {z} f ⋆⟨ A ⟩ t) r ∙
    whisker (Functor.F-hom Φ {x} {z} f) p ∙ fromPathP q)

  totalLocallyTotal→completeForAllTransitions :
    SplitTotal × SplitLocallyTotal → IsCompleteForAllTransitions
  totalLocallyTotal→completeForAllTransitions (total , locallyTotal) x {a} h _
    with total a
  ... | y , p = subst (λ b → (u : A [ Φ ⟅ x ⟆ , b ]) →
      Σ[ z ∈ O.ob ] Σ[ f ∈ O.Hom[ x , z ] ] Unit* {ℓ} ×
        (Σ[ q ∈ Φ ⟅ z ⟆ ≡ b ] PathP (λ i →
          A [ Φ ⟅ x ⟆ , q i ]) (Functor.F-hom Φ {x} {z} f) u))
      p (λ u → let f , e = locallyTotal x y u in y , f , tt* , refl , e) h

  -- The two implications preserve totality. The choices of conversions
  -- and lifts need not be recovered by a round trip.
  decomposition :
    ((SplitTotal × SplitLocallyTotal) →
      SplitTotal × IsCompleteForAllTransitions × IsConvertible) ×
    ((SplitTotal × IsCompleteForAllTransitions × IsConvertible) →
      SplitTotal × SplitLocallyTotal)
  decomposition .fst w = w .fst ,
    totalLocallyTotal→completeForAllTransitions w ,
    locallyTotal→convertible (w .snd)
  decomposition .snd (t , c , v) = t , complete-convertible→locallyTotal c v

  -- Truncate each request separately. Truncating an entire lifting
  -- operation would still require a simultaneous choice of all lifts.
  module Mere where
   open import Towers.Structural using (IsTotal; IsLocallyTotal)
   open import Cubical.HITs.PropositionalTruncation as PT
     using (∥_∥₁; squash₁)

   Complete = (x : O.ob) {a : Category.ob A} (h : A [ Φ ⟅ x ⟆ , a ]) →
     ∥ Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ]
       Σ[ p ∈ Φ ⟅ y ⟆ ≡ a ] PathP (λ i → A [ Φ ⟅ x ⟆ , p i ])
         (Functor.F-hom Φ {x} {y} f) h ∥₁
   Conversion = (x y : O.ob) (p : Φ ⟅ x ⟆ ≡ Φ ⟅ y ⟆) →
     ∥ Σ[ f ∈ O.Hom[ x , y ] ] Functor.F-hom Φ {x} {y} f ≡
       subst (λ a → A [ Φ ⟅ x ⟆ , a ]) p (Category.id A) ∥₁

   mere-decomposition :
     (IsTotal I × IsLocallyTotal I →
       IsTotal I × Complete × Conversion) ×
     (IsTotal I × Complete × Conversion →
       IsTotal I × IsLocallyTotal I)
   mere-decomposition .fst (t , l) = t , complete ,
     λ x y p → l x y (subst (λ a → A [ Φ ⟅ x ⟆ , a ]) p (Category.id A))
     where
     complete : Complete
     complete x {a} h = PT.rec squash₁
       (λ { (y , p) → subst (λ b → (u : A [ Φ ⟅ x ⟆ , b ]) →
         ∥ Σ[ z ∈ O.ob ] Σ[ f ∈ O.Hom[ x , z ] ]
           Σ[ q ∈ Φ ⟅ z ⟆ ≡ b ] PathP (λ i → A [ Φ ⟅ x ⟆ , q i ])
             (Functor.F-hom Φ {x} {z} f) u ∥₁)
         p (λ u → PT.map (λ { (f , e) → y , f , refl , e }) (l x y u)) h })
       (t a)
   mere-decomposition .snd (t , c , v) = t , λ x y h → PT.rec squash₁
     (λ { (z , f , p , q) → PT.map
       (λ { (g , r) → (f ⋆⟨ O ⟩ g) , (Functor.F-seq Φ {x} {z} {y} f g ∙
         cong (λ a → Functor.F-hom Φ {x} {z} f ⋆⟨ A ⟩ a) r ∙
         whisker (Functor.F-hom Φ {x} {z} f) p ∙ fromPathP q) })
       (v z y p) }) (c x h)

  -- The thesis calls this weak completeness. The request h is a
  -- prefix of Φ(g) by factorization, with a simple suffix k.
  IsPrefixComplete : Test A → Type ℓ
  IsPrefixComplete = View.IsPrefixComplete I

  complete→prefix : (P : Test A) → (∀ {a} → P (Category.id A {a})) →
    IsCompleteForAllTransitions → IsPrefixComplete P
  complete→prefix P ids realize x h
    with realize x h tt*
  ... | y , g , _ , p , q = y , g , subst goal (λ i → p i , q i)
    (Category.id A , ids , sym (Category.⋆IdR A _))
    where
    goal : (Σ[ a ∈ Category.ob A ] A [ Φ ⟅ x ⟆ , a ]) → Type ℓ
    goal (a , u) = Σ[ k ∈ A [ a , Φ ⟅ y ⟆ ] ]
      P k × (Functor.F-hom Φ {x} {y} g ≡ (u ⋆⟨ A ⟩ k))

 module LiftingComposition {A M C : Category ℓ ℓ}
   (U : Implementation A M) (L : Implementation M C) where
  module H = Lifting U
  module B = Lifting L
  module D = Lifting (U I⋆ L)
  module Upper = View U
  module Lower = View L

  locally-total-compose : H.SplitLocallyTotal → B.SplitLocallyTotal →
    D.SplitLocallyTotal
  locally-total-compose = Structural.split-locally-total-compose U L

  -- An overshoot allowed by L must remain visible to U, and its
  -- interpretation must be allowed as extra work at the top.
  AcceptsOvershoot = Upper.Forward

  -- Apply recovery composition with the legs exchanged. Swapping
  -- the two factors reverses the path between middle states.
  module Dual = Composition (S.converseSpan L) (S.converseSpan U)
  ClosedOvershoot = Dual.BottomClosed

  prefix-compose : (P : Test A) (Q : Test M) →
    AcceptsOvershoot P Q → ClosedOvershoot P →
    H.IsPrefixComplete P → B.IsPrefixComplete Q → D.IsPrefixComplete P
  prefix-compose P Q accept closed hi lo ((x , y) , p) h
    with Dual.observable-compose {Q} {Q} {P} (λ _ s → s) closed lo hi
      accept ((y , x) , sym p) h
  ... | ((v , u) , q) , ((g , f) , e) , rest =
    ((u , v) , sym q) , ((f , g) , λ i → e (~ i)) , rest
