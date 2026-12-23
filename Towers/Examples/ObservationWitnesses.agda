{-
  Give every observation an extra bit. Both witnesses report the
  same state. Fix either bit at each end and the transition itself
  is the unique lift. This gives faithful interpretability. The bit
  defeats strong interpretability because the state cannot tell us
  which bit we used. Unlike the slack in Examples.ObservationPolicies,
  this bit never changes the abstract state or transition.
-}
module Towers.Examples.ObservationWitnesses where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; true≢false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Instances.FullSubcategory
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Sigma
import Cubical.Categories.Span as S
open import Towers.Bridge using (Bridge; Computation)
open import Cubical.Categories.Span.Relation using (LeftUnique)
open import Towers.Straight.Interpretability using (FaithfulInterpretability; StrongInterpretability; observationUnique)

module _ {ℓ} (X : Computation {ℓ}) where
  observe : Type ℓ → Bridge X X
  observe D = S.span (FullSubcategory X (λ _ → D))
    (FullInclusion X _) (FullInclusion X _)

module _ (X : Computation {ℓ-zero}) (x : Category.ob X) where
  faithful : FaithfulInterpretability (observe X Bool)
  faithful _ _ = idEquiv _ .snd

  agrees : LeftUnique (observe X Bool)
  agrees _ _ p = p

  notStrong : StrongInterpretability (observe X Bool) → ⊥
  notStrong h = true≢false
    (λ i → observationUnique (observe X Bool) (h .fst) x
      ((x , true) , refl) ((x , false) , refl) i .fst .snd)

{-
  An unused bit makes no difference to the computation, but swapping
  its values gives a nontrivial loop of implementations. Thus the
  type of implementations need not be a set. The same issue arises
  for comparisons that choose extra witness data.
-}
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Data.Bool using (notEquiv)

module _ (X : Computation {ℓ-zero}) (x : Category.ob X) where
  private
    swap : observe X Bool ≡ observe X Bool
    swap = cong (observe X) (ua notEquiv)

    act : observe X Bool ≡ observe X Bool → Bool
    act p = transport (λ i → Category.ob (S.Span.apex (p i))) (x , false) .snd

  notSetImplementations : isSet (Bridge X X) → ⊥
  notSetImplementations set = true≢false
    (sym (uaβ notEquiv false) ∙ cong act (set _ _ swap refl) ∙
     transportRefl false)

-- The same obstruction occurs one dimension higher. A comparison can
-- choose a type as its output witness, keeping every state and transition fixed.
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Map using (SpanMap)
module _ (X : Computation {ℓ-suc ℓ-zero}) (x : Category.ob X) where
  private
    T = observe X Type₀

    choose : Type₀ → SpanMap T T
    choose D .SpanMap.map .Functor.F-ob (y , _) = y , D
    choose D .SpanMap.map .Functor.F-hom f = f
    choose D .SpanMap.map .Functor.F-id = refl
    choose D .SpanMap.map .Functor.F-seq _ _ = refl
    choose D .SpanMap.leg₁ = Functor≡ (λ _ → refl) (λ _ → refl)
    choose D .SpanMap.leg₂ = Functor≡ (λ _ → refl) (λ _ → refl)

    swap : choose Bool ≡ choose Bool
    swap = cong choose (ua notEquiv)

    act : choose Bool ≡ choose Bool → Bool
    act p = transport (λ i → (SpanMap.map (p i) ⟅ x , Bool ⟆) .snd) false

  notSetComparisons : isSet (SpanMap T T) → ⊥
  notSetComparisons set = true≢false
    (sym (uaβ notEquiv false) ∙ cong act (set _ _ swap refl) ∙
     transportRefl false)

-- Even a unique immediate observation can miss a loop of bridge
-- states. Let B carry an extra type, ignored by both legs. At every
-- crossing we choose Bool. The machine determines the crossing point
-- exactly, but swapping the two bits gives a loop in B that cannot
-- come from a loop of observation points.
import Towers.Skew.Base as Skew
import Towers.Skew.Interpretability as SkewInterpretability
open import Towers.Straight.AsSkew using (uniqueImmediateObservation)
open import Towers.Test using (noSlack)
open import Towers.Appendix.ObservationEmbedding using (FullEmbedding)
open import Cubical.Foundations.Equiv using (isEquiv)

module _ (X : Computation {ℓ-suc ℓ-zero}) (x : Category.ob X) where
  open Skew.SkewImplementation hiding (observe)

  private
    fixed : Skew.SkewImplementation X X
    fixed .bridgeSpan = observe X Type₀
    fixed .ObservationPoint = Category.ob X
    fixed .RealizationPoint = Category.ob X
    fixed .observeAt y = y , Bool
    fixed .realizeAt y = y , Bool

  strongWithUnusedType : SkewInterpretability.StrongInterpretability fixed (noSlack X)
  strongWithUnusedType =
    uniqueImmediateObservation fixed (λ _ _ → idEquiv _ .snd) ,
    λ _ _ → idEquiv _ .snd

  noFullEmbedding : FullEmbedding (O.include fixed) → ⊥
  noFullEmbedding (emb , _) with emb x x .isEquiv.equiv-proof (λ i → x , ua notEquiv i) .fst
  ... | p , e = true≢false
    (sym (uaβ notEquiv false) ∙
     cong (λ q → transport (λ i → snd (q i)) false) (sym e) ∙
     transportRefl false)
