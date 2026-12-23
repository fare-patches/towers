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
  -- Attach an independent value of type D to each state.
  observe : Type ℓ → Bridge X X
  observe D = S.span (FullSubcategory X (λ _ → D))
    (FullInclusion X _) (FullInclusion X _)

module _ (X : Computation {ℓ-zero}) (x : Category.ob X) where
  -- The extra bit leaves transition recovery intact for fixed endpoints.
  faithful : FaithfulInterpretability (observe X Bool)
  -- The induced category inherits the original transitions.
  faithful _ _ = idEquiv _ .snd

  -- Distinct annotations never change the abstract state reported.
  agrees : LeftUnique (observe X Bool)
  -- The two projections forget exactly the same data.
  agrees _ _ p = p

  -- The concrete state cannot recover the annotation.
  notStrong : StrongInterpretability (observe X Bool) → ⊥
  -- Apply uniqueness at x to the two Boolean annotations.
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
    -- Turn Boolean negation into a loop of implementations by univalence.
    swap : observe X Bool ≡ observe X Bool
    swap = cong (observe X) (ua notEquiv)

    -- Follow the false annotation around a loop and read the result.
    act : observe X Bool ≡ observe X Bool → Bool
    act p = transport (λ i → Category.ob (S.Span.apex (p i))) (x , false) .snd

  -- Equality of implementations can itself carry information.
  notSetImplementations : isSet (Bridge X X) → ⊥
  -- A constant loop preserves false, whereas swap changes it to true.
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

    -- Replace every type annotation by D while retaining each run.
    choose : Type₀ → SpanMap T T
    choose D .SpanMap.map .Functor.F-ob (y , _) = y , D
    choose D .SpanMap.map .Functor.F-hom f = f
    choose D .SpanMap.map .Functor.F-id = refl
    choose D .SpanMap.map .Functor.F-seq _ _ = refl
    choose D .SpanMap.leg₁ = Functor≡ (λ _ → refl) (λ _ → refl)
    choose D .SpanMap.leg₂ = Functor≡ (λ _ → refl) (λ _ → refl)

    -- Negate the chosen Boolean annotation along a loop of comparisons.
    swap : choose Bool ≡ choose Bool
    swap = cong choose (ua notEquiv)

    -- Follow a value through the chosen types along the loop.
    act : choose Bool ≡ choose Bool → Bool
    act p = transport (λ i → (SpanMap.map (p i) ⟅ x , Bool ⟆) .snd) false

  -- Even equality of comparisons can carry information.
  notSetComparisons : isSet (SpanMap T T) → ⊥
  -- Distinguish swap from the constant loop by their action on false.
  notSetComparisons set = true≢false
    (sym (uaβ notEquiv false) ∙ cong act (set _ _ swap refl) ∙
     transportRefl false)

-- Even a unique immediate observation can miss a loop of bridge
-- states. Let B carry an extra type, ignored by both legs. At every
-- crossing we choose Bool. The concrete computation determines the crossing point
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
    -- Fix both kinds of crossing at Bool, leaving the other types in B.
    fixed : Skew.SkewImplementation X X
    fixed .bridgeSpan = observe X Type₀
    fixed .ObservationPoint = Category.ob X
    fixed .RealizationPoint = Category.ob X
    fixed .observeAt y = y , Bool
    fixed .realizeAt y = y , Bool

  -- The unused types do not obstruct strong interpretation.
  strongWithUnusedType : SkewInterpretability.StrongInterpretability fixed (noSlack X)
  -- On crossing points the concrete state map and the run maps are identities.
  strongWithUnusedType =
    uniqueImmediateObservation fixed (λ _ _ → idEquiv _ .snd) ,
    λ _ _ → idEquiv _ .snd

  -- The inclusion nevertheless misses a loop of the observed bridge state.
  noFullEmbedding : FullEmbedding (O.include fixed) → ⊥
  -- Negation changes false to true, but a path coming from an
  -- observation point transports in the constant type Bool.
  noFullEmbedding (emb , _) with emb x x .isEquiv.equiv-proof (λ i → x , ua notEquiv i) .fst
  ... | p , e = true≢false
    (sym (uaβ notEquiv false) ∙
     cong (λ q → transport (λ i → snd (q i)) false) (sym e) ∙
     transportRefl false)
