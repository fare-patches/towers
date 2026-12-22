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
open import Towers.Implementation using (Implementation; Computation)
open import Cubical.Categories.Span.Relation using (LeftUnique)
open import Towers.Interpretability using (FaithfulInterpretability; StrongInterpretability; observationUnique)

module _ {ℓ} (X : Computation {ℓ}) where
  observe : Type ℓ → Implementation X X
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
