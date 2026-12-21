{-
  Give every observation an extra bit. Both witnesses report the
  same state. Fix either bit at each end and the transition itself
  is the unique lift. Interpretability is strong, but the unused
  bit prevents it from being canonical. Unlike the choice of lag
  in Examples.Canonical, forgetting this bit never changes the
  abstract state or transition.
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
open import Towers.Structural using (Injectivity)
open import Towers.Interpretability using (StrongInterpretability; CanonicalInterpretability; observationUnique)

module _ {ℓ} (X : Computation {ℓ}) where
  observe : Type ℓ → Implementation X X
  observe D = S.span (FullSubcategory X (λ _ → D))
    (FullInclusion X _) (FullInclusion X _)

module _ (X : Computation {ℓ-zero}) (x : Category.ob X) where
  strong : StrongInterpretability (observe X Bool)
  strong _ _ = idEquiv _ .snd

  agrees : Injectivity (observe X Bool)
  agrees _ _ p = p

  notCanonical : CanonicalInterpretability (observe X Bool) → ⊥
  notCanonical h = true≢false
    (λ i → observationUnique (observe X Bool) (h .fst) x
      ((x , true) , refl) ((x , false) , refl) i .fst .snd)
