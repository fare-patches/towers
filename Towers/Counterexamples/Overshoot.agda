{-
  Totality alone cannot make prefix completeness compose by pullback.
  The staggered variant can fail even for the identity on a fork.
-}
module Towers.Counterexamples.Overshoot where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test
open import Towers.Completeness.Base using (PrefixCompleteness)
open import Towers.Observation.Base using (Observability)
open import Towers.Examples.StaggeredPrefixCompleteness
  using (StaggeredPrefixCompleteness)
open import Towers.Examples.Fixtures.Chain
open import Towers.Examples.Overshoot using (module Setup)
open Setup

-- The lower layer can overshoot b to c. No suffix from c reaches
-- either upper observation, even if every suffix counts as simple.
upperNotObservable : (simple : Test M) → Observability upper simple → ⊥
upperNotObservable simple observe with observe (b , tt) {c} ≤-sucℕ
... | (a , _) , _ , s , _ = ¬-<-zero s
... | (b , _) , _ , s , _ = <-irrefl s
... | (c , ()) , _

compositeFails : PrefixCompleteness (upper I⋆ lower) → ⊥
compositeFails pc with pc (((a , tt) , a) , refl) {b , tt} zero-≤
... | (((z , oz) , y) , p) , ((_ , (_ , r)) , _) , k , _ =
  impossible z oz k (subst (λ w → 1 ≤ rank w) (sym p) r)
  where
  impossible : (w : Point) → visible w → 1 ≤ height w → 1 ≤ rank w → ⊥
  impossible a _ h _ = ¬-<-zero h
  impossible b _ _ h = ¬-<-zero h
  impossible c () _ _

-- Reverse the bottom fork. Having already gone from c to a prevents
-- honoring the request c → b, even with unrestricted overshoot.
identityFails : StaggeredPrefixCompleteness (idImpl (bottom ^op))
  (λ _ → Unit) → ⊥
identityFails pc with pc a {c} {b} (end a , endRank a) tt (end b , endRank b)
... | a , _ , (_ , r) , _ = ¬-<-zero r
... | b , (p , _) , _ = ¬-<-zero p
... | c , (p , _) , _ = ¬-<-zero (≤-trans ≤-sucℕ p)
