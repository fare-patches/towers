{-
  A machine can advance the program without stopping to observe it.
  Start at a realization point and allow the machine to run ahead.
  Once it has done enough fresh work, some prefix of the whole run
  must account for program progress. The remaining work becomes
  the new slack. This lets us stack bounds even when the two layers
  never observe at the same middle state.
-}
module Towers.Skew.Liveness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Bridge
open import Towers.Progress.Base using (Progress)
open import Towers.Test using (Test)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Categories.Span.Cospan using (module CospanMaps)

open import Towers.Skew.Base using (SkewImplementation)
open import Towers.Skew.Composition using (module Stack)

open Progress using (isProgress)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I

  -- The program can make progress while the machine keeps running.
  -- Only fresh work f counts toward the threshold. Some prefix of
  -- d ⋆ f must account for abstract progress, leaving the suffix e.
  SkewBoundedLiveness : Progress A ℓ → Progress C ℓ → Type ℓ
  SkewBoundedLiveness P Q = (r : R.ob) {c z : Category.ob C}
    (d : C [ R.concreteState r , c ]) (f : C [ c , z ]) → isProgress Q f →
    Σ[ y ∈ B.ob ] Σ[ g ∈ B.Hom[ realizeAt r , y ] ]
    Σ[ e ∈ C [ concreteState y , z ] ]
      ((d ⋆⟨ C ⟩ f) ≡ (concreteTransition g ⋆⟨ C ⟩ e)) ×
        isProgress P (abstractTransition g)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M) where
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    open Stack U L up down
    open CospanMaps M using (companion; companionCompanion)

  -- The upper layer accounts for a prefix of the middle run.
  -- Keep the rest t in the final bridge state. Neither layer
  -- needs to run further to reach an observation point.
  stackBoundedLiveness :
    (P : Progress A ℓ) (Q : Progress M ℓ) (R : Progress C ℓ) →
    SkewBoundedLiveness U P Q → SkewBoundedLiveness L Q R →
    SkewBoundedLiveness stack P R
  stackBoundedLiveness P Q R hi lo (s , r , d , _) prefix f rf
    with lo s prefix f rf
  ... | v , g , e , eq , q with hi r d (L.abstractTransition g) q
  ... | w , h , t , middle , p =
    (((w , v) , L.abstractState v) , companion t .snd) ,
    (((h , g) , cell .fst) , cell .snd) , e , eq , p
    where
    cell = Iso.inv (companionCompanion d t (U.concreteTransition h) (L.abstractTransition g)) middle
