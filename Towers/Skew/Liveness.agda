{-
  The concrete computation can advance the abstract computation
  without stopping for an observation. We start at a realization point.
  After enough new concrete work, some prefix of the whole run
  must account for abstract progress. The remaining work becomes
  the new slack. This lets us stack bounds even when the two layers
  never observe at the same intermediate state.

  Each layer supplies its bound once. The resulting bridge state
  need not be a realization point from which we could invoke the
  same guarantee again.
-}
module Towers.Skew.Liveness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Bridge
open import Towers.Liveness
open import Cubical.Data.Nat using (ℕ)
open import Towers.Test using (Test)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Categories.Span.Cospan using (module CospanMaps)

open import Towers.Skew.Base using (SkewImplementation)
open import Towers.Skew.Composition using (module Stack)

open Progress using (isProgress; transˡ)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I

  open FromPoints bridgeSpan realizeAt public

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M) where
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    open Stack U L up down
    open CospanMaps M using (companion; companionCompanion)

  -- The lower layer supplies intermediate progress. Prefixing it
  -- with the initial slack d still meets the upper layer's bound.
  -- The upper layer accounts for a prefix of that whole run.
  -- Keep the rest t in the final bridge state. Neither layer
  -- needs to run further to reach an observation point.
  stackBoundedLiveness :
    (P : Progress A ℓ) (Q : Progress M ℓ) (R : Progress C ℓ) →
    BoundedLiveness U P Q → BoundedLiveness L Q R →
    BoundedLiveness stack P R
  stackBoundedLiveness P Q R hi lo (s , r , d , _) f rf
    with lo s f rf
  ... | v , g , e , eq , q with hi r (d ⋆⟨ M ⟩ L.abstractTransition g)
    (transˡ Q d (L.abstractTransition g) q)
  ... | w , h , t , middle , p =
    (((w , v) , L.abstractState v) , companion t .snd) ,
    (((h , g) , cell .fst) , cell .snd) , e , eq , p
    where
    cell = Iso.inv (companionCompanion d t (U.concreteTransition h) (L.abstractTransition g)) middle

  -- Ask the upper layer how much intermediate work suffices for n,
  -- then the lower layer how much concrete work suffices for that.
  stackUniformLiveness :
    (F : ℕ → Progress A ℓ) (G : ℕ → Progress M ℓ) (H : ℕ → Progress C ℓ) →
    UniformLiveness U F G → UniformLiveness L G H →
    UniformLiveness stack F H
  stackUniformLiveness F G H hi lo n with hi n
  ... | m , u with lo m
  ... | k , l = k , stackBoundedLiveness (F n) (G m) (H k) u l
