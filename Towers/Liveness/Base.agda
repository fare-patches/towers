{-
  Can a machine keep making progress forever while its program
  makes none? Suppose the machine sends packets in batches and
  the program counts complete records. A batch may end halfway
  through a record.

  StrongLiveness asks for abstract progress at a boundary chosen
  from the supplied run. Liveness lets us account for an initial
  partial record and leave another for next time. The part left
  over is concrete slack. It can be an arbitrary transition here.

  We describe possible futures by their prefixes. The caller
  supplies the empty prefix and a way to extend each accepted
  prefix by a progressing step. Liveness.Trace proves that asking
  for a result for every such family and for every infinite trace
  give the same guarantee.
-}
module Towers.Liveness.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Progress.Base using (Progress)
open import Cubical.Categories.Span.Comma

open Progress using (isProgress)

module _ {ℓ} where
  module _ (C : Computation {ℓ}) (x : Category.ob C) where
    -- Membership may record which occurrence of a transition was reached.
    AcceptableFuture : Type (ℓ-suc ℓ)
    AcceptableFuture = ∀ {y} → C [ x , y ] → Type ℓ

    -- Every acceptable transition has a progressing extension that remains
    -- acceptable. A rooted family also accepts the identity.
    Productive : Progress C ℓ → AcceptableFuture → Type ℓ
    Productive progress acceptableFuture =
      ∀ {y} (f : C [ x , y ]) → acceptableFuture f →
      Σ[ z ∈ Category.ob C ] Σ[ g ∈ C [ y , z ] ]
        isProgress progress g × acceptableFuture (f ⋆⟨ C ⟩ g)

  module _ {A C : Computation {ℓ}} (I : Implementation A C) where
    open Implementation I
    Hit : Progress A ℓ → (x : B.ob) → AcceptableFuture C (concreteState x) → Type ℓ
    Hit progress x acceptableFuture =
      Σ[ y ∈ B.ob ] Σ[ f ∈ B.Hom[ x , y ] ]
        acceptableFuture (concreteTransition f) ×
        isProgress progress (abstractTransition {x} {y} f)

    StrongLiveness : Progress A ℓ → Progress C ℓ → Type (ℓ-suc ℓ)
    StrongLiveness abstractProgress concreteProgress =
      (x : B.ob) (acceptableFuture : AcceptableFuture C (concreteState x)) →
      acceptableFuture (Category.id C) →
      Productive C _ concreteProgress acceptableFuture →
      Hit abstractProgress x acceptableFuture

  -- Let the machine run on its own. If it keeps making concrete
  -- progress, the program must eventually make abstract progress
  -- without anyone having to stop the machine or request an observation.
  --
  -- The machine may already have gone further. The initial slack
  -- followed by some acceptable transition must factor into a run
  -- accounting for abstract progress followed by new concrete slack.
  Liveness : {A C : Computation {ℓ}} → Implementation A C →
    Progress A ℓ → Progress C ℓ → Type (ℓ-suc ℓ)
  Liveness {C = C} I = StrongLiveness (commaCompose I (idImpl C))
