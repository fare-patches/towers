{-
  Liveness: "good things happen eventually"
  If the concrete computation makes enough progress, then
  the abstract computation will make progress, too.
  The progress is evidenced by the new concrete computation
  being in the future of a realization of an abstract transition
  that experienced progress from the previous abstract state.

  Now Liveness by itself does not allow you to stop precisely
  at a point of interest where some atomic progress event happened:
  it only requires the abstract progress to have happened in the past.
  Once you experience it, you may request the concrete computation to stop,
  and observe from there; but you may then be well past the point of interest.
  To stop at a precise moment in the progress, you need StrongLiveness,
  and a straight implementation (a skew implementation won't do).

  StrongLiveness asks for abstract progress at a boundary chosen
  from the supplied run, which in straight implementations allows you
  to stop at the precise concrete transition that triggered your interest.

  Liveness.Trace proves that asking for a result for every productive family
  and asking for one for every infinite trace give the same guarantee.
-}
module Towers.Straight.Liveness.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Straight.Base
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

  module _ {A C : Computation {ℓ}} (I : StraightImplementation A C) where
    open Bridge I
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
  Liveness : {A C : Computation {ℓ}} → StraightImplementation A C →
    Progress A ℓ → Progress C ℓ → Type (ℓ-suc ℓ)
  Liveness {C = C} I = StrongLiveness (commaCompose I (idImpl C))
