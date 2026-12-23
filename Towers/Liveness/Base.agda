{-
  Liveness means that "good things happen eventually".
  If the concrete computation keeps making progress,
  the abstract computation must eventually make progress too.

  We let the concrete computation run from a realization
  point. No one has to stop it or ask for an observation.
  By the time we check, the concrete computation may have advanced
  beyond the point of abstract progress.

  Liveness allows the concrete work after abstract progress to
  count as slack. StrongLiveness requires a concrete step boundary
  at which we can account for abstract progress exactly.
  StrongStepLiveness asks for one designated abstract step there.

  Grouping concrete instructions can hide such a boundary. If two
  instructions implement one abstract step, grouping three together
  hides the boundary after the second. Towers.Liveness.Atomic shows
  when we can recover it by splitting a transition into steps.

  None of these guarantees singles out the first event of interest or
  gives us a way to stop the concrete computation there.

  Towers.Liveness.Trace proves that productive families and
  infinite traces give equivalent formulations of these guarantees.
-}
module Towers.Liveness.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (idSpan)
open import Towers.Bridge
open import Towers.Test using (Test)
open import Towers.Liveness.Progress using (Progress)
open import Cubical.Categories.Span.Comma

open Progress using (isProgress; transˡ)

module _ {ℓ} where
  module _ (C : Computation {ℓ}) (x : Category.ob C) where
    -- We describe an execution by the finite prefixes it may reach.
    -- For a given trace, membership can supply the index at which a prefix ends, even
    -- when several prefixes have the same composite transition.
    AcceptablePrefixes : Type (ℓ-suc ℓ)
    AcceptablePrefixes = ∀ {y} → C [ x , y ] → Type ℓ

    -- A productive execution can take another designated step after
    -- every acceptable prefix and still stay within the family.
    -- The prefix itself may include many such steps.
    Productive : Test C → AcceptablePrefixes → Type ℓ
    Productive step acceptablePrefixes =
      ∀ {y} (f : C [ x , y ]) → acceptablePrefixes f →
      Σ[ z ∈ Category.ob C ] Σ[ g ∈ C [ y , z ] ]
        step g × acceptablePrefixes (f ⋆⟨ C ⟩ g)

  module _ {A C : Computation {ℓ}} (I : Bridge A C) where
    open Bridge I
    -- Exhibit a bridge run whose concrete transition belongs to the
    -- family and whose abstract transition accomplishes the goal.
    Accomplishment : Test A → (x : B.ob) → AcceptablePrefixes C (concreteState x) → Type ℓ
    Accomplishment goal x acceptablePrefixes =
      Σ[ y ∈ B.ob ] Σ[ f ∈ B.Hom[ x , y ] ]
        acceptablePrefixes (concreteTransition f) ×
        goal (abstractTransition {x} {y} f)

    -- Starting at x, consider any family containing the empty run
    -- and supplying another Q-step after each prefix. Some prefix
    -- in that family must admit a bridge run accomplishing P.
    StrongStepLivenessAt : Test A → Test C → B.ob → Type (ℓ-suc ℓ)
    StrongStepLivenessAt P Q x = (T : AcceptablePrefixes C (concreteState x)) →
      T (Category.id C) → Productive C _ Q T → Accomplishment P x T

-- Every bridge state can serve as a starting point in a straight
-- implementation. In a skew one, depart selects the realization points.
-- The end of the bridge run need serve neither crossing role.
module From {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
         {D : Type ℓ} (depart : D → Bridge.B.ob I) where
  open Bridge I

  -- The concrete execution chooses the steps. At some finite boundary
  -- the bridge must account for exactly one designated abstract step.
  -- Choose tests excluding identities when a step must do real work.
  StrongStepLiveness : Test A → Test C → Type (ℓ-suc ℓ)
  StrongStepLiveness a c = (r : D) → StrongStepLivenessAt I a c (depart r)

  -- The abstract transition may now encompass any amount of progress.
  -- Choosing isProgress Q as the concrete test requires the guarantee
  -- even when the caller groups steps into arbitrary progressing runs.
  StrongLiveness : Progress A ℓ → Test C → Type (ℓ-suc ℓ)
  StrongLiveness P = StrongStepLiveness (isProgress P)

  -- If each abstract step counts as progress, keep the same bridge
  -- run and the same concrete boundary. Only the goal changes.
  step→strong : (a : Test A) (c : Test C) (P : Progress A ℓ) →
    (∀ {x y} (f : A [ x , y ]) → a f → isProgress P f) →
    StrongStepLiveness a c → StrongLiveness P c
  step→strong a c P advances hit r T root more =
    let y , f , t , p = hit r T root more
    in y , f , t , advances (abstractTransition f) p

  -- Remember how far the concrete computation has run from r. A transition
  -- of the comma span accounts for the old slack followed by fresh
  -- work as a bridge run followed by new slack.
  withSlack = commaCompose I (idSpan C)

  -- At the start of the liveness argument the concrete computation
  -- may already have advanced from departure r to state c by d.
  Start = Σ[ rc ∈ D × Category.ob C ] C [ concreteState (depart (fst rc)) , snd rc ]

  -- Pair the bridge state at departure with that advance.
  start : Start → Bridge.B.ob withSlack
  start ((r , c) , d) = ((depart r , c) , d)

  -- If concrete progress continues, some prefix of the whole run
  -- accounts for abstract progress. It may end between two supplied
  -- boundaries. The remaining concrete work becomes the new slack.
  Liveness : Progress A ℓ → Progress C ℓ → Type (ℓ-suc ℓ)
  Liveness P Q = (s : Start) → StrongStepLivenessAt withSlack (isProgress P) (isProgress Q) (start s)
