{-
  A caller can submit two edits separately or batch them into one
  request. StrongRealizabilityForAllTransitions lets us implement
  either request exactly. A delta lens on the abstract leg also
  guarantees that batching yields the same bridge run and ends
  at the same bridge state. An empty edit leaves both sides alone.

  The abstract leg reads a bridge run as an edit. The concrete leg
  tells us how to carry it out. The lens laws concern the choice of
  bridge run, so they apply even when the concrete computation
  cannot distinguish two ways of carrying out an edit.

  When abstract states form a set, this is Clarke’s definition
  on the abstract leg ("Lifting twisted coreflections against
  delta lenses", 2024, Definition 2.2). In Cubical Agda
  an exact lift includes a path identifying its abstract endpoint
  with the requested one. We use that path to start the next edit.
  When states form a set, any two such paths agree.
  See Towers.Examples.DeltaLens for a bridge on which no choice
  of exact realizations can satisfy both additional laws.
-}
module Towers.Appendix.DeltaLens where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Towers.Straight.Base
open import Towers.Straight.Realizability using
  (StrongRealizabilityForAllTransitions; strongRealizabilityForAllTransitionsId)

-- Separate the two laws so we can ask which one fails for a strategy.
module Strategy {ℓ} {A C : Computation {ℓ}} (I : StraightImplementation A C)
                (realize : StrongRealizabilityForAllTransitions I) where
  open StraightImplementation I

  -- Compare the returned states and runs together, without comparing
  -- the proofs that they implement the request.
  chosen : (x : B.ob) {a : Category.ob A} → A [ abstractState x , a ] →
    Σ[ y ∈ B.ob ] B [ x , y ]
  chosen x f = let y , h , _ = realize x f tt* in y , h

  -- Run g from the bridge state returned for f. Its abstract state
  -- equals the source of g by the endpoint path p supplied for f.
  successive : (x : B.ob) {a b : Category.ob A} →
    A [ abstractState x , a ] → A [ a , b ] → Σ[ z ∈ B.ob ] B [ x , z ]
  successive x {b = b} f g =
    let y , h , _ , p , _ = realize x f tt*
        z , k = chosen y (subst (λ a → A [ a , b ]) (sym p) g)
    in z , h ⋆⟨ B ⟩ k

  -- Batching preserves the endpoint and the run, even if we make
  -- no assumption about the answer to an empty request.
  PreservesComposition : Type ℓ
  PreservesComposition = (x : B.ob) {a b : Category.ob A}
    (f : A [ abstractState x , a ]) (g : A [ a , b ]) →
    chosen x (f ⋆⟨ A ⟩ g) ≡ successive x f g

record DeltaLens {ℓ} {A C : Computation {ℓ}} (I : StraightImplementation A C) : Type ℓ where
  open StraightImplementation I

  field
    -- DL1. The chosen run projects to the requested abstract edit.
    realize : StrongRealizabilityForAllTransitions I

  open Strategy I realize public

  field
    -- DL2. An empty request does nothing.
    identity : (x : B.ob) → chosen x (Category.id A) ≡ (x , Category.id B)

    -- DL3. Splitting a request preserves the entire bridge run.
    composition : PreservesComposition

-- In the identity implementation every request serves as its own lift.
deltaLensId : ∀ {ℓ} (A : Computation {ℓ}) → DeltaLens (idImpl A)
deltaLensId A .DeltaLens.realize = strongRealizabilityForAllTransitionsId A
deltaLensId A .DeltaLens.identity x = refl
deltaLensId A .DeltaLens.composition x {b = b} f g i =
  b , f ⋆⟨ A ⟩ (sym (transportRefl g) i)
