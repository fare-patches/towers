{-
  If we must advance to a safe point before observing a concrete
  state, we can record how to get there as part of the observation.
  We prove that this preserves exactly the choices available to us.
  The same holds for realizing an abstract state. For a whole run,
  we can also recover Observability, provided we start at an actual
  observation with no advance already chosen.

  Suppose a debugger stops one instruction short of a safe point.
  That instruction is the last part of the run the debugger reports,
  but the first thing it must do from the interrupted state. Thus
  the same instruction is a suffix of the run and a prefix to the
  observation. At a branch, choosing that instruction in advance
  could prevent us from accounting for a run down the other branch.

  We attach the prefix by comma composition with the identity span.
  Choosing a witness after an allowed prefix is equivalent to choosing
  a witness of this enlarged span at the original state (split totality).
  For transitions, Observability amounts to lifting every concrete run
  from a witness whose stored prefix is the identity. We prove both
  implications for this restricted form of Strong Realizability.
-}
module Towers.Skew.Prefix where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Structural using (SplitTotal; SplitSurjective)
open import Towers.Observation.Base using (Observability)
open import Towers.Realizability.Base using (Realization)
open import Towers.Skew.Base
open import Towers.Comma using (commaComposeWithLag)
open import Towers.Skew.Totality

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (S : Test A) where
  -- Read I from A to C. A witness at a now includes a transition
  -- from a to the input state of an original witness x, together
  -- with evidence that the transition passes S.
  prefixed : Implementation A C
  prefixed = commaComposeWithLag (idImpl A) I S

  private
    open View I
    module P = View prefixed
    open Iso

    step : Category.ob A → Category.ob A → Type ℓ
    step a b = Σ[ f ∈ A [ a , b ] ] S f

    module _ (a : Category.ob A) where
      -- In direct, f starts at a and ends at the A-state of x.
      -- AfterPrefix names its target separately (see afterPrefixIso
      -- in Skew.Totality). The fiber below names its source separately.
      direct = Σ[ x ∈ O.ob ] step a (φ ⟅ x ⟆)

      -- The stored prefix f starts at b. Use the path p from b to a
      -- to transport both f and its evidence sf to the requested source.
      source : Iso (fiber (Functor.F-ob P.φ) a) direct
      source .fun ((((b , x) , f) , sf) , p) =
        x , subst (λ z → step z (φ ⟅ x ⟆)) p (f , sf)
      source .inv (x , f , sf) = (((a , x) , f) , sf) , refl
      source .sec (x , d) i =
        x , substRefl {B = λ z → step z (φ ⟅ x ⟆)} d i
      source .ret ((((b , x) , f) , sf) , p) i =
        let d = subst-filler (λ z → step z (φ ⟅ x ⟆)) p (f , sf) (~ i)
        in (((p (~ i) , x) , d .fst) , d .snd) , λ j → p (~ i ∨ j)

  -- Convert both descriptions to direct at each input state.
  totalAfterEquiv : TotalAfter I S ≃ SplitTotal prefixed
  totalAfterEquiv = equivΠCod λ a →
    isoToEquiv (compIso (afterPrefixIso I S a) (invIso (source a)))

-- Read both spans in the implementation direction A → C.
-- Realization chooses a witness for each abstract input. Observation
-- chooses one for each concrete input, hence surjectivity once we
-- turn the prefixed observation span around.
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation

  realizationEquiv : (S : Test A) →
    TotalRealization I S ≃ SplitTotal (prefixed (realize I) S)
  realizationEquiv = totalAfterEquiv (realize I)

  observationEquiv : (S : Test C) →
    TotalObservation I S ≃
    SplitSurjective (converseSpan (prefixed (observe I) S))
  observationEquiv = totalAfterEquiv (observe I)

-- For effects, start at the actual observation. Starting with a
-- nonidentity lag could already commit us to a different branch.
module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (S : Test C) (ids : ∀ {c} → S (Category.id C {c})) where
  private
    P = prefixed (converseSpan I) S
    module V = View I
    module C = Category C

  -- Keep the original observation x. The hypothesis ids lets us
  -- use the identity as its prefix without spending any steps.
  exactPoint : V.O.ob → View.O.ob P
  exactPoint x = (((V.concrete x , x) , C.id) , ids)

  -- Lift any run f ending at z. Its destination in P records how
  -- to continue from z to an observation. S tests that continuation.
  -- Unit* imposes no further test on the resulting abstract transition.
  StrongRealizabilityFromObservations : Type ℓ
  StrongRealizabilityFromObservations = (x : V.O.ob) {z : C.ob}
    (f : C [ V.concrete x , z ]) →
    Realization P (λ _ → Unit* {ℓ}) (exactPoint x) f

  -- Recovery k reaches observation y and passes S by sk. The concrete
  -- effect of g is f followed by k. This equality eq supplies the
  -- commuting square from the identity prefix at x to k at z.
  observable→strongRealizabilityFromObservations :
    Observability I S → StrongRealizabilityFromObservations
  observable→strongRealizabilityFromObservations obs x {z} f with obs x f
  ... | y , g , k , sk , eq =
    (((z , y) , k) , sk) ,
    ((f , g) , C.⋆IdL (V.effect g) ∙ eq) , tt* , refl , refl

  -- The lift returns h ending at w, with paths p and q identifying
  -- w and h with z and f. Transport k, its test evidence and the
  -- equation from the square together to recover the requested run.
  strongRealizabilityFromObservations→observable :
    StrongRealizabilityFromObservations → Observability I S
  strongRealizabilityFromObservations→observable liftRun x {z} f with liftRun x f
  ... | (((w , y) , k) , sk) , ((h , g) , square) , _ , p , q =
    y , g , subst (λ (a : Σ[ b ∈ C.ob ] C [ V.concrete x , b ]) →
      Σ[ d ∈ C [ a .fst , V.concrete y ] ]
        S d × (V.effect g ≡ a .snd C.⋆ d))
      (λ i → p i , q i) (k , sk , sym (C.⋆IdL (V.effect g)) ∙ square)
