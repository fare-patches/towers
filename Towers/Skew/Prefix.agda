{-
  Can we absorb the lag into the implementation? Suppose that from
  every concrete state we can advance a little and then observe
  the abstract computation. We can include the advance in the
  answer. Each concrete state gets a pair consisting of a transition
  to a safe point and an observation there.
  We prove that this preserves exactly the choices we had before.
  The same trick works for realization.

  Suppose a debugger can read local variables only between statements.
  We interrupt the machine halfway through an assignment. Ask where
  to find the new value of x. The answer might be “finish the store,
  then read stack slot 3”. We have an answer for the point where we
  stopped, even though we still have to do some work to get the value.

  Why compose with the identity implementation? It lets us name the
  point where we stopped. A pullback would require the debugger to
  read the variables at that very point. A comma category lets us
  supply a transition from there to a point where it can read them.
  We keep that transition, the lag, and check it against the budget S.

  For states this turns totality after a lag into ordinary split
  totality. For transitions it turns Observability into Strong
  Realizability in the reverse direction, restricted to starts with
  identity lag. S must admit identities. Even if S admits every
  transition, allowing arbitrary starting lags can break the result
  (Towers.Counterexamples.BranchChoice).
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
open import Towers.Comma using (restrictedCommaCompose)
open import Towers.Skew.Totality

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (S : Test A) where
  -- The identity layer remembers the input a. The prefix goes from
  -- a to the input of an original witness x and must pass S. It advances
  -- the abstract computation when we realize and the concrete computation
  -- when we instantiate I below with the observation span.
  prefixed : Implementation A C
  prefixed = restrictedCommaCompose (idImpl A) I S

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

  -- TotalAfter asks how to advance and which witness to use next.
  -- SplitTotal asks for a witness right here. In prefixed, that
  -- witness contains both answers. Repackaging them is reversible.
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

-- What did the concrete computation do since our last observation?
--
-- Turn I around. A concrete transition f is now the request, and we must
-- answer with an abstract transition. Suppose f stops halfway through
-- the assignment. The debugger finishes the store (k) and reports the
-- whole assignment (g records how the two observations are related).
-- How can that answer match f exactly when we ran an extra instruction?
--
-- The destination in P represents the point where f stopped. It stores
-- k as the prefix to the next observation. Thus the request is exactly
-- f, while the concrete effect of g is f followed by k. The same k is
-- a suffix of the execution and a prefix to the observation.
--
-- We must start with no branch already chosen. Suppose a can go to
-- either b or c and the branches never meet. A witness at a that
-- already promises to go to b cannot honor a request to go to c.
-- See arbitraryStartsFail in Towers.Counterexamples.BranchChoice.

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (S : Test C) (ids : ∀ {c} → S (Category.id C {c})) where
  private
    -- Here P takes requests in C and answers in A. Its first projection
    -- records exactly the requested concrete transition f. The second
    -- records the change g of observations, including recovery.
    P = prefixed (converseSpan I) S
    module V = View I
    module C = Category C

  -- Keep the original observation x. The hypothesis ids lets us
  -- use the identity as its prefix without spending any steps.
  exactPoint : V.O.ob → View.O.ob P
  exactPoint x = (((V.concrete x , x) , C.id) , ids)

  -- Start at exactPoint x, with identity lag. Lift any concrete transition
  -- f ending at z. Its destination in P records how to continue
  -- from z to an observation. S tests that continuation.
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
  -- equation from the square together to recover the requested transition.
  strongRealizabilityFromObservations→observable :
    StrongRealizabilityFromObservations → Observability I S
  strongRealizabilityFromObservations→observable liftTransition x {z} f with liftTransition x f
  ... | (((w , y) , k) , sk) , ((h , g) , square) , _ , p , q =
    y , g , subst (λ (a : Σ[ b ∈ C.ob ] C [ V.concrete x , b ]) →
      Σ[ d ∈ C [ a .fst , V.concrete y ] ]
        S d × (V.effect g ≡ a .snd C.⋆ d))
      (λ i → p i , q i) (k , sk , sym (C.⋆IdL (V.effect g)) ∙ square)
