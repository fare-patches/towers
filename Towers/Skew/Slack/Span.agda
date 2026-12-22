{-
  Can we absorb the slack into the implementation? Suppose that from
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
  We keep that transition, the slack, and check it against the budget S.

  For states this turns totality after slack into ordinary split
  totality. For transitions it turns Observability into Strong
  Realizability in the reverse direction when we start with an
  observation at the current safe point. S must admit doing nothing.
  Even if S admits every transition, committing to a later observation
  before we know the request can break the result
  (Towers.Counterexamples.BranchChoice).
-}
module Towers.Skew.Slack.Span where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Categories.Span.Base using (converseSpan; idSpan)
open import Towers.Structural using (SplitTotal; SplitSurjective)
open import Towers.Observation.Base using (Observability)
open import Towers.Realizability.Base using (Realization)
open import Towers.Skew.Pair
open import Towers.Comma using (restrictedCommaCompose)
open import Towers.Skew.Totality

module _ {ℓ} {A C : Computation {ℓ}} (I : Journey A C) where
  -- Compose with the identity after I. The original witness x
  -- supplies the starting state of the slack in C.
  -- (((x , c) , d) , sd) records how we got from that state to c.
  -- For a lower observation this is the advance from the bytecode
  -- state it reports to one the upper debugger may be able to read.
  -- If we can stop at c, we can also record a later stop by
  -- appending the transition from c, provided the longer slack fits.
  -- With unrestricted slack transitions the output leg is the free opfibration
  -- on the original output leg, dual to withSlack below.
  withOutputSlack : Test C → Journey A C
  withOutputSlack T = restrictedCommaCompose I (idSpan C) T

module _ {ℓ} {A C : Computation {ℓ}} (I : Journey A C)
         (S : Test A) where
  -- Read (((a , x) , p) , sp) as a record. The left state is a.
  -- The original witness x supplies the right state. The slack p goes
  -- from a to the left state of x, and sp shows that p passes S.
  -- A change of witness advances a and x together. Following the
  -- old slack before advancing must agree with following the new slack
  -- afterwards. The restricted comma supplies this commuting square.
  --
  -- Compose with the identity before I to remember the input a. The prefix goes from
  -- a to the input of an original witness x and must pass S. It advances
  -- the abstract computation when we realize and the concrete computation
  -- when we instantiate I below with the observation span.
  --
  -- Suppose we know how to reach a safe point from b. Given a
  -- transition from a to b, prepend it to get a plan from a to
  -- the same safe point. With a budget, the longer plan may fail
  -- the test even when both pieces separately pass it.
  --
  -- With unrestricted slack transitions (one trivial proof per transition),
  -- the input leg is the free fibration on the original input leg
  -- (Buckley2014, §1.1). The commuting square above records how
  -- the new plan relates to the old one. We do not assume this
  -- universal property for restricted slack transitions.
  withSlack : Journey A C
  withSlack = restrictedCommaCompose (idSpan A) I S

  -- If we are already at a safe point, we need no advance. This is
  -- how insertLeft in Skew.Slack.Properties inserts an identity layer.
  alreadySafe : (∀ {a} → S (Category.id A {a})) →
    Journey.W.ob I → Journey.W.ob withSlack
  alreadySafe ids x =
    (((Journey.homeState I x , x) , Category.id A) , ids)

  private
    open Journey I
    module P = Journey withSlack
    open Iso

    step : Category.ob A → Category.ob A → Type ℓ
    step a b = Σ[ f ∈ A [ a , b ] ] S f

    module _ (a : Category.ob A) where
      -- DirectPrefix fixes both endpoints. The fiber names the
      -- source b separately. Transport f and its evidence sf from
      -- b to a along p. afterPrefixIso handles the other endpoint.
      source : Iso (fiber (Functor.F-ob P.homeLeg) a) (DirectPrefix I S a)
      source .fun ((((b , x) , f) , sf) , p) =
        x , subst (λ z → step z (homeState x)) p (f , sf)
      source .inv (x , f , sf) = (((a , x) , f) , sf) , refl
      source .sec (x , d) i =
        x , substRefl {B = λ z → step z (homeState x)} d i
      source .ret ((((b , x) , f) , sf) , p) i =
        let d = subst-filler (λ z → step z (homeState x)) p (f , sf) (~ i)
        in (((p (~ i) , x) , d .fst) , d .snd) , λ j → p (~ i ∨ j)

  -- TotalAfter asks how to advance and which witness to use next.
  -- SplitTotal asks for a witness right here. In withSlack, that
  -- witness contains both answers. Repackaging them is reversible.
  -- At each input, source and afterPrefixIso identify the stored
  -- plan with Skew.Slack.After applied to the original witnesses.
  -- Thus alreadySafe corresponds to now. See Skew.Slack for bind.
  totalAfterEquiv : TotalAfter I S ≃ SplitTotal withSlack
  totalAfterEquiv = equivΠCod λ a →
    isoToEquiv (compIso (afterPrefixIso I S a) (invIso (source a)))

-- Read both spans in the implementation direction A → C.
-- Realization chooses a witness for each abstract input. Observation
-- chooses one for each concrete input, hence surjectivity once we
-- turn the observation span around after absorbing the slack.
module _ {ℓ} {A C : Computation {ℓ}} (I : CrossingPair A C) where
  open CrossingPair

  realizationEquiv : (S : Test A) →
    TotalRealization I S ≃ SplitTotal (withSlack (realize I) S)
  realizationEquiv = totalAfterEquiv (realize I)

  observationEquiv : (S : Test C) →
    TotalObservation I S ≃
    SplitSurjective (converseSpan (withSlack (observe I) S))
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
-- f, while the concrete transition of g is f followed by k. The same k is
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
    P = withSlack (converseSpan I) S
    module V = Implementation I
    module C = Category C

  -- Use the observation x we have here. Only the start must be
  -- a safe point. For any concrete transition f ending at z, its
  -- lift in P records how to reach an observation from z within S.
  -- Unit* imposes no further test on the resulting abstract transition.
  StrongRealizabilityFromSafePoints : Type ℓ
  StrongRealizabilityFromSafePoints = (x : V.W.ob) {z : C.ob}
    (f : C [ V.concreteState x , z ]) →
    Realization P (λ _ → Unit* {ℓ})
      (alreadySafe (converseSpan I) S ids x) f

  -- Recovery k reaches observation y and passes S by sk. The concrete
  -- transition of g is f followed by k. This equality eq supplies the
  -- commuting square from the identity prefix at x to k at z.
  liftFromObservation :
    Observability I S → StrongRealizabilityFromSafePoints
  liftFromObservation obs x {z} f with obs x f
  ... | y , g , k , sk , eq =
    (((z , y) , k) , sk) ,
    ((f , g) , C.⋆IdL (V.concreteTransition g) ∙ eq) , tt* , refl , refl

  -- The lift returns h ending at w, with paths p and q identifying
  -- w and h with z and f. Transport k, its test evidence and the
  -- equation from the square together to recover the requested transition.
  observeFromLift :
    StrongRealizabilityFromSafePoints → Observability I S
  observeFromLift liftTransition x {z} f with liftTransition x f
  ... | (((w , y) , k) , sk) , ((h , g) , square) , _ , p , q =
    y , g , subst (λ (a : Σ[ b ∈ C.ob ] C [ V.concreteState x , b ]) →
      Σ[ d ∈ C [ a .fst , V.concreteState y ] ]
        S d × (V.concreteTransition g ≡ a .snd C.⋆ d))
      (λ i → p i , q i) (k , sk , sym (C.⋆IdL (V.concreteTransition g)) ∙ square)
