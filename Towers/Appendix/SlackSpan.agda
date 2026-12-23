{-
  Can we cross at every state if some crossings require extra work?
  Suppose the collector can describe the heap only after it has
  finished moving an object. While the copy is in progress we can
  still say how to finish it and which heap we will then observe.

  withSlack keeps the original input, the transition to the crossing
  point and the crossing itself. totalCrossabilityEquiv says that choosing
  such a plan at every input is exactly TotalCrossability.

  For a run starting at a crossing point, we can wait until the run
  ends to choose the extra work. This turns Observability into
  StrongRealizability in the reverse direction, starting with zero
  slack. The test must allow doing nothing. Committing to a plan
  before seeing the run can fail even with unlimited slack
  (Examples.BranchChoice).

  Can we still honor a request f after running ahead by p? A residual
  supplies a common future with a short leg after f. The work g left
  after p and the extra work q after f must give the same overall
  transition, p ⋆ g ≡ f ⋆ q. See realizeAfterSlack and exact→residuals.
-}
module Towers.Appendix.SlackSpan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Crossability using (Departures)
open import Towers.Appendix.Totality using (TotalCrossability)
open import Towers.Bridge
open import Towers.Test
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Categories.Span.Base using (converseSpan; idSpan)
open import Cubical.Categories.Functor.Modal using (SplitSurjectiveOb)
open import Towers.Straight.Observability using (Observability)
open import Towers.Straight.Realizability using (Realization; Realizability; StrongRealizabilityForAllTransitions)
open import Cubical.Categories.Span.Comma using (restrictedCommaCompose)

module _ {ℓ} {A C : Computation {ℓ}} (I : Journey A C) where
  -- Compose with the identity after I. The original witness x
  -- supplies the starting state of the slack in C.
  -- (((x , c) , d) , sd) records how we got from that state to c.
  -- For a lower observation this is the advance from the bytecode
  -- state it reports to one the upper layer can observe.
  -- If we can stop at c, we can also record a later stop by
  -- appending the transition from c, provided the longer slack fits.
  -- With unrestricted slack transitions the output leg is the free opfibration
  -- on the original output leg, dual to withSlack below.
  withOutputSlack : Test C → Journey A C
  withOutputSlack T = restrictedCommaCompose I (idSpan C) T

module _ {ℓ} {A C : Computation {ℓ}} (I : Journey A C)
         (S : Test A) where
  -- The identity layer remembers the input a. In (((a , x) , p) , sp)
  -- the prefix p reaches the home state of x and sp shows it passes S.
  -- The square in Cubical.Categories.Span.Comma accounts for p as both layers advance.
  --
  -- Suppose we know how to reach a crossing point from b. Given a
  -- transition from a to b, prepend it to get a plan from a to
  -- the same crossing point. With a budget, the longer plan may fail
  -- the test even when both pieces separately pass it.
  --
  -- With unrestricted slack transitions (one trivial proof per transition),
  -- the input leg is the free fibration on the original input leg
  -- (Buckley2014, §1.1). The commuting square above records how
  -- the new plan relates to the old one. We do not assume this
  -- universal property for restricted slack transitions.
  withSlack : Journey A C
  withSlack = restrictedCommaCompose (idSpan A) I S

  -- If we are already at a crossing point, we need no advance. This is
  -- how insertLeft in Experiments.SlackIdentity inserts an identity layer.
  crossHere : (∀ {a} → S (Category.id A {a})) →
    Journey.B.ob I → Journey.B.ob withSlack
  crossHere ids x =
    (((Journey.homeState I x , x) , Category.id A) , ids)

  private
    open Journey I
    module P = Journey withSlack
    open Iso

    step : Category.ob A → Category.ob A → Type ℓ
    step a b = Σ[ f ∈ A [ a , b ] ] S f

    module _ (a : Category.ob A) where
      -- The departure fixes both endpoints. The fiber names the
      -- source b separately. Transport f and its evidence sf from
      -- b to a along p.
      source : Iso (fiber (Functor.F-ob P.homeLeg) a) (Departures I S a)
      source .fun ((((b , x) , f) , sf) , p) =
        x , subst (λ z → step z (homeState x)) p (f , sf)
      source .inv (x , f , sf) = (((a , x) , f) , sf) , refl
      source .sec (x , d) i =
        x , substRefl {B = λ z → step z (homeState x)} d i
      source .ret ((((b , x) , f) , sf) , p) i =
        let d = subst-filler (λ z → step z (homeState x)) p (f , sf) (~ i)
        in (((p (~ i) , x) , d .fst) , d .snd) , λ j → p (~ i ∨ j)

  -- Choosing a departure at every input is equivalent to choosing
  -- a representative of that input in the span with slack.
  totalCrossabilityEquiv : TotalCrossability I S ≃ SplitSurjectiveOb (Journey.homeLeg withSlack)
  totalCrossabilityEquiv = equivΠCod λ a → isoToEquiv (invIso (source a))

-- What did the concrete computation do since our last observation?
--
-- Turn I around. A concrete transition f is now the request, and we must
-- answer with an abstract transition. If f stops halfway through
-- a copy, we finish the copy (k) before observing the heap again.
-- How can the answer match f exactly when we did extra work?
--
-- The destination in P represents the point where f stopped. It stores
-- k as the prefix to the next observation. Thus the request is exactly
-- f, while the concrete transition of g is f followed by k. The same k is
-- a suffix of the execution and a prefix to the observation.
--
-- We must start with no branch already chosen. Suppose a can go to
-- either b or c and the branches never meet. A witness at a that
-- already promises to go to b cannot honor a request to go to c.
-- See arbitraryStartsFail in Towers.Examples.BranchChoice.

module _ {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
         (S : Test C) (ids : ∀ {c} → S (Category.id C {c})) where
  private
    -- Here P takes requests in C and answers in A. Its first projection
    -- records exactly the requested concrete transition f. The second
    -- records the change g of observations, including recovery.
    P = withSlack (converseSpan I) S
    module V = Bridge I
    module C = Category C

  -- Use the observation x we have here. Only the start must be
  -- a crossing point. For any concrete transition f ending at z, its
  -- lift in P records how to reach an observation from z within S.
  -- Unit* imposes no further test on the resulting abstract transition.
  StrongRealizabilityFromCrossingPoints : Type ℓ
  StrongRealizabilityFromCrossingPoints = (x : V.B.ob) {z : C.ob}
    (f : C [ V.concreteState x , z ]) →
    Realization P (λ _ → Unit* {ℓ})
      (crossHere (converseSpan I) S ids x) f

  -- Recovery k reaches observation y and passes S by sk. The concrete
  -- transition of g is f followed by k. This equality eq supplies the
  -- commuting square from the identity prefix at x to k at z.
  liftFromObservation :
    Observability I S → StrongRealizabilityFromCrossingPoints
  liftFromObservation obs x {z} f with obs x f
  ... | y , g , k , sk , eq =
    (((z , y) , k) , sk) ,
    ((f , g) , C.⋆IdL (V.concreteTransition g) ∙ eq) , tt* , refl , refl

  -- The lift returns h ending at w, with paths p and q identifying
  -- w and h with z and f. Transport k, its test evidence and the
  -- equation from the square together to recover the requested transition.
  observeFromLift :
    StrongRealizabilityFromCrossingPoints → Observability I S
  observeFromLift liftTransition x {z} f with liftTransition x f
  ... | (((w , y) , k) , sk) , ((h , g) , square) , _ , p , q =
    y , g , subst (λ (a : Σ[ b ∈ C.ob ] C [ V.concreteState x , b ]) →
      Σ[ d ∈ C [ a .fst , V.concreteState y ] ]
        S d × (V.concreteTransition g ≡ a .snd C.⋆ d))
      (λ i → p i , q i) (k , sk , sym (C.⋆IdL (V.concreteTransition g)) ∙ square)

-- A residual completes the square with the same cospan cells
-- we use in Skew.Composition. Here Q limits the leg after f.
open import Cubical.Categories.Span.Cospan using (module CospanMaps)
open CospanMaps public using (Residual; residualId)

-- Can we still honor every request after committing to an advance?
-- Only advances ending at a represented state can occur in withSlack.
module _ {ℓ} {A C : Computation {ℓ}} (I : Bridge A C) (S : Test A) where
  open Bridge I
  private module A = Category A

  -- S bounds the advance already made. Q bounds the
  -- remaining advance after honoring the new request.
  HasResiduals : Test A → Type ℓ
  HasResiduals Q = (x : B.ob) {a b : A.ob} (p : A [ a , abstractState x ]) →
    S p → (f : A [ a , b ]) → Residual A Q p f

  -- Start with the advance p. Realize the remaining work g.
  -- The overshoot q allowed by the residual and the extra work k
  -- taken by the implementation must together fit the next allowance.
  -- For example, withinCompose lets q cost up to 30 steps and k up
  -- to 70 when each new crossing point may carry up to 100 steps.
  realizeAfterSlack : {Q K : Test A} →
    ComposableTests {C = A} Q K S → HasResiduals Q →
    Realizability I K → StrongRealizabilityForAllTransitions (withSlack I S)
  realizeAfterSlack join residual run (((a , x) , p) , sp) {b} f _
    with residual x p sp f
  ... | z , g , q , sq , square with run x g
  ... | y , u , k , sk , e =
    (((b , y) , q A.⋆ k) , join q k sq sk) ,
    ((f , u) , cong (p A.⋆_) e ∙ sym (A.⋆Assoc p g k) ∙
      cong (A._⋆ k) square ∙ A.⋆Assoc f q k) , tt* , refl , refl

  -- Conversely, the square of any exact lift supplies a residual.
  -- This direction needs no closure law on the budget.
  exact→residuals : StrongRealizabilityForAllTransitions (withSlack I S) → HasResiduals S
  exact→residuals liftAll x {a} {b} p sp f
    with liftAll (((a , x) , p) , sp) {b} f tt*
  ... | (((w , y) , q) , sq) , ((h , u) , square) , _ , e , r =
    subst (λ (t : Σ[ z ∈ A.ob ] A [ a , z ]) → Residual A S p (t .snd))
      (λ i → e i , r i) (abstractState y , abstractTransition u , q , sq , square)

  -- If doing nothing is allowed, start with an empty advance to
  -- recover realizability with the whole budget S. An exact lift
  -- need not tell us how to divide that budget between q and k.
  exact→realizability : (∀ {a} → S (A.id {a})) →
    StrongRealizabilityForAllTransitions (withSlack I S) → Realizability I S
  exact→realizability ids liftAll =
    observeFromLift (converseSpan I) S ids
      (λ x f → liftAll (crossHere I S ids x) f tt*)
