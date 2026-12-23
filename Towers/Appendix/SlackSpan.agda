{-
  A crossing need not be available here. We can instead record
  how to reach one. A state of withSlack includes the current
  input, an allowed advance and the crossing point it reaches.

  Choosing that advance before we see the next request can rule
  out a branch the caller may still take (Examples.BranchChoice).
  We can honor the request if the two runs have a common future
  with little enough extra work after the request. Both routes
  must account for the same effects along the way.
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
  -- For a lower observation this is the advance from the intermediate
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
  -- how insertLeft in Appendix.SlackIdentity inserts an identity layer.
  crossHere : (∀ {a} → S (Category.id A {a})) →
    Journey.B.ob I → Journey.B.ob withSlack
  -- Pair x with the identity and its admission by ids.
  crossHere ids x =
    (((Journey.homeState I x , x) , Category.id A) , ids)

  private
    open Journey I
    module P = Journey withSlack
    open Iso

    -- Keep the advance together with the evidence that it passes S.
    step : Category.ob A → Category.ob A → Type ℓ
    step a b = Σ[ f ∈ A [ a , b ] ] S f

    module _ (a : Category.ob A) where
      -- The departure fixes both endpoints. The fiber names the
      -- starting state b separately. Transport f and its evidence sf from
      -- b to a along p.
      source : Iso (fiber (Functor.F-ob P.homeLeg) a) (Departures I S a)
      -- Move the starting state and the certificate together. In reverse,
      -- use a itself as the named starting state.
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
  -- Apply the pointwise correspondence source at every input.
  totalCrossabilityEquiv = equivΠCod λ a → isoToEquiv (invIso (source a))

-- An observation becomes an exact realization in the reverse direction.
--
-- Turn I around. A concrete transition f is now the request, and we must
-- answer with an abstract transition. If f stops halfway through
-- a copy, we finish the copy (k) before observing the heap again.
-- The extra work belongs to the destination of the lift.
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
  -- Store k at the destination. The original bridge run g supplies
  -- the change of crossing point.
  liftFromObservation obs x {z} f with obs x f
  ... | y , g , k , sk , eq =
    (((z , y) , k) , sk) ,
    ((f , g) , C.⋆IdL (V.concreteTransition g) ∙ eq) , tt* , refl , refl

  -- The lift returns h ending at w, with paths p and q identifying
  -- w and h with z and f. Transport k, its test evidence and the
  -- equation from the square together to recover the requested transition.
  observeFromLift :
    StrongRealizabilityFromCrossingPoints → Observability I S
  -- Identify the returned request with f before extracting the
  -- continuation. Its type depends on the endpoint of f.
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

import Towers.Return as Return

module _ {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away)
         {R : Type ℓ} (arrive : R → Journey.B.ob I) where
  open Journey I
  private module D = Category Away

  -- We already ran p when asked to run f. If they have a common
  -- future, charge the extra work after f and the cost of returning
  -- from that future against separate allowances Q and S.
  continueAfterSlack : {Q S T : Test Away} → ComposableTests {C = Away} Q S T →
    (x : B.ob) → Return.To.ReturnabilityFrom I arrive S x →
    {a b : D.ob} (p : Away [ a , awayState x ]) (f : Away [ a , b ]) →
    Residual Away Q p f →
    Σ[ y ∈ R ] Σ[ g ∈ B [ x , arrive y ] ] Σ[ extra ∈ Away [ b , awayState (arrive y) ] ]
      T extra × (p D.⋆ awayTransition g ≡ f D.⋆ extra)
  -- Run only the remainder g after p, then append the return slack k.
  continueAfterSlack join x travel p f (_ , g , q , sq , e) with travel g
  ... | y , h , k , sk , eq =
    y , h , q D.⋆ k , join q k sq sk ,
    (cong (p D.⋆_) eq ∙ sym (D.⋆Assoc p g k) ∙ cong (D._⋆ k) e ∙ D.⋆Assoc f q k)

-- A residual reconciles a prior commitment with a new request.
-- Only advances ending at a represented state can occur in withSlack.
module _ {ℓ} {A C : Computation {ℓ}} (I : Bridge A C) (S : Test A) where
  open Bridge I
  private module A = Category A

  -- The common future must satisfy p ⋆ g ≡ f ⋆ q. Here p is the prior
  -- advance, f the request, g what remains to do, and q the overshoot.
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
  -- Join p and f. Realize the remaining leg g from x, then store
  -- the two successive advances q and k at the destination.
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
  -- Request f from the point carrying p. Read the two remaining
  -- legs directly from the resulting bridge square.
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
  -- Use observeFromLift with the legs exchanged and start at crossHere.
  exact→realizability ids liftAll =
    observeFromLift (converseSpan I) S ids
      (λ x f → liftAll (crossHere I S ids x) f tt*)

-- We can retain both continuations in one bridge. Insert an identity
-- layer on each side. The upper interface stores the abstract advance
-- on realization, the lower one the concrete advance on observation.
-- Neither outside computation has to advance again to cross.
import Towers.Skew.Base as K
open import Towers.Skew.Composition using (module Stack)
open import Towers.Straight.AsSkew using (fromStraight)
open import Towers.Straight.Return using (returnableId)

module Store {ℓ} {A C : Computation {ℓ}} (I : K.SkewImplementation A C)
    (P : Test A) (S : Test C) where
  private
    module Top = Stack (fromStraight (idSpan A)) I (noSlack A) P
    module Both = Stack Top.stack (fromStraight (idSpan C)) S (noSlack C)

  -- The outer endpoints name where the caller stopped. The crossing
  -- points retain the plan for reaching the original interface.
  stored = Both.stack

  -- Observation consumes no further concrete slack at the outer interface.
  storeObservation : K.Observability I S → K.Observability stored (noSlack C)
  -- The lower identity records the request. The original observer
  -- chooses the continuation that the stack stores at its endpoint.
  storeObservation obs = Both.observabilityCompose {noSlack C}
    (Top.observabilityCompose {S} (returnableId A (noSlack A) (refl , refl)) obs)
    (returnableId C (noSlack C) (refl , refl))

  -- Realization similarly stores the remaining abstract work.
  storeRealization : K.Realizability I P → K.Realizability stored (noSlack A)
  -- This time the upper identity accepts the request exactly.
  storeRealization run = Both.realizabilityCompose {noSlack A}
    (Top.realizabilityCompose {noSlack A} (returnableId A (noSlack A) (refl , refl)) run)
    (returnableId C (noSlack C) (refl , refl))

  private
    module I = K.SkewImplementation I

    -- The outer layer returned after an empty advance e. Move the
    -- stored continuation k back to the actual end of the request f.
    unpack : (D : Computation {ℓ}) (T : Test D) {x y z w : Category.ob D}
      (f : D [ x , y ]) (e : D [ y , z ]) → noSlack D e →
      (k : D [ z , w ]) → T k → (g : D [ x , w ]) →
      ((f ⋆⟨ D ⟩ e) ⋆⟨ D ⟩ k) ≡ g →
      Σ[ d ∈ D [ y , w ] ] T d × (g ≡ f ⋆⟨ D ⟩ d)
    -- Transport the budget and equation together, then erase the identity.
    unpack D T f e (p , q) k sk g eq =
      let d , sd , r = transport (λ i → Σ[ t ∈ D [ p i , _ ] ]
            T t × (((f ⋆⟨ D ⟩ q i) ⋆⟨ D ⟩ t) ≡ g)) (k , sk , eq)
      in d , sd , sym r ∙ cong (λ h → h ⋆⟨ D ⟩ d) (Category.⋆IdR D f)

  -- If realization can start without an advance, the stored observer
  -- suffices to recover an observer with the original concrete budget.
  recoverObservation : (∀ {x} → P (Category.id A {x})) →
    K.Observability stored (noSlack C) → K.Observability I S
  -- The lower roundtrip equation accounts for the original concrete
  -- run followed by the stored continuation. Keep the inner bridge run.
  recoverObservation ids obs r f with obs
    (I.R.concreteState r , (r , I.R.abstractState r , Category.id A , ids) ,
      Category.id C , refl , refl) f
  ... | (_ , (o , _) , k , sk) , (((t@(((a , g) , _) , _) , h) , m) , sq) , e , se , eq =
    let p = Iso.fun (Both.abstractRoundtripViaConcrete (Category.id C) k t h) (m , sq)
    in o , g , unpack C S f e se k sk (I.concreteTransition g)
      (cong (λ v → v ⋆⟨ C ⟩ k) (sym eq ∙ sym (Category.⋆IdL C h)) ∙ p)

  -- Dually an empty observation advance lets us recover realizability.
  recoverRealization : (∀ {x} → S (Category.id C {x})) →
    K.Realizability stored (noSlack A) → K.Realizability I P
  -- Use the upper roundtrip equation to recover the abstract continuation.
  recoverRealization ids run o f with run
    (I.O.concreteState o , (o , I.O.abstractState o , Category.id A , refl , refl) ,
      Category.id C , ids) f
  ... | (_ , (r , _ , k , sk) , _) , ((((((h , g) , m) , sq) , _) , _) , _) , e , se , eq =
    let p = Iso.fun (Top.concreteRoundtripViaAbstract (Category.id A) k h g) (m , sq)
    in r , g , unpack A P f e se k sk (I.abstractTransition g)
      (cong (λ v → v ⋆⟨ A ⟩ k) (sym eq ∙ sym (Category.⋆IdL A h)) ∙ p)
