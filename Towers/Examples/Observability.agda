{-
  Can we still observe a run through two layers? MissingLift
  needs a return step that the lower layer cannot take. Parallel
  puts this failure alongside its converse in an independent task.
-}
module Towers.Examples.Observability where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Sigma
open import Towers.Straight.Base
open import Towers.Straight.AsSkew using (fromStraight)
open import Towers.Skew.Composition using (module Stack)
open import Towers.Examples.Fixtures.Return

{-
  Two observable layers can lose observability under straight
  composition. The concrete computation can set a flag but cannot
  clear it. The intermediate computation can do both. The upper
  layer can report a result only when the flag is clear.

  Once the flag is set, the upper layer needs to clear it to
  observe. Straight composition would require clearing it below
  as well. The skew bridge records the change as observation
  slack and lets the concrete flag remain set.
-}
module MissingLift where
  open import Towers.Straight.Observability using (Observability)

  import Towers.Skew.Base as Skew

  -- The lower layer reports the current flag immediately.
  lowerObservable : Observability lower (λ _ → Unit)
  -- Use the concrete run itself as the bridge run.
  lowerObservable x {y} f = y , f , (λ x → x) , tt , refl

  -- The upper layer can always recover by clearing the intermediate flag.
  upperObservable : Observability upper (λ _ → Unit)
  -- Return to false, the sole upper safe point.
  upperObservable x f = (false , tt) , (λ _ → tt) , (λ _ → tt) , tt , refl

  -- The same upper layer cannot recover if the suffix must stay put.
  -- In this preorder every endomorphism is the identity.
  upperFailsStay : Observability upper (λ {x} {y} _ → x ≡ y) → ⊥
  -- Stop at true. Returning to false changes the flag.
  upperFailsStay obs with obs (false , tt) {true} (λ _ → tt)
  ... | (z , oz) , _ , _ , p , _ = subst Visible (sym p) oz

  -- Straight composition loses observability even with unrestricted slack.
  compositeFails : Observability (upper I⋆ lower) (λ _ → Unit) → ⊥
  -- Set the flag. No concrete continuation can clear it again.
  compositeFails obs with obs start {true} (λ _ → tt)
  ... | ((_ , false) , _) , _ , finish , _ = finish tt
  ... | ((x , true) , p) , _ = invisible (((x , true) , p) , refl)

  -- The same two observation procedures suffice when the upper
  -- continuation can be recorded in the composite observation point.
  private
    module K = Stack (fromStraight upper) (fromStraight lower) (λ _ → Unit) (λ _ → Unit)

  -- The skew stack still observes the run.
  skewSucceeds : Skew.Observability K.stack (λ _ → Unit)
  -- Store the clearance as intermediate slack instead of executing it below.
  skewSucceeds = K.observabilityCompose {λ _ → Unit} upperObservable lowerObservable

  -- Both legs of upper are the same full inclusion. Starting at false,
  -- either side can visit true and return to false before reporting.
  -- Even with no visible effects, simulation needs a pair at true.
  open import Towers.Appendix.Simulation using (Simulation)
  open import Towers.Straight.Interpretability using (WeakInterpretability)
  import Cubical.HITs.PropositionalTruncation as PT

  -- Every run between upper safe points has an explanation.
  upperWeak : WeakInterpretability upper
  -- Full inclusion keeps the run itself.
  upperWeak x y f = PT.∣ f , refl ∣₁

  -- The simulation game may demand a destination outside those safe points.
  upperCannotSimulate : Simulation upper (λ _ → tt) (λ _ → tt) → ⊥
  -- Request true. The required pairing would make true visible.
  upperCannotSimulate match = PT.rec isProp⊥
    (λ { ((x , visible) , p , _) → subst Visible p visible })
    (match (false , tt) {true} (λ _ → tt))

  -- The two computations can even be identical, with different rules
  -- for when we hand over control. A flag can be set and cleared.
  -- We resume with it clear and report with it set. Neither crossing
  -- can serve both purposes. The identity relation still relates
  -- every state to itself and is a bisimulation.
  module Alternating where
    open import Towers.Straight.Base using (idImpl)
    open import Towers.Appendix.Simulation using (Bisimulation)
    open import Cubical.Data.Bool using (true≢false)
    open Skew.SkewImplementation

    -- Use the identity bridge with different departure and return states.
    layer : Skew.SkewImplementation Middle Middle
    layer .bridge = idImpl Middle
    layer .ObservationPoint = Unit
    layer .RealizationPoint = Unit
    layer .observeAt _ = true
    layer .realizeAt _ = false

    -- No point serves both purposes.
    disjoint : (o : Unit) (r : Unit) → observeAt layer o ≡ realizeAt layer r → ⊥
    -- A shared point would identify the two flag values.
    disjoint _ _ = true≢false

    -- Every concrete prefix can be reported.
    report : Skew.Observability layer (λ _ → Unit)
    -- Finish by setting the flag.
    report _ f = tt , (λ _ → tt) , (λ _ → tt) , tt , refl

    -- Every abstract prefix can be realized.
    resume : Skew.Realizability layer (λ _ → Unit)
    -- Finish by clearing the flag.
    resume _ f = tt , (λ _ → tt) , (λ _ → tt) , tt , refl

    -- With all states available for pairing, matching works both ways.
    identical : Bisimulation (bridge layer) (λ _ → tt) (λ _ → tt)
    -- Reply with the same run and its endpoint in either direction.
    identical .fst x {z} f = PT.∣ z , refl , f , refl ∣₁
    identical .snd x {z} f = PT.∣ z , refl , f , refl ∣₁

    -- The resumption relation alone cannot match setting the flag.
    cannotStayInR : Simulation (Skew.realize layer) (λ _ → tt) (λ _ → tt) → ⊥
    -- Set the flag. The only realization point still says false.
    cannotStayInR match = PT.rec isProp⊥ (λ { (_ , p , _) → true≢false (sym p) })
      (match tt {true} (λ _ → tt))

    -- The observation relation alone cannot match clearing the flag.
    cannotStayInO : Simulation (Skew.observe layer) (λ _ → tt) (λ _ → tt) → ⊥
    -- Clear the flag. The only observation point still says true.
    cannotStayInO match = PT.rec isProp⊥ (λ { (_ , p , _) → true≢false p })
      (match tt {false} (λ _ → tt))

{-
  Two tasks run independently. In one, setting a concrete flag
  prevents us from observing it again through the straight stack.
  In the other, setting an abstract flag prevents us from resuming.
  Both parallel layers support both operations before stacking.

  Each failure is the missing return step of MissingLift,
  once in each direction. The skew stack can record that step in
  the intermediate computation. Neither outside flag has to clear.
-}
module Parallel where
  open import Cubical.Categories.Category
  open import Cubical.Categories.Span.Base using (converseSpan)
  import Towers.Straight.Observability as O
  import Towers.Straight.Realizability as R
  import Towers.Skew.Base as K
  open import Towers.Test using (Test)
  open import Towers.Appendix.Parallel
  open MissingLift using (lowerObservable; upperObservable)

  -- The intermediate flag can be set and cleared in either task.
  -- The irreversible flag is concrete in the first and abstract in the second.
  A M C : Bool → Computation {ℓ-zero}
  A false = Middle
  A true = Bottom
  M _ = Middle
  C false = Bottom
  C true = Middle

  -- The first task can cross above only at false. The second task
  -- exchanges the layers and the roles of abstract and concrete.
  U : (i : Bool) → Bridge (A i) (M i)
  U false = upper
  U true = converseSpan lower

  L : (i : Bool) → Bridge (M i) (C i)
  L false = lower
  L true = converseSpan upper

  -- Give each component unlimited slack, even in the negative results.
  free : {T : Type₀} → T → Type₀
  free _ = Unit

  -- To realize in the lower layer we can always bring the intermediate
  -- flag back to its starting value, leaving the concrete flag alone.
  lowerRealizable : R.Realizability lower free
  lowerRealizable x f = x , Category.id Bottom , (λ _ → tt) , tt , refl

  -- Both layers separately support observation and realization.
  observeU : (i : Bool) → O.Observability (U i) free
  observeU false = upperObservable
  observeU true = lowerRealizable

  observeL : (i : Bool) → O.Observability (L i) free
  observeL false = lowerObservable
  observeL true = upperObservable

  realizeU : (i : Bool) → R.Realizability (U i) free
  realizeU false = upperObservable
  realizeU true = lowerObservable

  realizeL : (i : Bool) → R.Realizability (L i) free
  realizeL false = lowerRealizable
  realizeL true = upperObservable

  -- These products are straight. Viewing them as skew keeps every
  -- state available for both crossings.
  hi = independent U
  lo = independent L
  private
    up = λ (i : Bool) → fromStraight (U i)
    down = λ (i : Bool) → fromStraight (L i)
    budget : (X : Bool → Computation {ℓ-zero}) → Test (product X)
    budget X = pointwise X (λ _ → free)
    -- Each of the two tasks gets its own unrestricted intermediate budget.
    module S = Stack (fromStraight hi) (fromStraight lo)
      (λ _ → Bool → Unit) (λ _ → Bool → Unit)

  -- The skew composite handles every interruption in both tasks.
  skewObserves : K.Observability S.stack (budget C)
  skewObserves = S.observabilityCompose {budget C}
    (observeParallel up (λ _ → free) observeU) (observeParallel down (λ _ → free) observeL)

  -- It also handles every abstract request.
  skewRealizes : K.Realizability S.stack (budget A)
  skewRealizes = S.realizabilityCompose {budget A}
    (realizeParallel up (λ _ → free) realizeU) (realizeParallel down (λ _ → free) realizeL)

  -- The straight stack starts with both flags clear. In particular
  -- the failed guarantees below have an actual departure point.
  straight = hi I⋆ lo
  private
    module X = Bridge straight

    u : Bridge.B.ob hi
    u false = false , tt
    u true = false

    l : Bridge.B.ob lo
    l false = false
    l true = false , tt

    startHere : X.B.ob
    startHere = (u , l) , funExt λ { false → refl ; true → refl }

    -- Set only the irreversible flag on the concrete side.
    setConcrete : product C [ X.concreteState startHere , (λ { false → true ; true → false }) ]
    setConcrete false = λ _ → tt
    setConcrete true = λ _ → tt

    -- Set only the irreversible flag on the abstract side.
    setAbstract : product A [ X.abstractState startHere , (λ { false → false ; true → true }) ]
    setAbstract false = λ _ → tt
    setAbstract true = λ _ → tt

    -- A flag cannot be both visible (clear) and set.
    impossible : (b : Bool) → Visible b → Label b → ⊥
    impossible false _ q = q
    impossible true v _ = v

  -- After setting just the second abstract flag, resuming requires
  -- clearing it to meet the lower layer.
  straightCannotRealize : R.Realizability straight (budget A) → ⊥
  straightCannotRealize resume with resume startHere setAbstract
  ... | ((x , y) , p) , _ , k , _ =
    impossible (x true) (subst Visible (λ t → p (~ t) true) (snd (y true))) (k true tt)

  -- After setting just the first concrete flag, every candidate
  -- observation would have to clear it to meet the upper layer.
  straightCannotObserve : O.Observability straight (budget C) → ⊥
  straightCannotObserve obs with obs startHere setConcrete
  ... | ((x , y) , p) , _ , k , _ =
    impossible (y false) (subst Visible (λ t → p t false) (snd (x false))) (k false tt)
