{-
  Two tasks run independently. In one, setting a concrete flag
  prevents us from observing it again through the straight stack.
  In the other, setting an abstract flag prevents us from resuming.
  Both parallel layers support both operations before stacking.

  Each failure is the missing return step of Examples.MissingLift,
  once in each direction. The skew stack can record that step in
  the intermediate computation. Neither outside flag has to clear.
-}
module Towers.Examples.Parallel where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Straight.Base
open import Towers.Straight.AsSkew using (fromStraight)
import Towers.Straight.Observability as O
import Towers.Straight.Realizability as R
import Towers.Skew.Base as K
open import Towers.Skew.Composition using (module Stack)
open import Towers.Test using (Test)
open import Towers.Appendix.Parallel
open import Towers.Examples.Fixtures.Return
open import Towers.Examples.MissingLift using (lowerObservable; upperObservable)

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
