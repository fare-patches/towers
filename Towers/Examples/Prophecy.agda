{-
  Waiting works if we can defer the choice until return. The concrete
  machine counts up and can stop after zero or more increments.
  The abstract machine chooses a digit at the start and counts down.

  In Abadi1991 the observer sees each increment. The stop flag is
  internal, and even a machine that could increment can stutter forever.
  Choosing 9 and ignoring the flag explains every finite trace.
  But the counter can stop while the abstract machine can still tick.
  Requiring HaltedSoundness rules out every history strategy here,
  even with the flag private. The waiting bridge satisfies it.

  We also try an interface that reports completion. Now a stop at zero
  and the first increment refute opposite predictions.

  Who chooses the digit? In the abstract machine, picking 3 is an
  ordinary choice. For a metacomputation that controls the concrete
  machine, 3 can be a plan. Increment three times, then stop.
  If the machine decides when to stop and reports its return, an
  observer who commits to 3 at the call is making a prediction.
  If the observer waits for the return and counts three ticks in
  the history, it can now report that the abstract machine chose
  3 at the call.

  We bracket one invocation with a visible call and, optionally, a
  return. This gives us a common safe point *before* the initial choice.
  From zero, the sequence of ticks determines all visible counter
  values. We forget the counter at termination, retaining the trace.
-}
module Towers.Examples.Prophecy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty using (⊥; rec; isProp⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; +-zero; isSetℕ; znots)
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.List using (List; []; _∷_; length)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt; tt*; isPropUnit)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.Categories.Category using (_[_,_])
open import Cubical.Data.Graph.Base using (Node; Edge)
open import Cubical.Data.Graph.Path as G using (pnil; pcons; ccat)
open import Towers.Appendix.CompCert using (Semantics; module Diagram; module Backward)
open import Towers.Straight.Observability using (Observability)
open import Towers.Test using (within)
open import Towers.Appendix.Refinement using (module Prophecy; module History; Sound; RefinementMapping)
open import Towers.Bridge using (Bridge)

-- Events and states use different numberings.
call tick return : ℕ
call = 0
tick = 1
return = 2

idle done : ℕ
idle = 0
done = 1

active : ℕ → ℕ
active n = suc (suc n)

report : Bool → List ℕ
report true = return ∷ []
report false = []

module Counter (Allowed : ℕ → Type₀) (unique : ∀ n → isProp (Allowed n))
               (initial : Allowed 0) (publicStop : Bool) where
  -- k increments already made, j still to come.
  data Up : ℕ → ℕ → Type₀ where
    start : Up idle (active 0)
    inc : ∀ {k} → Allowed (suc k) → Up (active k) (active (suc k))
    stop : ∀ {k} → Allowed k → Up (active k) done

  data Down : ℕ → ℕ → Type₀ where
    pick : ∀ {j} → Allowed j → Down idle (active j)
    dec : ∀ {j} → Down (active (suc j)) (active j)
    finish : Down (active 0) done

  -- Between fixed states each step is unique. Encode the indices by
  -- equalities so this proof does not require the K axiom.
  private
    U D : ℕ → ℕ → Type₀
    U zero y = active 0 ≡ y
    U 1 y = ⊥
    U (suc (suc k)) zero = ⊥
    U (suc (suc k)) 1 = Allowed k
    U (suc (suc k)) (suc (suc m)) = Allowed (suc k) × (suc k ≡ m)
    D zero (suc (suc j)) = Allowed j
    D 2 y = done ≡ y
    D (suc (suc (suc j))) y = active j ≡ y
    D _ _ = ⊥

    codeU : ∀ {x y} → Up x y → U x y
    codeU start = refl
    codeU (inc p) = p , refl
    codeU (stop p) = p

    codeD : ∀ {x y} → Down x y → D x y
    codeD (pick p) = p
    codeD dec = refl
    codeD finish = refl

    readU : ∀ {x y} → U x y → Up x y
    readU {zero} p = subst (Up idle) p start
    readU {suc (suc k)} {1} p = stop p
    readU {suc (suc k)} {suc (suc m)} (p , q) =
      subst (λ n → Up (active k) (active n)) q (inc p)

    readD : ∀ {x y} → D x y → Down x y
    readD {zero} {suc (suc j)} p = pick p
    readD {2} p = subst (Down 2) p finish
    readD {suc (suc (suc j))} p = subst (Down (active (suc j))) p dec

    uProp : ∀ x y → isProp (U x y)
    uProp zero y = isSetℕ _ _
    uProp 1 y = isProp⊥
    uProp (suc (suc k)) zero = isProp⊥
    uProp (suc (suc k)) 1 = unique k
    uProp (suc (suc k)) (suc (suc m)) = isProp× (unique _) (isSetℕ _ _)

    dProp : ∀ x y → isProp (D x y)
    dProp zero zero = isProp⊥
    dProp zero 1 = isProp⊥
    dProp zero (suc (suc j)) = unique _
    dProp 1 y = isProp⊥
    dProp 2 y = isSetℕ _ _
    dProp (suc (suc (suc j))) y = isSetℕ _ _

    retractU : ∀ {x y} (e : Up x y) → readU (codeU e) ≡ e
    retractU start = substRefl {B = Up idle} start
    retractU (inc {k} p) = substRefl {B = λ n → Up (active k) (active n)} (inc p)
    retractU (stop p) = refl

    retractD : ∀ {x y} (e : Down x y) → readD (codeD e) ≡ e
    retractD (pick p) = refl
    retractD (dec {j}) = substRefl {B = Down (active (suc j))} dec
    retractD finish = substRefl {B = Down 2} finish

  open Semantics
  concrete : Semantics ℕ
  concrete .graph .Node = ℕ
  concrete .graph .Edge = Up
  concrete .states = isSetℕ
  concrete .steps x y = isProp→isSet (isPropRetract codeU readU retractU (uProp x y))
  concrete .emit start = call ∷ []
  concrete .emit (inc _) = tick ∷ []
  concrete .emit (stop _) = report publicStop

  spec : Semantics ℕ
  spec .graph .Node = ℕ
  spec .graph .Edge = Down
  spec .states = isSetℕ
  spec .steps x y = isProp→isSet (isPropRetract codeD readD retractD (dProp x y))
  spec .emit (pick _) = call ∷ []
  spec .emit dec = tick ∷ []
  spec .emit finish = report publicStop

  module C = Semantics concrete
  module A = Semantics spec

  -- A prediction names the remaining increments. The final value
  -- k + j must be allowed. Forgetting j gives the concrete state.
  Predict : ℕ → ℕ → Type₀
  Predict zero zero = Unit
  Predict 1 1 = Unit
  Predict (suc (suc j)) (suc (suc k)) = Allowed (j + k)
  Predict _ _ = ⊥

  module P = Diagram isSetℕ spec concrete Predict
  module Back = Prophecy concrete P.bridge

  -- Undoing an increment restores one unit to the prediction.
  previous : ∀ {c d} (e : Up c d) (a : ℕ) (p : Predict a d) →
    Back.Back (pcons e pnil) ((a , d , p) , refl)
  previous start (suc (suc j)) p =
    (idle , idle , tt) , ((pcons (pick (subst Allowed (+-zero j) p)) pnil ,
      pcons start pnil) , refl) , refl , refl
  previous (inc {k} ok) (suc (suc j)) p =
    (active (suc j) , active k , subst Allowed (+-suc j k) p) ,
      ((pcons dec pnil , pcons (inc ok) pnil) , refl) , refl , refl
  previous (stop ok) 1 _ =
    (active 0 , _ , ok) , ((pcons finish pnil , pcons (stop ok) pnil) , refl) , refl , refl

  prediction : Back.StepLifts
  prediction = Back.atEnd λ { (a , c , m) e → previous e a m }

  -- The choice is private to the invocation. Before the call and
  -- after the return no prediction remains to be agreed on.
  boundary : Bool → P.Point
  boundary false = idle , idle , tt
  boundary true = done , done , tt

  module W = Back.Waiting boundary

  fixed : W.Fixed
  fixed x ((a , c , m) , p) = Σ≡Prop (λ _ → isSetℕ _ _)
    ((λ i → a , p i , subst-filler (Predict a) p m i) ∙
     only x a (subst (Predict a) p m))
    where
    only : ∀ y b (v : Predict b (Bridge.concreteState P.bridge (boundary y))) →
      (b , _ , v) ≡ boundary y
    only false zero _ = refl
    only false 1 ()
    only false (suc (suc _)) ()
    only true zero ()
    only true 1 _ = refl
    only true (suc (suc _)) ()

  -- Run backwards only after the whole invocation is in hand.
  completed : (g : C.Run idle done) → Σ[ f ∈ A.Run idle done ] A.trace f ≡ C.trace g
  completed g =
    let ((f , h) , eq) , p = W.explain prediction fixed false true g
    in f , eq ∙ cong C.trace p

  -- No intermediate count is a safe point.
  unsafe : ∀ n → Bridge.Observations W.bridge (active n) → ⊥
  unsafe n (false , p) = znots p
  unsafe n (true , p) = znots (Cubical.Data.Nat.injSuc p)

  -- If we control the choice, a single stop suffices at *any*
  -- interruption. Preserve all increments already made.
  cost : ∀ {x y} → C.Run x y → ℕ
  cost g = length (G.pathToList g)

  valid : ℕ → Type₀
  valid zero = Unit
  valid 1 = Unit
  valid (suc (suc k)) = Allowed k

  reached : ∀ {x y} → C.Run x y → valid x → valid y
  reached pnil v = v
  reached (pcons start g) _ = reached g initial
  reached (pcons (inc ok) g) _ = reached g ok
  reached (pcons (stop _) g) _ = reached g tt

  open import Towers.Straight.Return using (CrossingPointReachability)
  budget : Towers.Test.Test C.runs
  budget = within {C = C.runs} cost 1

  -- Both boundaries are valid starting states.
  boundaryValid : ∀ b → valid (Bridge.concreteState W.bridge b)
  boundaryValid false = tt
  boundaryValid true = tt

  -- At a boundary we can return immediately. Otherwise the run
  -- from a valid boundary tells us that the counter may stop.
  reach : CrossingPointReachability W.bridge budget
  reach {z = zero} _ _ = false , pnil , lift zero-≤
  reach {z = 1} _ _ = true , pnil , lift zero-≤
  reach {z = suc (suc k)} g (b , p) =
    true , pcons (stop (reached g (subst valid p (boundaryValid b)))) pnil , lift ≤-refl

  waiting : Observability W.bridge budget
  waiting = W.wait prediction fixed budget reach

  -- A history bridge representing idle must also represent the
  -- common prefix before the machine decides whether to increment.
  rejectStart : (I : Bridge A.runs C.runs) → History.Mere concrete I →
    (Bridge.Observations I (active 0) → ⊥) → Bridge.Observations I idle → ⊥
  rejectStart I lifts conflict (x , p) =
    subst (λ c → C.Run c (active 0) → ⊥) p
      (λ g → PT.rec isProp⊥ (λ { (y , _ , _ , q , _) → conflict (y , q) })
        (lifts x g tt*)) (pcons start pnil)

module Digit = Counter (_≤ 9) (λ _ → isProp≤) zero-≤
module Unlimited = Counter (λ _ → Unit) (λ _ → isPropUnit) tt

-- The original private flag. Relate the visible count k to the
-- remaining 9 - k increments. Once stopped, no request remains.
module Private where
  open Digit false
  Match : ℕ → ℕ → Type₀
  Match _ 1 = Unit
  Match zero zero = Unit
  Match (suc (suc j)) (suc (suc k)) = j + k ≡ 9
  Match _ _ = ⊥

  module D = Diagram isSetℕ spec concrete Match
  module Sim = Backward isSetℕ spec concrete Match

  answer : Sim.Back.MatchSteps
  answer {c = zero} _ start = active 9 , refl , pcons (pick ≤-refl) pnil , refl
  answer {c = suc (suc zero)} h (inc ok) = rec (<-irrefl (subst (_< 9) h ok))
  answer {c = suc (suc (suc j))} h (inc {k} _) =
    active j , (+-suc j k ∙ h) , pcons dec pnil , refl
  answer _ (stop _) = _ , tt , pnil , refl

  now : Observability D.bridge (Towers.Test.noSlack C.runs)
  now = Sim.backward→observability answer

  root : D.Point
  root = idle , idle , tt

  open import Towers.Liveness.Progress using (Progress)
  open import Towers.Straight.Progress using (module StraightProgress)
  open import Cubical.Data.List using (cons-inj₁; ¬nil≡cons; ¬cons≡nil)

  -- Count every step, even a silent finish. At done the concrete
  -- machine cannot take another step.
  stopped : Progress.Halted C.progress done
  stopped (_ , pnil , ())

  -- If we wait for the return, both machines have finished by the
  -- time we report a halt. Before the call the machine can start.
  waitingHaltSound : StraightProgress.HaltedSoundness W.bridge A.progress C.progress
  waitingHaltSound false halted = rec (halted (active 0 , pcons start pnil , tt))
  waitingHaltSound true _ (_ , pnil , ())

  -- Stop immediately after the call. The strategy above still has
  -- all nine ticks available, at a point reachable from root.
  early : D.B [ root , (active 9 , done , tt) ]
  early = (pcons (pick ≤-refl) pnil , pcons start (pcons (stop zero-≤) pnil)) , refl

  notHaltSound : StraightProgress.HaltedSoundness D.bridge A.progress C.progress → ⊥
  notHaltSound halt =
    halt (active 9 , done , tt) stopped (active 8 , pcons dec pnil , tt)

  private
    -- A tick can only come from a positive countdown. A silent
    -- finish at zero cannot be followed by any tick.
    OwesTick : ℕ → Type₀
    OwesTick (suc (suc (suc _))) = Unit
    OwesTick _ = ⊥

    tickRequires : ∀ {a b} (f : A.Run a b) → A.trace f ≡ tick ∷ [] → OwesTick a
    tickRequires pnil p = rec (¬nil≡cons p)
    tickRequires (pcons (pick _) _) p = rec (znots (cons-inj₁ p))
    tickRequires (pcons dec _) _ = tt
    tickRequires (pcons finish f) p = rec (tickRequires f p)

    -- While we owe a tick, silence leaves the machine able to step.
    silent : ∀ {a b} (f : A.Run a b) → A.trace f ≡ [] → OwesTick a →
      Progress.Running A.progress b
    silent pnil _ = running _
      where
      running : ∀ a → OwesTick a → Progress.Running A.progress a
      running (suc (suc (suc j))) _ = active j , pcons dec pnil , tt
    silent (pcons (pick _) _) p = rec (¬cons≡nil p)
    silent (pcons dec _) p = rec (¬cons≡nil p)
    silent (pcons finish _) _ = λ ()

  module _ (I : Bridge A.runs C.runs) where
    open Bridge I
    module H = History concrete I
    open StraightProgress I A.progress C.progress using (HaltedSoundness)

    -- At the same bridge state the machine can either tick or stop.
    -- The former requires a tick in reserve. The latter requires
    -- that we be able to halt without spending one.
    conflict : Sound spec concrete I → H.Mere → HaltedSoundness →
      Observations (active 0) → ⊥
    conflict same lifts halt (x , p) =
      let reply = subst Replies p possible
      in PT.rec isProp⊥ (λ { (_ , f , eq , _) →
           PT.rec isProp⊥ (λ { (_ , g , e , end) →
             end stopped (silent g e (tickRequires f eq)) })
             (reply (pcons (stop zero-≤) pnil)) })
           (reply (pcons (inc (8 , refl)) pnil))
      where
      Replies : ℕ → Type₀
      Replies c = ∀ {d} (g : C.Run c d) →
        ∥ Σ[ b ∈ ℕ ] Σ[ f ∈ A.Run (abstractState x) b ]
          (A.trace f ≡ C.trace g) ×
          (Progress.Halted C.progress d → Progress.Halted A.progress b) ∥₁

      possible : Replies (concreteState x)
      possible g = PT.map (λ { (y , h , _ , q , r) →
        abstractState y , abstractTransition h , (same h ∙ (λ i → C.trace (r i))) ,
        λ end → halt y (subst (Progress.Halted C.progress) (sym q) end) })
        (lifts x g tt*)

    noHaltSoundHistory : Sound spec concrete I → H.Mere → HaltedSoundness →
      Observations idle → ⊥
    noHaltSoundHistory same lifts halt =
      rejectStart I lifts (conflict same lifts halt)

-- With a public return, every abstract state has at most one
-- possible next event. No amount of memory can change this.
module Public where
  open Digit true
  open import Cubical.Data.List using (cons-inj₁; ¬nil≡cons)
  open import Cubical.Data.Nat using (injSuc)
  open import Towers.Appendix.Refinement using (mapping)

  next : ℕ → ℕ
  next zero = call
  next 1 = return
  next 2 = return
  next (suc (suc (suc _))) = tick

  first : ∀ {a b} (f : A.Run a b) {v vs} → A.trace f ≡ v ∷ vs → next a ≡ v
  first pnil p = rec (¬nil≡cons p)
  first (pcons (pick _) _) p = cons-inj₁ p
  first (pcons dec _) p = cons-inj₁ p
  first (pcons finish _) p = cons-inj₁ p

  module _ (I : Bridge A.runs C.runs) where
    open Bridge I
    module H = History concrete I

    -- Even merely possible replies to the two demands are inconsistent.
    conflict : Sound spec concrete I → H.Mere → Observations (active 0) → ⊥
    conflict same lifts (x , p) =
      let choose = subst forced p answer
      in znots (injSuc (sym (choose (pcons (inc (8 , refl)) pnil) refl) ∙
                           choose (pcons (stop zero-≤) pnil) refl))
      where
      forced : ℕ → Type₀
      forced c = ∀ {d} (g : C.Run c d) {v vs} → C.trace g ≡ v ∷ vs →
        next (abstractState x) ≡ v
      answer : forced (concreteState x)
      answer g e = PT.rec (isSetℕ _ _) (λ { (_ , h , _ , _ , q) →
        first (abstractTransition h) (same h ∙ (λ i → C.trace (q i)) ∙ e) })
        (lifts x g tt*)

    noHistory : Sound spec concrete I → H.Mere → Observations idle → ⊥
    noHistory same lifts = rejectStart I lifts (conflict same lifts)

  noMapping : RefinementMapping spec concrete idle idle → ⊥
  noMapping m = noHistory (mapping account) sound
    (λ x {y} g _ → PT.∣ y , g , tt* , refl , refl ∣₁) (idle , refl)
    where open RefinementMapping m

  -- A passive observer cannot demand a stop. Bound *every*
  -- continuation by the number of remaining increments plus one
  -- return. The clock counts machine steps, excluding stutters.
  open import Cubical.Data.Nat using (_∸_)

  left : ℕ → ℕ
  left zero = 11
  left 1 = 0
  left (suc (suc k)) = suc (9 ∸ k)

  decreases : ∀ {x y} → Up x y → left y < left x
  decreases start = ≤-refl
  decreases (inc {k} ok) = suc-≤-suc (≤-reflexive (≤-∸-suc (pred-≤-pred ok)))
  decreases (stop _) = suc-≤-suc zero-≤

  bound : ∀ {x y} (g : C.Run x y) → cost g ≤ left x
  bound pnil = zero-≤
  bound (pcons e g) = ≤-trans (suc-≤-suc (bound g)) (decreases e)

  -- Every interruption while counting admits a next step. Hence
  -- a maximal execution from the call must finish within ten steps.
  passive : ∀ {k y} (g : C.Run (active k) y) → k ≤ 9 →
    (∀ {z} → Up y z → ⊥) → (y ≡ done) × (cost g ≤ 10)
  passive {k} g ok halted = terminal _ (reached g ok) halted ,
    ≤-trans (bound g) (suc-≤-suc (∸-≤ 9 k))
    where
    terminal : ∀ y → valid y → (∀ {z} → Up y z → ⊥) → y ≡ done
    terminal zero v h = rec (h start)
    terminal 1 v h = refl
    terminal (suc (suc n)) v h = rec (h (stop v))

module Forever (publicStop : Bool) where
  open Unlimited publicStop

  -- One execution, given by compatible prefixes, not a fresh
  -- execution for each requested length.
  count : ∀ n → C.Run (active 0) (active n)
  count zero = pnil
  count (suc n) = ccat (count n) (pcons (inc tt) pnil)

  never : ∀ n → Bridge.Observations W.bridge (active n) → ⊥
  never = unsafe

  -- If the environment promises eventual return, these executions
  -- still give no uniform bound on the time to that return.
  finiteWait : ∀ n → C.Run (active 0) done
  finiteWait n = ccat (count n) (pcons (stop tt) pnil)

  private
    append : ∀ {x y z} (g : C.Run x y) (e : Up y z) →
      cost (ccat g (pcons e pnil)) ≡ suc (cost g)
    append pnil e = refl
    append (pcons _ g) e = cong suc (append g e)

    ticks : ∀ n → cost (count n) ≡ n
    ticks zero = refl
    ticks (suc n) = append (count n) (inc tt) ∙ cong suc (ticks n)

  unbounded : ∀ n → n < cost (finiteWait n)
  unbounded n = ≤-reflexive (sym (append (count n) (stop tt) ∙ cong suc (ticks n)))

  -- With the cap removed we can still predict every finite prefix
  -- by forecasting no further increments at its endpoint.
  prefix : ∀ n → Back.Back (count n) ((active 0 , active n , tt) , refl)
  prefix n = Back.finite prediction (count n) ((active 0 , active n , tt) , refl)

  private
    open import Cubical.Data.List using (length++; _++_)

    -- All increments are visible, irrespective of the stop flag.
    visible : ∀ n → length (C.trace (count n)) ≡ n
    visible zero = refl
    visible (suc n) = cong length (C.traceSeq (count n) (pcons (inc tt) pnil)) ∙
      length++ (C.trace (count n)) (tick ∷ []) ∙ cong (_+ 1) (visible n) ∙
      +-suc n 0 ∙ cong suc (+-zero n)

    returnCost : ∀ b (xs : List ℕ) → length (report b ++ xs) ≤ suc (length xs)
    returnCost true _ = ≤-refl
    returnCost false _ = ≤-sucℕ

    -- After the call the encoded state number strictly decreases.
    limit : ∀ {x y} (f : A.Run x y) → (x ≡ idle → ⊥) → length (A.trace f) ≤ x
    limit pnil _ = zero-≤
    limit (pcons (pick _) _) away = rec (away refl)
    limit (pcons dec f) _ = suc-≤-suc (limit f (λ p → znots (sym p)))
    limit (pcons finish f) _ = ≤-trans (returnCost publicStop (A.trace f))
      (suc-≤-suc (limit f (λ p → znots (sym p))))

  -- No one prediction after the call explains all those prefixes,
  -- even if we don't require the replies themselves to be compatible.
  noPrediction : ∀ j → (∀ n → Σ[ b ∈ ℕ ] Σ[ f ∈ A.Run (active j) b ]
    A.trace f ≡ C.trace (count n)) → ⊥
  noPrediction j reply =
    let n = suc (active j)
        _ , f , eq = reply n
    in <-irrefl (subst (_≤ active j) (cong length eq ∙ visible n)
         (limit f (λ p → znots (sym p))))
