{-
  Matching each abstract step gives exact realizability. Matching each
  concrete step gives observability without slack. Both conclusions
  use a bridge that records every pair of runs with the same events
  between related states. A decreasing rank rules out matching
  an infinite execution with a finite one.

  Going from the first guarantee to the second takes more work.
  A concrete run can stop halfway through the reply to an abstract
  step. We show when we can finish that reply and use the rest of
  it as observation slack.

  We study the step diagrams of CompCert's Smallstep, with chosen
  replies in Agda. Initial states, final results and public symbols
  impose further obligations on a compiler. See Leroy2009Backend
  and CompCert2026 in towers.bib, and Appendix.Simulation for the
  game on whole runs with an arbitrary bridge.
-}
module Towers.Appendix.CompCert where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt; isSetUnit; tt*)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; false≢true)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Data.List using (List; []; _∷_; _++_; ++-unit-r; ++-assoc; isOfHLevelList)
open import Cubical.Data.Graph.Base using (Graph; Node; Edge)
open import Cubical.Data.Graph.Path as G using (pnil; pcons; ccat)
open import Cubical.Induction.WellFounded using (Acc; acc; WellFounded)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (Span; converseSpan)
open import Towers.Bridge
open import Towers.Appendix.SlackSpan using (StrongRealizabilityFromCrossingPoints; liftFromObservation)
open import Towers.Test using (anyTransition; noSlack)
open import Towers.Straight.Realizability using (StrongRealizabilityForAllTransitions)
open import Towers.Straight.Observability using (Observability)
open import Towers.Straight.Liveness using (Progress; Liveness; PrefixOf; Productive; Accomplishment)

-- Distinguish taking a silent step from taking no step at all.
record Semantics (Event : Type₀) : Type₁ where
  field
    graph : Graph ℓ-zero ℓ-zero
    states : isSet (Node graph)
    steps : ∀ x y → isSet (Edge graph x y)
    emit : ∀ {x y} → Edge graph x y → List Event

  State = Node graph
  Step = Edge graph
  Run = G.Path graph

  -- CompCert's Star relates endpoints and events. Our transitions
  -- also retain the individual steps that produced them.
  runs : Computation
  runs .Category.ob = State
  runs .Category.Hom[_,_] = Run
  runs .Category.id = pnil
  runs .Category._⋆_ = ccat
  runs .Category.⋆IdL _ = refl
  runs .Category.⋆IdR = G.++pnil
  runs .Category.⋆Assoc = G.++assoc
  runs .Category.isSetHom = G.isSetPath states steps _ _

  -- Only events are visible across the two executions.
  trace : ∀ {x y} → Run x y → List Event
  trace pnil = []
  trace (pcons e f) = emit e ++ trace f

  -- Concatenating runs concatenates their events.
  traceSeq : ∀ {x y z} (f : Run x y) (g : Run y z) →
    trace (ccat f g) ≡ trace f ++ trace g
  traceSeq pnil g = refl
  traceSeq (pcons e f) g = cong (emit e ++_) (traceSeq f g) ∙ sym (++-assoc (emit e) (trace f) (trace g))

  -- Plus counts even a single silent step as progress.
  Plus : ∀ {x y} → Run x y → Type₀
  Plus pnil = ⊥
  Plus (pcons _ _) = Unit

  progress : Progress runs ℓ-zero
  progress .Progress.isProgress = Plus
  progress .Progress.idIsNotProgress p = p
  progress .Progress.transˡ pnil g p = p
  progress .Progress.transˡ (pcons _ _) g p = tt
  progress .Progress.transʳ pnil g ()
  progress .Progress.transʳ (pcons _ _) g p = tt

module Diagram {Event : Type₀} (events : isSet Event) (A C : Semantics Event)
               (Match : Semantics.State A → Semantics.State C → Type₀) where
  module A = Semantics A
  module C = Semantics C

  -- Match may include a simulation index as well as the state relation.
  Point = Σ[ a ∈ A.State ] Σ[ c ∈ C.State ] Match a c

  -- Record all matching pairs, including pairs not chosen by a strategy.
  B : Computation
  B .Category.ob = Point
  B .Category.Hom[_,_] (a , c , _) (b , d , _) =
    Σ[ fg ∈ A.Run a b × C.Run c d ] A.trace (fst fg) ≡ C.trace (snd fg)
  B .Category.id = (pnil , pnil) , refl
  B .Category._⋆_ ((f , g) , p) ((h , k) , q) =
    (ccat f h , ccat g k) , A.traceSeq f h ∙ cong₂ _++_ p q ∙ sym (C.traceSeq g k)
  B .Category.⋆IdL _ = Σ≡Prop (λ _ → isOfHLevelList 0 events _ _) refl
  B .Category.⋆IdR ((f , g) , _) = Σ≡Prop (λ _ → isOfHLevelList 0 events _ _)
    (ΣPathP (G.++pnil f , G.++pnil g))
  B .Category.⋆Assoc ((f , g) , _) ((h , k) , _) ((u , v) , _) =
    Σ≡Prop (λ _ → isOfHLevelList 0 events _ _) (ΣPathP (G.++assoc f h u , G.++assoc g k v))
  B .Category.isSetHom = isSetΣ (isSet× (A.runs .Category.isSetHom) (C.runs .Category.isSetHom))
    (λ _ → isProp→isSet (isOfHLevelList 0 events _ _))

  -- The two projections recover the actual runs, including silent steps.
  bridge : Bridge A.runs C.runs
  bridge .Span.apex = B
  bridge .Span.left .Functor.F-ob = fst
  bridge .Span.left .Functor.F-hom h = fst (fst h)
  bridge .Span.left .Functor.F-id = refl
  bridge .Span.left .Functor.F-seq _ _ = refl
  bridge .Span.right .Functor.F-ob x = fst (snd x)
  bridge .Span.right .Functor.F-hom h = snd (fst h)
  bridge .Span.right .Functor.F-id = refl
  bridge .Span.right .Functor.F-seq _ _ = refl

  -- With no restriction on replies, this is the finite part of
  -- fsim_simulation. A silent step can even be answered by staying put.
  Reply : ∀ {a c b} → Match a c → A.Step a b → Type₀
  Reply {c = c} {b} m e =
    Σ[ d ∈ C.State ] Σ[ n ∈ Match b d ] Σ[ g ∈ C.Run c d ] A.emit e ≡ C.trace g

  -- Keep the choice of reply for every request, as in SplitSimulation.
  MatchSteps = ∀ {a b c} (m : Match a c) (e : A.Step a b) → Reply m e

  -- The endpoint of one reply supplies the match for the next step.
  matchRun : MatchSteps → ∀ {a b c} → Match a c → (f : A.Run a b) →
    Σ[ d ∈ C.State ] Σ[ n ∈ Match b d ] Σ[ g ∈ C.Run c d ] A.trace f ≡ C.trace g
  matchRun answer m pnil = _ , m , pnil , refl
  matchRun answer m (pcons e f) with answer m e
  ... | d , n , g , p with matchRun answer n f
  ... | z , r , h , q = z , r , ccat g h , cong₂ _++_ p q ∙ sym (C.traceSeq g h)

  -- No rank is needed for a finite request of any length.
  forward→realizability : MatchSteps → StrongRealizabilityForAllTransitions bridge
  forward→realizability answer (_ , _ , m) f _ with matchRun answer m f
  ... | d , n , g , p = (_ , d , n) , ((f , g) , p) , _ , refl , refl

  -- Ordered replies can skip steps only while descending a well-founded
  -- order. Pull CompCert's index order back to the matching states.
  record Ranked : Type₁ where
    field
      _≺_ : Point → Point → Type₀
      wf : WellFounded _≺_
      answer : MatchSteps
      decreases : ∀ {a b c} (m : Match a c) (e : A.Step a b) →
        let d , n , g , _ = answer m e in
        (C.Plus g → ⊥) → (b , d , n) ≺ (a , c , m)

  -- Productive abstract execution forces concrete progress. Reverse
  -- the bridge because Towers states liveness from concrete to abstract.
  forward→liveness : Ranked → Liveness (converseSpan bridge) C.progress A.progress
  forward→liveness sim x@(a , c , _) T root more =
    seek x (wf x) pnil pnil refl (a , pnil , pnil , root , refl)
    where
    open Ranked sim
    -- Even when more supplies a block of steps, we may stop inside it.
    -- Keep the suffix leading to the supplied boundary.
    next : ∀ {b} (f : A.Run a b) → PrefixOf A.runs a T f →
      Σ[ d ∈ A.State ] Σ[ e ∈ A.Step b d ] PrefixOf A.runs a T (ccat f (pcons e pnil))
    next f (z , u , pcons e h , t , eq) =
      _ , e , z , u , h , t , eq ∙ sym (G.++assoc f (pcons e pnil) h)
    next f (_ , _ , pnil , t , eq) with more f (subst T (eq ∙ G.++pnil f) t)
    ... | _ , pnil , () , _
    ... | z , pcons e h , _ , t' =
      _ , e , z , _ , h , t' , sym (G.++assoc f (pcons e pnil) h)

    -- Stop at the first nonempty reply. An empty reply buys exactly
    -- the smaller accessibility proof needed for the recursive call.
    seek : (y : Point) → Acc _≺_ y → (f : A.Run a (fst y)) →
      (g : C.Run c (fst (snd y))) → A.trace f ≡ C.trace g → PrefixOf A.runs a T f →
      Accomplishment (converseSpan bridge) C.Plus x (PrefixOf A.runs a T)
    seek (_ , _ , m) (acc smaller) f g p t with next f t
    ... | b , e , u with answer m e | decreases m e
    ... | d , n , h , q | dec =
      finish h (A.traceSeq f (pcons e pnil) ∙ cong₂ _++_ p (++-unit-r _ ∙ q)) dec
      where
      finish : (h : C.Run _ d) →
        A.trace (ccat f (pcons e pnil)) ≡ C.trace g ++ C.trace h →
        ((C.Plus h → ⊥) → _≺_ (b , d , n) _) →
        Accomplishment (converseSpan bridge) C.Plus x (PrefixOf A.runs a T)
      finish pnil eq down = seek (b , d , n) (smaller _ (down (λ p → p)))
        _ g (eq ∙ ++-unit-r _) u
      finish h@(pcons _ _) eq _ = (b , d , n) ,
        ((ccat f (pcons e pnil) , ccat g h) , eq ∙ sym (C.traceSeq g h)) ,
        u , Progress.transˡ C.progress g h tt

-- Exchange the two roles in the step diagram. Return the results
-- on the original bridge, so callers keep the same states and runs.
module Backward {Event : Type₀} (events : isSet Event) (A C : Semantics Event)
                  (Match : Semantics.State A → Semantics.State C → Type₀) where
  open Diagram events A C Match
  module Back = Diagram events C A (λ c a → Match a c)

  -- bsim_simulation supplies these replies only at safe abstract states.
  -- Here every pair in Match must qualify. See Safety below.
  backward→observability : Back.MatchSteps → Observability bridge (noSlack C.runs)
  backward→observability answer (_ , _ , m) g with Back.matchRun answer m g
  ... | b , n , f , p = (b , _ , n) , ((f , g) , sym p) , pnil ,
    (refl , refl) , sym (G.++pnil g)

  -- The backward rank prevents endless concrete execution with
  -- only finitely many abstract steps.
  backward→liveness : Back.Ranked → Liveness bridge A.progress C.progress
  backward→liveness sim (a , c , m) T root more
    with Back.forward→liveness sim (c , a , m) T root more
  ... | (d , b , n) , ((g , f) , p) , t , q = (b , d , n) , ((f , g) , sym p) , t , q

-- Turn a forward strategy into an observation procedure. It must
-- account for the inputs the concrete computation actually received.
module Comparison {Event : Type₀} (events : isSet Event) (A C : Semantics Event)
                  (Match : Semantics.State A → Semantics.State C → Type₀) where
  open Diagram events A C Match
  open Backward events A C Match public

  -- SameRequest can ignore the value returned by a read while
  -- retaining the address.
  -- For output we require the entire event to agree.
  module Inputs (SameRequest : Event → Event → Type₀) where
    -- When replaying a concrete prefix, answer each request with
    -- the value already received. Either trace may end first.
    Fits : List Event → List Event → Type₀
    Fits [] _ = Unit
    Fits (_ ∷ _) [] = Unit
    Fits (x ∷ xs) (y ∷ ys) = (SameRequest x y → x ≡ y) × Fits xs ys

    -- After consuming the same events, the remaining replies still fit.
    drop : (t u v : List Event) → Fits (t ++ u) (t ++ v) → Fits u v
    drop [] u v ok = ok
    drop (_ ∷ t) u v ok = drop t u v (snd ok)

    -- CompCert's sd_determ in the form we need. Two possible next
    -- steps issue the same request (or both are silent). Once replies
    -- agree they emit the same events and reach the same state.
    -- We do not need equality of the evidence for taking those steps.
    Determinate = ∀ {c d z} (i : C.Step c d) (j : C.Step c z) (u v : List Event) →
      Fits (C.emit i ++ u) (C.emit j ++ v) → (C.emit i ≡ C.emit j) × (d ≡ z)

    -- Without external choices even the condition on replies disappears.
    NoChoice = ∀ {c d z} (i : C.Step c d) (j : C.Step c z) →
      (C.emit i ≡ C.emit j) × (d ≡ z)

    -- If the concrete computation steps, we can request another abstract
    -- step. This follows from abstract safety, preservation of final states
    -- and the absence of concrete steps after a final result.
    CanRespond = ∀ {a c d} → Match a c → C.Step c d → Σ[ b ∈ A.State ] A.Step a b

    -- A receptive computation can reissue a step with the input already
    -- received. With at most one event per step only the first reply
    -- matters. A silent step requires no change.
    Receptive = ∀ {a b} → A.Step a b → (t : List Event) →
      Σ[ z ∈ A.State ] Σ[ e ∈ A.Step a z ] Fits (A.emit e) t

    -- Smallstep's match_traces, parametrized by which events are
    -- alternative answers to the same external request.
    data Alternatives : List Event → List Event → Type₀ where
      silent : Alternatives [] []
      input : ∀ {x y} → SameRequest x y → Alternatives (x ∷ []) (y ∷ [])

    -- The two clauses of sd_determ suffice even if there are many
    -- proofs of a step with the same events and destination.
    determinate :
      (∀ {c d z} (i : C.Step c d) (j : C.Step c z) →
        Alternatives (C.emit i) (C.emit j) × (C.emit i ≡ C.emit j → d ≡ z)) →
      Determinate
    determinate law i j u v fit = p , snd (law i j) p
      where
      agree : ∀ {t s} → Alternatives t s → Fits (t ++ u) (s ++ v) → t ≡ s
      agree silent _ = refl
      agree (input same) ok = cong (_∷ []) (fst ok same)
      p = agree (fst (law i j)) fit

    -- Decide whether the recorded input belongs to this request.
    -- Receptiveness lets us substitute that input. For a different
    -- request we can keep the step and let determinacy rule out a clash.
    receptive :
      (∀ x y → Dec (SameRequest x y)) →
      (∀ {a b} (e : A.Step a b) → (A.emit e ≡ []) ⊎ (Σ[ x ∈ Event ] A.emit e ≡ x ∷ [])) →
      (∀ {a b} (e : A.Step a b) {t} → Alternatives (A.emit e) t →
        Σ[ z ∈ A.State ] Σ[ j ∈ A.Step a z ] A.emit j ≡ t) → Receptive
    receptive decide single accept e t with single e
    ... | inl p = _ , e , subst (λ s → Fits s t) (sym p) tt
    ... | inr (x , p) = pick t
      where
      pick : (u : List Event) → Σ[ z ∈ A.State ] Σ[ j ∈ A.Step _ z ] Fits (A.emit j) u
      pick [] = _ , e , subst (λ s → Fits s []) (sym p) tt
      pick (y ∷ ys) with decide x y
      ... | no different = _ , e , subst (λ s → Fits s (y ∷ ys)) (sym p)
        ((λ same → Cubical.Data.Empty.rec (different same)) , tt)
      ... | yes same with accept e (subst (λ s → Alternatives s (y ∷ [])) (sym p) (input same))
      ... | z , j , q = z , j , subst (λ s → Fits s (y ∷ ys)) (sym q) ((λ _ → refl) , tt)

    module Replay (sim : Ranked) (det : Determinate)
                  (respond : CanRespond) (adapt : Receptive) where
      open Ranked sim

      -- Make enough abstract requests to obtain the first concrete
      -- step. The concrete execution f tells us which inputs to use.
      block : ∀ {a c z} (m : Match a c) → Acc _≺_ (a , c , m) →
        (f : C.Run c z) → C.Plus f →
        Σ[ b ∈ A.State ] Σ[ d ∈ C.State ] Match b d ×
        (Σ[ h ∈ A.Run a b ] Σ[ g ∈ C.Run c d ]
          C.Plus g × (A.trace h ≡ C.trace g) × Fits (C.trace g) (C.trace f))
      block m _ pnil ()
      block m (acc smaller) f@(pcons i _) _ with respond m i
      ... | _ , e with adapt e (C.trace f)
      ... | b , j , ok with answer m j | decreases m j
      ... | d , n , g@(pcons _ _) , p | _ =
        b , d , n , pcons j pnil , g , tt , (++-unit-r _ ∙ p) ,
        subst (λ t → Fits t (C.trace f)) p ok
      ... | _ , n , pnil , p | down with block n (smaller _ (down (λ q → q))) f tt
      ... | b' , d , r , h , g , pos , eq , fit =
        b' , d , r , pcons j h , g , pos , cong (_++ A.trace h) p ∙ eq , fit

      -- We still owe g to reach a known match. The actual execution
      -- supplies f. Find an abstract continuation h and concrete slack
      -- k that reconcile the two accounts, including every event.
      Finish : ∀ {a c d z} → Match a d → C.Run c d → C.Run c z → Type₀
      Finish {a} {z = z} m g f =
        Σ[ b ∈ A.State ] Σ[ w ∈ C.State ] Match b w ×
        (Σ[ h ∈ A.Run a b ] Σ[ k ∈ C.Run z w ]
          C.trace g ++ A.trace h ≡ C.trace f ++ C.trace k)

      -- Consume one actual step at a time. Request another block only
      -- when the previous one has run out. If we stop first, the unused
      -- part of the block is exactly the slack we need.
      finish : ∀ {a c d z} (f : C.Run c z) (m : Match a d) (g : C.Run c d) →
        Fits (C.trace g) (C.trace f) → Finish m g f
      finish pnil m g _ = _ , _ , m , pnil , g , ++-unit-r _
      finish f@(pcons i u) m g ok = use {n = m} g ok
        where
        -- Determinacy lets us resume the planned suffix from the
        -- state actually reached. Equality of traces alone would not.
        consume : ∀ {a c d} (n : Match a d) (j : C.Step _ c) (v : C.Run c d) →
          Fits (C.trace (pcons j v)) (C.trace f) → Finish n (pcons j v) f
        consume n j v fit with det j i (C.trace v) (C.trace u) fit
        ... | p , q with subst (λ x → Σ[ w ∈ C.Run x _ ] (C.trace w ≡ C.trace v))
                               q (v , refl)
        ... | w , eq with finish u n w
          (subst (λ t → Fits t (C.trace u)) (sym eq)
            (drop (C.emit i) (C.trace v) (C.trace u)
              (subst (λ t → Fits (t ++ C.trace v) (C.trace f)) p fit)))
        ... | b , z , r , h , k , e =
          b , z , r , h , k ,
          cong (_++ A.trace h) (cong₂ _++_ p (sym eq)) ∙
          ++-assoc (C.emit i) (C.trace w) (A.trace h) ∙ cong (C.emit i ++_) e ∙
          sym (++-assoc (C.emit i) (C.trace u) (C.trace k))

        use : ∀ {d} {n : Match _ d} (v : C.Run _ d) →
          Fits (C.trace v) (C.trace f) → Finish n v f
        use {n = n} (pcons j v) fit = consume n j v fit
        use {n = n} pnil _ with block n (wf _) f tt
        ... | _ , _ , _ , _ , pnil , () , _
        ... | _ , _ , r , h , pcons j v , _ , p , fit with consume r j v fit
        ... | b , z , s , l , k , e =
          b , z , s , ccat h l , k , A.traceSeq h l ∙ cong (_++ A.trace l) p ∙ e

      -- CompCert changes the matching relation (f2b_match_states).
      -- Keeping the original relation gives observation with slack.
      -- For example, one abstract write might take a silent setup step
      -- and a visible write. Stopping after setup leaves the write in k.
      -- Thus we claim neither silent slack nor a fixed cost bound.
      observable : Observability bridge (anyTransition C.runs)
      observable (_ , _ , m) f with finish f m pnil tt
      ... | b , d , n , h , k , p =
        (b , d , n) , ((h , ccat f k) , p ∙ sym (C.traceSeq f k)) , k , _ , refl

      -- Storing k at the new endpoint in withSlack (converseSpan bridge)
      -- gives an exact lift from an original match. CompCert's before
      -- case can instead leave the abstract step pending until its input
      -- arrives. An arbitrary stored plan might predict the wrong input.
      stored : StrongRealizabilityFromCrossingPoints bridge (anyTransition C.runs) tt*
      stored = liftFromObservation bridge (anyTransition C.runs) tt* observable

  private module Fixed = Inputs _≡_

  -- Without input choices, we can replay any interrupted run if the
  -- abstract computation can step whenever the concrete one can.
  -- The next concrete step need only be unique in its events and
  -- destination. Proofs of the step may differ.
  deterministic→observability : Ranked → Fixed.NoChoice → Fixed.CanRespond →
    Observability bridge (anyTransition C.runs)
  deterministic→observability sim unique respond =
    Fixed.Replay.observable sim (λ i j _ _ _ → unique i j) respond
      (λ e t → _ , e , fits (A.emit e) t)
    where
    fits : ∀ s t → Fixed.Fits s t
    fits [] _ = tt
    fits (_ ∷ _) [] = tt
    fits (_ ∷ s) (_ ∷ t) = (λ p → p) , fits s t

  -- CompCert's safe concerns going wrong. A Towers safe point
  -- concerns crossing between computations. Either can hold alone.
  module Safety (Final : A.State → Type₀) where
    -- After any silent prefix we can return a result or take a step.
    Safe : A.State → Type₀
    Safe a = ∀ {b} (f : A.Run a b) → A.trace f ≡ [] →
      Final b ⊎ (Σ[ z ∈ A.State ] A.Step b z)

    -- Safety alone need not survive a visible input. For a guarantee
    -- on arbitrary runs we restrict the bridge to programs that stay
    -- safe after every possible sequence of inputs.
    Defined : A.State → Type₀
    Defined a = ∀ {b} → A.Run a b → Safe b

    -- Only the state relation changes. All matching pairs of runs
    -- between the retained states still belong to the bridge.
    module Good = Diagram events A C (λ a c → Match a c × Defined a)

    -- A final abstract state needs no further realization if a related
    -- concrete state cannot step. Otherwise safety supplies a step.
    canRespond : (∀ {a c d} → Match a c → Final a → C.Step c d → ⊥) →
      ∀ {a c d} → Match a c × Defined a → C.Step c d → Σ[ b ∈ A.State ] A.Step a b
    canRespond stopped (m , safe) i with safe pnil pnil refl
    ... | inl done = Cubical.Data.Empty.rec (stopped m done i)
    ... | inr step = step

    -- The safety guard of bsim_simulation suffices for exact
    -- observation on this restricted bridge. A step with undefined
    -- behavior elsewhere creates no obligation here.
    safeBackward→observability :
      (∀ {a c d} (m : Match a c) → Safe a → (i : C.Step c d) → Back.Reply m i) →
      Observability Good.bridge (noSlack C.runs)
    -- Each abstract reply becomes part of the prefix establishing
    -- safety at the next challenge.
    safeBackward→observability answer = Restricted.backward→observability reply
      where
      module Restricted = Backward events A C (λ a c → Match a c × Defined a)
      reply : Restricted.Back.MatchSteps
      reply (n , ok) i with answer n (ok pnil) i
      ... | b , r , f , p = b , (r , λ h → ok (ccat f h)) , f , p

-- The abstract computation runs forever. The concrete scheduler can
-- keep running the program or silently park it forever. Receptiveness
-- cannot help us replay a choice that delivered no input.
module Scheduler where
  open Semantics

  loop : Semantics Unit
  loop .graph .Node = Unit
  loop .graph .Edge _ _ = Unit
  loop .states = isSetUnit
  loop .steps _ _ = isSetUnit
  loop .emit _ = []

  -- true means runnable. Only a runnable state can schedule a step.
  scheduler : Semantics Unit
  scheduler .graph .Node = Bool
  scheduler .graph .Edge c _ = c ≡ true
  scheduler .states = isSetBool
  scheduler .steps _ _ = isProp→isSet (isSetBool _ _)
  scheduler .emit _ = []

  module D = Diagram isSetUnit loop scheduler (λ _ c → c ≡ true)
  module I = Comparison.Inputs isSetUnit loop scheduler (λ _ c → c ≡ true) _≡_

  -- The forward strategy always schedules the program. Every reply
  -- takes a real step, so the empty order suffices.
  forward : D.Ranked
  forward .D.Ranked._≺_ _ _ = ⊥
  forward .D.Ranked.wf _ = acc (λ _ ())
  forward .D.Ranked.answer m _ = true , refl , pcons m pnil , refl
  forward .D.Ranked.decreases _ _ empty = empty tt

  -- Neither a shortage of abstract work nor a refused input is at fault.
  ready : I.CanRespond × I.Receptive
  ready = (λ _ _ → tt , tt) , (λ _ _ → tt , tt , tt)

  -- If the scheduler parks the program, even unlimited slack cannot
  -- get back to a related state.
  unobservable : Observability D.bridge (anyTransition (runs scheduler)) → ⊥
  unobservable obs with obs (tt , true , refl) (pcons {x = false} refl pnil)
  ... | (_ , _ , m) , _ , pnil , _ = false≢true m
  ... | _ , _ , pcons e _ , _ = false≢true e
