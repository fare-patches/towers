{-
  History lets us extend an account after each step, however the
  machine continues. With prophecy we can explain a finished run
  by working backwards. A debugger or a migration may need an
  answer sooner. WithHistory lets us keep the past across calls
  and wait only until the prediction is settled.

  The bridge is the machine with auxiliary state. Its concrete leg
  forgets that state. Its abstract leg gives the refinement mapping.
  This reading requires agreement on events and appropriate initial
  states. We work with finite runs, allowing a step to map to a run.
  Abadi1991 also constrains individual steps, externally visible
  states and infinite behaviors. Their completeness theorem, under
  hypotheses including finite invisible nondeterminism and internal
  continuity, goes beyond the finite results here. CompCert.Diagram
  already records every pair of finite runs with matching events
  between related states. Which of those accounts can we extend?

  Compare Lynch1995 and Attiya2019. We lift in the direction of
  concrete execution for a forward simulation. CompCert calls the
  corresponding compiler obligation backward simulation because
  the compiler goes from abstract source to concrete target.

  Refinement alone gives no way to request an abstract transition.
  In particular, a machine with no steps can pass the finite trace
  test at any paired start. See Straight.Realizability for the
  converse obligation and Straight.Liveness for progress.
-}
module Towers.Appendix.Refinement where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.Data.List
open import Cubical.Data.Unit using (tt*)
open import Cubical.Data.Graph.Path as G using (pnil; pcons; ccat)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (span; converseSpan)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Towers.Straight.Base
open import Towers.Test using (noSlack; anyTransition)
open import Towers.Straight.Observability using (Observability)
open import Towers.Straight.Return using (Trip)
open import Towers.Straight.Realizability using
  (StrongRealizabilityForAllTransitions; isStronglyRealizableForAllTransitions; Realization)
open import Towers.Appendix.CompCert using (Semantics)
open import Towers.Appendix.Simulation using (PreservesEffects)
open import Towers.Appendix.DeltaLens using (DeltaLens)
open import Towers.Appendix.FreeEdits using (freeEdits)

-- Without auxiliary variables the concrete leg is literally identity.
mapping : {A C : Computation {ℓ-zero}} → Functor C A → StraightImplementation A C
mapping {C = C} F = span C F (𝟙⟨ C ⟩)

module _ {E : Type₀} (A C : Semantics E) where
  private
    module A = Semantics A
    module C = Semantics C

  -- Fix the pair of starts separately. Trace equality on every run
  -- is the safety test we impose on either kind of auxiliary state.
  Sound : Bridge A.runs C.runs → Type₀
  Sound I = PreservesEffects I A.trace C.trace

  record RefinementMapping (a : A.State) (c : C.State) : Type₀ where
    field
      account : Functor C.runs A.runs
      starts : account .Functor.F-ob c ≡ a
      sound : Sound (mapping account)

    -- An empty trace alone might still hide abstract work.
    Stutters : ∀ {x y} → C.Run x y → Type₀
    Stutters g = noSlack A.runs (account .Functor.F-hom g)

module History {E : Type₀} {A : Computation} (C : Semantics E)
               (I : Bridge A (Semantics.runs C)) where
  open Bridge I
  module C = Semantics C
  private reversed = converseSpan I

  -- H4 on individual steps. The bridge run includes any bookkeeping.
  StepLifts = (x : B.ob) {c : C.State} (e : C.Step (concreteState x) c) →
    Realization reversed (anyTransition A) x (pcons e pnil)

  isHistory = (x : B.ob) {c : C.State} (e : C.Step (concreteState x) c) →
    ∥ Realization reversed (anyTransition A) x (pcons e pnil) ∥₁

  -- Existence for each run, a choice for each run, and a choice
  -- respecting batching are three distinct specifications.
  Mere = isStronglyRealizableForAllTransitions reversed
  Chosen = StrongRealizabilityForAllTransitions reversed
  Coherent = DeltaLens reversed

  private
    LiftOf = Realization reversed (anyTransition A)
    Now = Trip I (noSlack C.runs)

    remove : ∀ x {c} (g : C.Run (concreteState x) c) → Now x g → LiftOf x g
    remove x g (y , h , k , (p , q) , e) =
      y , h , tt* , p , (e ◁ (λ i → ccat g (q i))) ▷ G.++pnil g

    insertId : ∀ x {c} (g : C.Run (concreteState x) c) → LiftOf x g → Now x g
    insertId x g (y , h , _ , p , q) =
      subst (λ (r : Σ C.State (C.Run (concreteState x))) → Now x (r .snd))
        (λ i → p i , q i)
        (y , h , pnil , (refl , refl) , sym (G.++pnil _))

  immediate : Observability I (noSlack C.runs) → Chosen
  immediate obs x g _ = remove x g (obs x g)

  observe : Chosen → Observability I (noSlack C.runs)
  observe choose x g = insertId x g (choose x g tt*)

  isObservableNow = (x : B.ob) {c : C.State} (g : C.Run (concreteState x) c) →
    ∥ Trip I (noSlack C.runs) x g ∥₁

  mere→observable : Mere → isObservableNow
  mere→observable m x g = PT.map (insertId x g) (m x g tt*)

  observable→mere : isObservableNow → Mere
  observable→mere m x g _ = PT.map (remove x g) (m x g)

  -- Mere existence also extends from steps to finite paths. Keep
  -- both choices under truncation when joining the two lifts.
  mereSteps : Mere → isHistory
  mereSteps m x e = m x (pcons e pnil) tt*

  private
    follow : isHistory → ∀ {c d} (g : C.Run c d) (x : B.ob) (p : concreteState x ≡ c) →
      ∥ Σ[ y ∈ B.ob ] Σ[ h ∈ B [ x , y ] ] Σ[ q ∈ concreteState y ≡ d ]
        PathP (λ i → C.Run (p i) (q i)) (concreteTransition h) g ∥₁
    follow step pnil x p = PT.∣ x , B.id , p ,
      concreteLeg .Functor.F-id ◁ (λ i → pnil {v = p i}) ∣₁
    follow step (pcons {x = d} e g) x p = PT.rec PT.isPropPropTrunc
      (λ { (y , h , q , s) → PT.map (λ { (z , k , r , t) →
        z , h B.⋆ k , r , concreteLeg .Functor.F-seq h k ◁ (λ i → ccat (s i) (t i)) })
        (follow step g y q) })
      (J (λ c u → (i : C.Step c d) →
        ∥ Σ[ y ∈ B.ob ] Σ[ h ∈ B [ x , y ] ] Σ[ q ∈ concreteState y ≡ d ]
          PathP (λ j → C.Run (u j) (q j)) (concreteTransition h) (pcons i pnil) ∥₁)
        (λ i → PT.map (λ { (y , h , _ , q , s) → y , h , q , s }) (step x i)) p e)

  merePaths : isHistory → Mere
  merePaths step x g _ = PT.map (λ { (y , h , q , s) → y , h , tt* , q , s })
    (follow step g x refl)

  forget : Chosen → Mere
  forget choose x g _ = PT.∣ choose x g tt* ∣₁

  steps : Chosen → StepLifts
  steps choose x e = choose x (pcons e pnil) tt*

  -- Paths remember every step. On this domain we can make the
  -- choices coherent by replaying just the answers on generators.
  -- This may change the original answer on a composite.
  lens : StepLifts → Coherent
  lens step = freeEdits C.graph C.states C.steps reversed
    (λ x f → λ { (e , p) → subst (Realization reversed (anyTransition A) x) p (step x e) })

  history→observation : StepLifts → Observability I (noSlack C.runs)
  history→observation step = observe (DeltaLens.realize (lens step))

  observation→history : Observability I (noSlack C.runs) → StepLifts
  observation→history obs = steps (immediate obs)

-- What makes a choice prophetic? The metacomputation chooses a
-- bridge run in both History and Prophecy. The difference is what
-- it knows when it commits. With history, after each step we can
-- commit to an explanation that we can extend however the machine
-- continues. With prophecy, two runs sharing a prefix may require
-- different explanations of that very prefix.
--
-- Distinguish when a choice occurs in the run from when we choose
-- the run. Working backwards, we can use the last step to decide
-- which choice to record at the first. See Examples.Prophecy.
--
-- Reverse time on the concrete leg, keeping the two machines in
-- their original roles. The endpoint may be any represented state,
-- not necessarily a halted state.
module Prophecy {E : Type₀} {A : Computation} (C : Semantics E)
                (I : Bridge A (Semantics.runs C)) where
  open Bridge I
  module C = Semantics C

  Back : ∀ {c d} → C.Run c d → Observations d → Type₀
  Back {c} g (y , p) = Σ[ x ∈ B.ob ] Σ[ h ∈ B [ x , y ] ]
    Σ[ q ∈ concreteState x ≡ c ] PathP (λ i → C.Run (q i) (p i)) (concreteTransition h) g

  -- P4' for single steps.
  StepLifts = ∀ {c d} (e : C.Step c d) (y : Observations d) → Back (pcons e pnil) y

  -- Pick the prediction at the end first. No finiteness of fibers
  -- is used here. P6 matters for a single choice along an infinite run.
  finite : StepLifts → ∀ {c d} (g : C.Run c d) (end : Observations d) → Back g end
  finite step pnil (y , p) =
    y , B.id , p , concreteLeg .Functor.F-id ◁ (λ i → pnil {v = p i})
  finite step (pcons e g) end with finite step g end
  ... | y , k , p , r with step e (y , p)
  ... | x , h , q , s =
    x , h B.⋆ k , q , concreteLeg .Functor.F-seq h k ◁ (λ i → ccat (s i) (r i))

  -- For a step proof we can name its target by the concrete projection.
  atEnd : (∀ {c} (y : B.ob) (e : C.Step c (concreteState y)) →
    Back (pcons e pnil) (y , refl)) → StepLifts
  atEnd single {c} e (y , p) = J (λ d q → (i : C.Step c d) →
    Back (pcons i pnil) (y , q)) (single y) p e

  -- Keep only boundaries where the state below fixes the prediction.
  -- This state may include history (see WithHistory below). A backward
  -- explanation must then agree with the commitment made at departure.
  -- Learning the answer later cannot justify revising that commitment.
  module Waiting {X : Type₀} (at : X → B.ob) where
    open import Cubical.Categories.Span.Map using (module InducedSpan)
    open import Towers.Straight.Return using (CrossingPointReachability)
    open import Towers.Test using (Test)
    open InducedSpan I at public using () renaming (inducedSpan to bridge)

    Fixed = (x : X) (u : Observations (concreteState (at x))) → u ≡ (at x , refl)

    -- This works for the actual continuation, whoever chose it.
    explain : StepLifts → Fixed → (x y : X) →
      (g : C.Run (concreteState (at x)) (concreteState (at y))) →
      Σ[ h ∈ B [ at x , at y ] ] concreteTransition h ≡ g
    explain step fixed x y g with finite step g (at y , refl)
    ... | z , h , p , q =
      subst (λ (u : Observations (concreteState (at x))) →
        Σ[ k ∈ B [ u .fst , at y ] ]
          PathP (λ i → C.Run (u .snd i) (concreteState (at y))) (concreteTransition k) g)
        (fixed x (z , p)) (h , q)

    -- Whatever budget buys a return to a boundary buys observation.
    -- Reachability lets us pick the continuation. For passive waiting
    -- we must separately show that execution will reach a boundary.
    wait : StepLifts → Fixed → (S : Test C.runs) →
      CrossingPointReachability bridge S → Observability bridge S
    wait step fixed S reach x g =
      let y , k , ok = reach x g
          h , eq = explain step fixed x y (ccat g k)
      in y , h , k , ok , eq

-- B → H forgets the prediction. H → C forgets the history. At a
-- safe point, knowing H must settle the prediction, but knowing C
-- need not settle the history. We keep the same safe points X and
-- postcompose their concrete leg, avoiding a second copy of H.
module WithHistory {E : Type₀} {A : Computation} (H C : Semantics E)
                   (I : Bridge A (Semantics.runs H))
                   {X : Type₀} (at : X → Bridge.B.ob I)
                   (forget : Functor (Semantics.runs H) (Semantics.runs C)) where
  open import Towers.Test using (Test)
  open import Towers.Straight.Return using (CrossingPointReachability)
  open Functor
  module H = Semantics H
  module C = Semantics C
  module P = Prophecy H I
  module W = P.Waiting at
  module U = Bridge W.bridge
  module Past = History C (converseSpan (mapping forget))

  bridge : Bridge A C.runs
  bridge = span U.B U.abstractLeg (forget ∘F U.concreteLeg)

  -- Forgetting the history must preserve the events we report.
  sound : (events : ∀ {a b} → A [ a , b ] → Cubical.Data.List.List E) →
    PreservesEffects I events H.trace → Sound H C (converseSpan (mapping forget)) →
    PreservesEffects bridge events C.trace
  sound events above below {x} {y} h =
    above {at x} {at y} h ∙ below (U.concreteTransition {x} {y} h)

  -- Charge only the projected continuation to the concrete budget.
  projected : Test C.runs → Test H.runs
  projected S k = S (forget .F-hom k)

  -- First lift the actual concrete prefix from the remembered state.
  -- Observe that history run, then project just its extra work.
  observe : Past.Chosen → (S : Test C.runs) →
    Observability W.bridge (projected S) → Observability bridge S
  observe remember S obs x g with remember (U.concreteState x) g tt*
  ... | z , f , _ , p , q with obs x f
  ... | y , h , k , ok , eq =
    subst (λ (r : Σ C.State (C.Run (Bridge.concreteState bridge x))) →
      Trip bridge S x (r .snd)) (λ i → p i , q i)
      (y , h , forget .F-hom k , ok , cong (forget .F-hom) eq ∙ forget .F-seq f k)

  -- Only the upper projection needs fixed fibers. Reachability too
  -- is relative to the history we actually retained.
  wait : Past.StepLifts → P.StepLifts → W.Fixed → (S : Test C.runs) →
    CrossingPointReachability W.bridge (projected S) → Observability bridge S
  wait history prophecy fixed S reach =
    observe (DeltaLens.realize (Past.lens history)) S
      (W.wait prophecy fixed (projected S) reach)

-- Remember the whole past, even when two different runs end at the
-- same state. A transition between histories is their unique suffix.
module Prefix {E : Type₀} (X : Semantics E) (start : Semantics.State X) where
  open Semantics X
  Past = Σ State (Run start)
  root : Past
  root = start , pnil

  Extends : Past → Past → Type₀
  Extends (x , f) (y , g) = Σ[ h ∈ Run x y ] ccat f h ≡ g

  private
    tail : ∀ {x y} → Run x y → Σ[ z ∈ State ] Run z y
    tail pnil = _ , pnil
    tail (pcons _ h) = _ , h

    cancel : ∀ {x y z} (f : Run x y) (g h : Run y z) → ccat f g ≡ ccat f h → g ≡ h
    cancel pnil g h e = e
    cancel {z = z} (pcons i f) g h e = cancel f g h
      (subst (λ p → PathP (λ j → Run (p j) z) (ccat f g) (ccat f h))
        (states _ _ (cong (λ r → fst (tail r)) e) refl) (λ j → snd (tail (e j))))

  unique : ∀ p q → isProp (Extends p q)
  unique (_ , f) _ (g , p) (h , q) =
    Σ≡Prop (λ _ → runs .Category.isSetHom _ _) (cancel f g h (p ∙ sym q))

  histories : Computation
  histories .Category.ob = Past
  histories .Category.Hom[_,_] = Extends
  histories .Category.id = pnil , G.++pnil _
  histories .Category._⋆_ {x = _ , f} (g , p) (h , q) =
    ccat g h , sym (G.++assoc f g h) ∙ cong (λ r → ccat r h) p ∙ q
  histories .Category.⋆IdL _ = unique _ _ _ _
  histories .Category.⋆IdR _ = unique _ _ _ _
  histories .Category.⋆Assoc _ _ _ = unique _ _ _ _
  histories .Category.isSetHom = isProp→isSet (unique _ _)

  forget : Functor histories runs
  forget .Functor.F-ob = fst
  forget .Functor.F-hom = fst
  forget .Functor.F-id = refl
  forget .Functor.F-seq _ _ = refl

-- From one paired start, history suffices precisely when we can
-- explain every prefix without revising any earlier account.
module Online {E : Type₀} (A C : Semantics E) where
  module A = Semantics A
  module C = Semantics C
  open Functor

  -- Require the same events on each extension, including silent ones.
  -- The root condition fixes the initial abstract state and empty run.
  record Account (a : A.State) (c : C.State) : Type₀ where
    module U = Prefix A a
    module V = Prefix C c
    field
      explain : Functor V.histories U.histories
      onEmpty : explain .F-ob V.root ≡ U.root
      same : ∀ {p q} (h : V.Extends p q) →
        A.trace (explain .F-hom h .fst) ≡ C.trace (h .fst)

  -- Accumulate the replies on single steps. A fresh choice for
  -- a whole run might disagree with the reply to its first step.
  module FromHistory (I : Bridge A.runs C.runs) (sound : Sound A C I)
                     (obs : Observability I (noSlack C.runs)) where
    open Bridge I
    module H = History C I
    private
      one : (x : B.ob) {c d : C.State} → concreteState x ≡ c → (e : C.Step c d) →
        Σ[ y ∈ B.ob ] (concreteState y ≡ d) ×
        (Σ[ f ∈ A.Run (abstractState x) (abstractState y) ] A.trace f ≡ C.emit e)
      one x {d = d} p = J (λ c _ → (e : C.Step c d) →
        Σ[ y ∈ B.ob ] (concreteState y ≡ d) ×
        (Σ[ f ∈ A.Run (abstractState x) (abstractState y) ] A.trace f ≡ C.emit e))
        (λ e → let y , h , _ , q , r = H.observation→history obs x e
               in y , q , abstractTransition h , sound h ∙ (λ i → C.trace (r i)) ∙
                 Cubical.Data.List.++-unit-r _) p

      follow : (x : B.ob) {c d : C.State} → concreteState x ≡ c → C.Run c d →
        Prefix.Past A (abstractState x)
      follow x p pnil = _ , pnil
      follow x p (pcons e g) =
        let y , q , f , _ = one x p e
            b , h = follow y q g
        in b , ccat f h

      more : (x : B.ob) {c d z : C.State} (p : concreteState x ≡ c)
        (g : C.Run c d) (h : C.Run d z) →
        Σ[ t ∈ Prefix.Extends A (abstractState x) (follow x p g) (follow x p (ccat g h)) ]
          A.trace (t .fst) ≡ C.trace h
      more x p pnil h = (follow x p h .snd , refl) , events x p h
        where
        events : ∀ y {c d} (q : concreteState y ≡ c) (g : C.Run c d) →
          A.trace (follow y q g .snd) ≡ C.trace g
        events y q pnil = refl
        events y q (pcons e g) =
          let z , r , f , s = one y q e
          in A.traceSeq f _ ∙ cong₂ Cubical.Data.List._++_ s (events z r g)
      more x p (pcons e g) h =
        let y , q , f , _ = one x p e
            (k , r) , s = more y q g h
        in (k , G.++assoc f _ k ∙ cong (ccat f) r) , s

      extend : (x : B.ob) {u v : Prefix.Past C (concreteState x)}
        (h : Prefix.Extends C (concreteState x) u v) →
        Σ[ t ∈ Prefix.Extends A (abstractState x)
          (follow x refl (u .snd)) (follow x refl (v .snd)) ]
          A.trace (t .fst) ≡ C.trace (h .fst)
      extend x {_ , g} (h , r) = subst (λ v →
        Σ[ t ∈ Prefix.Extends A (abstractState x) (follow x refl g) (follow x refl v) ]
          A.trace (t .fst) ≡ C.trace h) r (more x refl g h)

    online : (x : B.ob) → Account (abstractState x) (concreteState x)
    online x .Account.explain .F-ob (_ , g) = follow x refl g
    online x .Account.explain .F-hom h = extend x h .fst
    online x .Account.explain .F-id = Prefix.unique A _ _ _ _ _
    online x .Account.explain .F-seq _ _ = Prefix.unique A _ _ _ _ _
    online x .Account.onEmpty = refl
    online x .Account.same h = extend x h .snd

  -- Conversely, use the concrete past itself as auxiliary state.
  -- Each request appends to that past. Forgetting it recovers the
  -- requested run exactly, including silent steps.
  module ToHistory {a c} (account : Account a c) where
    open Account account
    bridge : Bridge A.runs C.runs
    bridge = span V.histories (U.forget ∘F explain) V.forget

    starts : (Bridge.abstractState bridge V.root ≡ a) ×
             (Bridge.concreteState bridge V.root ≡ c)
    starts = cong fst onEmpty , refl

    sound : Sound A C bridge
    sound = same

    observable : Observability bridge (noSlack C.runs)
    observable (_ , g) h = (_ , ccat g h) , (h , refl) , pnil ,
      (refl , refl) , sym (G.++pnil h)

-- Strong linearizability (Golab2011). C contains the concrete prefixes,
-- including internal steps if the observer sees them. A orders sequential
-- histories by extension. Legal must check the sequential specification,
-- process histories, pending calls and real-time order (Herlihy1990).
-- Here legality is a parameter. We isolate the extra prefix law.
--
-- The bridge contains *all* legal pairs, with every simultaneous
-- extension between them. Omitting even one such extension could
-- prevent a strong linearization from giving a section.
module Linearization (A C : Computation {ℓ-zero})
                     (thin : ∀ a b → isProp (A [ a , b ]))
                     (Legal : Category.ob C → Category.ob A → Type₀) where
  open import Cubical.Categories.Instances.BinProduct using (_×C_; Fst; Snd)
  open import Cubical.Categories.Span.Map using (module InducedSpan)
  open Functor

  Pointwise = (c : Category.ob C) → Σ[ a ∈ Category.ob A ] Legal c a
  Strong = Σ[ choose ∈ Pointwise ] (∀ {c d} → C [ c , d ] →
    A [ choose c .fst , choose d .fst ])

  Pair = Σ[ c ∈ Category.ob C ] Σ[ a ∈ Category.ob A ] Legal c a
  private
    allPairs : Bridge A C
    allPairs = span (A ×C C) (Fst A C) (Snd A C)
    module P = InducedSpan allPairs (λ (p : Pair) → p .snd .fst , p .fst)

  bridge : Bridge A C
  bridge = P.inducedSpan
  open Bridge bridge

  Section = Σ[ s ∈ Functor C B ] concreteLeg ∘F s ≡ 𝟙⟨ C ⟩

  section : Strong → Section
  section (choose , mono) = s , Functor≡ (λ _ → refl) (λ _ → refl)
    where
    s : Functor C B
    s .F-ob c = c , choose c
    s .F-hom h = mono h , h
    s .F-id = ΣPathP (thin _ _ _ _ , refl)
    s .F-seq _ _ = ΣPathP (thin _ _ _ _ , refl)

  strong : Section → Strong
  strong (s , law) = choose , λ h → (s .F-hom h) .fst
    where
    choose : Pointwise
    choose c = (s .F-ob c) .snd .fst ,
      subst (λ d → Legal d ((s .F-ob c) .snd .fst)) (λ i → law i .F-ob c) ((s .F-ob c) .snd .snd)
