{-
  A forward simulation can handle Parity's disjoint safe points.
  Pair each tick with the least even tick at or beyond it. The lower
  layer can answer two successive ticks with one step and a stutter.

  Appendix.SkewUniversal gives us the functor into the skew bridge.
  We project its states to obtain the enlarged relation and compose
  the ranked step diagrams of Appendix.CompCert. The clocks start at
  zero and run forever. We count one event per odd tick reached in M,
  so the two layers must agree on which half of a pair can stutter.

  InterruptedReply shows where enlarging the relation fails.
  A simulation can use the caller's bit to choose a silent step.
  Interrupt a machine that has already taken that step and we
  cannot both observe without input and still accept either bit.
  This tests the forward step diagram alone. The machine makes a
  nondeterministic choice, so the determinate target hypothesis
  of CompCert's forward-to-backward theorem fails (CompCert2026).
-}
module Towers.Examples.ForwardSimulation where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv; invEquiv; compEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; zero; suc; isSetℕ; znots)
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit; isSetUnit)
open import Cubical.Data.Empty using (⊥; rec)
open import Cubical.Data.List using (List; []; _∷_; length; _++_)
open import Cubical.Data.Graph.Base using (Node; Edge)
open import Cubical.Data.Graph.Path using (pnil; pcons)
open import Cubical.Induction.WellFounded using (acc)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base using (NatTrans; idTrans)
open import Towers.Straight.Base
open import Towers.Straight.AsSkew using (fromStraight)
open import Towers.Skew.Composition using (module Stack)
open import Towers.Skew.Base using (SkewImplementation)
open import Towers.Test using (Test)
open import Towers.Appendix.SkewUniversal using (module Into)
open import Towers.Appendix.CompCert using (Semantics; module Diagram)

module Parity where
  open import Towers.Examples.Fixtures.Parity
  open Functor
  open NatTrans

  -- Take the common future to be the lower clock's reading.
  -- At realization only the upper clock advances to reach it.
  round : Functor M C
  round .F-ob n = evenAtLeast n .fst , evenAtLeast n .snd .fst
  round .F-hom {n} {m} f =
    let _ , e , p = evenAtLeast n
        _ , d , q = evenAtLeast m
    in leastEven e p (evenBound n) d (≤-trans f q)
  round .F-id = isProp≤ _ _
  round .F-seq _ _ = isProp≤ _ _

  -- Use the identity above the lower clock to see its enlarged
  -- relation alone, then insert the actual upper layer.
  module Rounding {X : Computation {ℓ-zero}} (U : Bridge X M) where
    private
      module U = Bridge U
      module L = Bridge lower
      module V = Into U lower U.B
      module K = SkewImplementation
        (Stack.stack (fromStraight U) (fromStraight lower) oneTick oneTick)
      low = round ∘F U.concreteLeg
      future = L.abstractLeg ∘F low
      advance : NatTrans (U.concreteLeg ∘F 𝟙⟨ U.B ⟩) future
      advance .N-ob x = evenAtLeast (U.concreteState x) .snd .snd
      advance .N-hom _ = isProp≤ _ _

    embed : Functor U.B K.B
    embed = V.assemble (𝟙⟨ U.B ⟩ , low , future , advance , idTrans future)

    -- Every selected state really is a realization point.
    crossing : (x : U.B.ob) → Σ[ r ∈ K.RealizationPoint ] K.realizeAt r ≡ embed ⟅ x ⟆
    crossing x = (low ⟅ x ⟆ , x , advance .N-ob x , evenBound (U.concreteState x)) , refl

    -- Project the functor back to a state relation. The two inequalities
    -- are exactly the transition and its simplicity test in the stack.
    Match : U.B.ob → Category.ob C → Type₀
    Match x c = Σ[ t ∈ M [ U.concreteState x , L.abstractState c ] ] oneTick t

    graph : (x : U.B.ob) (c : Category.ob C) →
      Match x c ≃ (K.concreteState (embed ⟅ x ⟆) ≡ c)
    graph x c = propBiimpl→Equiv (isProp× isProp≤ isProp≤)
      (isSetΣ isSetℕ (λ n → isProp→isSet (evenProp n)) _ _)
      (λ { (p , q) → Σ≡Prop evenProp (≤-antisym
        (leastEven (snd k) nk bound (snd c) p)
        (leastEven (snd c) p q (snd k) nk)) })
      (λ e → subst (Match x) e (nk , bound))
      where
      k = low ⟅ x ⟆
      nk = advance .N-ob x
      bound = evenBound (U.concreteState x)

  module Lower = Rounding (idImpl M)
  module Whole = Rounding upper

  private
    pulse = tt ∷ []
    tick : ℕ → List Unit
    tick zero = pulse
    tick (suc zero) = []
    tick (suc (suc n)) = tick n

    phases : ∀ n → Even n → (tick n ≡ pulse) × (tick (suc n) ≡ [])
    phases zero _ = refl , refl
    phases (suc zero) ()
    phases (suc (suc n)) e = phases n e

    next : ℕ → ℕ
    next zero = 1
    next (suc n) = suc (suc (suc n))

    visibleProp : ∀ n → isProp (Visible n)
    visibleProp zero = isPropUnit
    visibleProp (suc n) = evenProp n

  -- Present the same clock states by their atomic steps. The free
  -- runs keep the individual ticks that the order relation forgets.
  open Semantics
  odd allTicks even : Semantics Unit
  odd .graph .Node = Category.ob A
  odd .graph .Edge a b = next (fst a) ≡ fst b
  odd .states = isSetΣ isSetℕ (λ n → isProp→isSet (visibleProp n))
  odd .steps _ _ = isProp→isSet (isSetℕ _ _)
  odd .emit _ = pulse
  allTicks .graph .Node = ℕ
  allTicks .graph .Edge n m = suc n ≡ m
  allTicks .states = isSetℕ
  allTicks .steps _ _ = isProp→isSet (isSetℕ _ _)
  allTicks .emit {n} _ = tick n
  even .graph .Node = Category.ob C
  even .graph .Edge c d = suc (suc (fst c)) ≡ fst d
  even .states = isSetΣ isSetℕ (λ n → isProp→isSet (evenProp n))
  even .steps _ _ = isProp→isSet (isSetℕ _ _)
  even .emit _ = pulse

  Exact : State odd → ℕ → Type₀
  Exact a n = fst a ≡ n

  module Hi = Diagram isSetUnit odd allTicks Exact
  module Lo = Diagram isSetUnit allTicks even Lower.Match

  -- The original lower bridge insists on equality. No reply to
  -- the first tick can end at a concrete state over one.
  module Aligned = Diagram isSetUnit allTicks even (λ n c → n ≡ fst c)

  exactFails : Aligned.MatchSteps → ⊥
  exactFails answer with answer {0} {1} {0 , tt} refl refl
  ... | (k , ek) , p , _ = subst Even (sym p) ek

  -- Compare through an existentially chosen intermediate state.
  Composite : State odd → State even → Type₀
  Composite a c = Σ[ n ∈ ℕ ] Exact a n × Lower.Match n c

  module Both = Diagram isSetUnit odd even Composite

  -- Substituting the upper reading gives precisely the relation
  -- obtained directly from the whole skew stack.
  sameRelation : ∀ a c → Composite a c ≃ Whole.Match a c
  sameRelation a c = compEquiv
    (invEquiv (Σ-assoc-≃ {B = Exact a} {C = λ n _ → Lower.Match n c}))
    (Σ-contractFst {B = λ pair → Lower.Match (fst pair) c} (isContrSingl (fst a)))

  -- The very relation used by the composed simulation is the graph
  -- of the concrete projection of our functor into the skew bridge.
  compositeGraph : ∀ a c → Composite a c ≃
    (SkewImplementation.concreteState
      (Stack.stack (fromStraight upper) (fromStraight lower) oneTick oneTick)
      (Whole.embed ⟅ a ⟆) ≡ c)
  compositeGraph a c = compEquiv (sameRelation a c) (Whole.graph a c)

  initial : Composite (0 , tt) (0 , tt)
  initial = 0 , refl , ≤-refl , ≤-sucℕ

  -- From zero the first odd tick takes one step. Thereafter take
  -- a silent step to an even tick, then emit the next pulse.
  high : Hi.MatchSteps
  high {zero , _} {b} {n} m e =
    1 , sym e , pcons (cong suc (sym m)) pnil , cong (_++ []) (cong tick m)
  high {suc k , ek} {b} {n} m e =
    _ , sym e , pcons {x = suc (suc k)} (cong suc (sym m)) (pcons refl pnil) ,
    sym (cong₂ _++_ (cong tick (sym m) ∙ snd (phases k ek))
      (cong (_++ []) (fst (phases k ek))))

  private
    quiet : ∀ n → Even (suc n) → tick n ≡ []
    quiet zero ()
    quiet (suc k) e = snd (phases k e)

  -- A step from an even tick spends two concrete ticks. The next
  -- step spends none. Its new match is exact, so it cannot skip again.
  low : Lo.MatchSteps
  low {n} {m} {k , ek} (p , q) e with ≤-split p
  ... | inl ahead =
    (k , ek) , (subst (_≤ k) e ahead , ≤-suc (subst (k ≤_) e q)) ,
    pnil , quiet n (subst Even (≤-antisym q ahead) ek)
  ... | inr same =
    (suc (suc n) , en) , (subst (_≤ suc (suc n)) e ≤-sucℕ ,
      subst (λ j → suc (suc n) ≤ suc j) e ≤-refl) ,
    pcons (cong (λ j → suc (suc j)) (sym same)) pnil , fst (phases n en)
    where en = subst Even (sym same) ek

  lowerSimulation : Lo.Ranked
  lowerSimulation .Lo.Ranked._≺_ x y = Even (fst x) × Even (suc (fst y))
  lowerSimulation .Lo.Ranked.wf _ =
    acc λ x p → acc λ _ q → rec (disjoint (fst x) (fst p) (snd q))
  lowerSimulation .Lo.Ranked.answer = low
  lowerSimulation .Lo.Ranked.decreases {n} {m} {k , ek} (p , q) e empty with ≤-split p
  ... | inl ahead = subst Even e en , en
    where en = subst Even (≤-antisym q ahead) ek
  ... | inr _ = rec (empty tt)

  -- Run the lower strategy on the entire reply of the upper one.
  -- The trace equalities compose even when the second tick stutters.
  compose : Hi.MatchSteps → Lo.MatchSteps → Both.MatchSteps
  compose hi lo {a} {b} (n , u , l) e with hi {a} {b} {n} u e
  ... | m , v , g , p with Lo.matchRun lo l g
  ... | d , w , h , q = d , (m , v , w) , h , p ∙ q

  private
    -- Every source step emits a pulse, hence any matching reply
    -- contains at least one step. The empty order suffices.
    module Audible (T : Semantics Unit) (R : State odd → State T → Type₀) where
      module D = Diagram isSetUnit odd T R

      nonempty : ∀ {x y} (g : Run T x y) → pulse ≡ trace T g → Plus T g
      nonempty pnil e = rec (znots (cong length (sym e)))
      nonempty (pcons _ _) _ = tt

      ranked : D.MatchSteps → D.Ranked
      ranked answer .D.Ranked._≺_ _ _ = ⊥
      ranked answer .D.Ranked.wf _ = acc λ _ ()
      ranked answer .D.Ranked.answer = answer
      ranked answer .D.Ranked.decreases m e empty =
        let _ , _ , g , p = answer m e in empty (nonempty g p)

  upperSimulation : Hi.Ranked
  upperSimulation = Audible.ranked allTicks Exact (λ {a b n} → high {a} {b} {n})

  compositeSimulation : Both.Ranked
  compositeSimulation = Audible.ranked even Composite
    (λ {a b c} → compose (λ {x y n} → high {x} {y} {n}) low {a} {b} {c})

-- Suppose the caller chooses a bit. A proof that sees the request
-- first can always pick the right silent step. A running machine
-- may already have taken the wrong one when we interrupt it.
module InterruptedReply where
  open import Cubical.Data.Bool using (Bool; true; false; isSetBool; true≢false)
  open import Cubical.Data.Maybe using (Maybe; just; nothing; isOfHLevelMaybe)
  open import Cubical.Data.List using (cons-inj₁; ¬cons≡nil)
  open import Towers.Straight.Observability using (Observability)
  open Semantics

  -- Every input is admissible after every sequence of inputs.
  spec : Semantics Bool
  spec .graph .Node = Unit
  spec .graph .Edge _ _ = Bool
  spec .states = isSetUnit
  spec .steps _ _ = isSetBool
  spec .emit b = b ∷ []

  -- Choose silently, accept only the chosen bit, then start again.
  private
    EdgeOf : Maybe Bool → Maybe Bool → Type₀
    EdgeOf nothing nothing = ⊥
    EdgeOf nothing (just _) = Unit
    EdgeOf (just _) nothing = Unit
    EdgeOf (just _) (just _) = ⊥

    unique : ∀ x y → isProp (EdgeOf x y)
    unique nothing nothing ()
    unique nothing (just _) = isPropUnit
    unique (just _) nothing = isPropUnit
    unique (just _) (just _) ()

  machine : Semantics Bool
  machine .graph .Node = Maybe Bool
  machine .graph .Edge = EdgeOf
  machine .states = isOfHLevelMaybe 0 isSetBool
  machine .steps x y = isProp→isSet (unique x y)
  machine .emit {nothing} _ = []
  machine .emit {just b} _ = b ∷ []

  Ready : Unit → Maybe Bool → Type₀
  Ready _ nothing = Unit
  Ready _ (just _) = ⊥

  module D = Diagram isSetBool spec machine Ready

  initial : Ready tt nothing
  initial = tt

  -- Match every input in two steps. No reply stutters.
  forward : D.Ranked
  forward .D.Ranked._≺_ _ _ = ⊥
  forward .D.Ranked.wf _ = acc λ _ ()
  forward .D.Ranked.answer {c = nothing} _ b =
    nothing , tt , pcons {x = just b} tt (pcons tt pnil) , refl
  forward .D.Ranked.answer {c = just _} () _
  forward .D.Ranked.decreases {c = nothing} _ _ empty = empty tt
  forward .D.Ranked.decreases {c = just _} () _ _

  -- Every concrete prefix has a source trace, even halfway through
  -- a reply. Returning to Ready may consume one more input.
  explain : (bs : List Bool) → Σ[ f ∈ Run spec tt tt ] trace spec f ≡ bs
  explain [] = pnil , refl
  explain (b ∷ bs) with explain bs
  ... | f , p = pcons b f , cong (b ∷_) p

  oneStep : Test (runs machine)
  oneStep pnil = Unit
  oneStep (pcons _ pnil) = Unit
  oneStep (pcons _ (pcons _ _)) = ⊥

  finish : Observability D.bridge oneStep
  finish (_ , just _ , ()) _
  finish (_ , nothing , _) {nothing} g =
    let f , p = explain (trace machine g)
    in (tt , nothing , tt) , ((f , g) , p) , pnil , tt ,
      sym (Category.⋆IdR (runs machine) g)
  finish (_ , nothing , _) {just b} g =
    let h = g ⋆⟨ runs machine ⟩ pcons {w = nothing} tt pnil
        f , p = explain (trace machine h)
    in (tt , nothing , tt) , ((f , h) , p) , pcons tt pnil , tt , refl

  noInput : Test (runs machine)
  noInput k = trace machine k ≡ []

  private
    stuck : ∀ {d} (k : Run machine (just false) d) →
      noInput k → d ≡ just false
    stuck pnil _ = refl
    stuck (pcons _ _) silent = rec (¬cons≡nil silent)

    refused : ∀ {d} (g : Run machine (just false) d) →
      (true ∷ []) ≡ trace machine g → ⊥
    refused pnil p = ¬cons≡nil p
    refused (pcons _ _) p = true≢false (cons-inj₁ p)

  -- Enlarging the relation cannot help. Observation after committing
  -- to false must leave the machine there. At any source state the
  -- caller may still request true, which no concrete run can supply.
  module Any (Match : Unit → Maybe Bool → Type₀) where
    private module S = Diagram isSetBool spec machine Match

    impossible : Match tt nothing → S.MatchSteps →
      Observability S.bridge noInput → ⊥
    impossible start answer observe
      with observe (tt , nothing , start) (pcons {x = just false} tt pnil)
    ... | (a , d , m) , _ , k , silent , _
      with answer {a} {tt} {just false} (subst (Match a) (stuck k silent) m) true
    ... | _ , _ , g , p = refused g p
