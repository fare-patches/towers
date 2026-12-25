{-
  Does splitting a request change the answer? First try a dial
  with and without memory, then vary the slack allowed for a
  response. Batching asks the same question of the even clock.

  The caller asks for a toggle. We implement it by turning a dial
  a quarter turn in either direction. Only the parity of the number
  of quarter turns matters to the caller.

  Two toggles cancel. Batching them gives an empty request.
  Batching two empty requests forces the empty answer to be zero.
  Repeating either quarter turn instead gives a half turn.

  Here turns are effects of transitions. The bridge has just one
  state, so it cannot remember to reverse direction next time.
  Even with StrongInterpretability and exact realization of every
  request, the abstract leg admits no delta lens. Give the bridge
  one bit of memory and the same two computations admit a lens.
-}
module Towers.Examples.DeltaLens where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Bool using (Bool; false; true; isSetBool; true≢false)
open import Cubical.Data.Empty using (⊥; rec)
open import Cubical.Data.Unit using (Unit; tt; tt*; isPropUnit; isSetUnit)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base using (Functor; 𝟙⟨_⟩; _∘F_)
open import Cubical.Categories.Span.Base using (span)
open import Towers.Straight.Base
open import Towers.Straight.Realizability using (StrongRealizabilityForAllTransitions)
open import Towers.Straight.Interpretability using (StrongInterpretability; strongInterpretabilityId)
open import Towers.Appendix.DeltaLens using (DeltaLens; module Strategy)

private
  flipBit : Bool → Bool
  flipBit false = true
  flipBit true = false

  -- Addition modulo two. The left argument tells us whether to toggle.
  _+₂_ : Bool → Bool → Bool
  false +₂ y = y
  true  +₂ y = flipBit y

  Two : Computation {ℓ-zero}
  Two .Category.ob = Unit
  Two .Category.Hom[_,_] _ _ = Bool
  Two .Category.id = false
  Two .Category._⋆_ = _+₂_
  Two .Category.⋆IdL _ = refl
  Two .Category.⋆IdR false = refl
  Two .Category.⋆IdR true = refl
  Two .Category.⋆Assoc false _ _ = refl
  Two .Category.⋆Assoc true false _ = refl
  Two .Category.⋆Assoc true true false = refl
  Two .Category.⋆Assoc true true true = refl
  Two .Category.isSetHom = isSetBool

  -- Store the low bit first. A quarter turn flips it, carrying into
  -- the high bit precisely when the low bit was set.
  Turn = Bool × Bool

  quarter : Turn → Turn
  quarter t = flipBit (fst t) , (fst t +₂ snd t)

  -- Addition modulo four.
  _+₄_ : Turn → Turn → Turn
  (false , false) +₄ t = t
  (true  , false) +₄ t = quarter t
  (false , true)  +₄ t = quarter (quarter t)
  (true  , true)  +₄ t = quarter (quarter (quarter t))

  -- Move a quarter turn across the boundary between two requests.
  carry : (s t : Turn) → (quarter s +₄ t) ≡ quarter (s +₄ t)
  carry (false , false) t = refl
  carry (true  , false) t = refl
  carry (false , true)  t = refl
  carry (true  , true)  (false , false) = refl
  carry (true  , true)  (false , true)  = refl
  carry (true  , true)  (true  , false) = refl
  carry (true  , true)  (true  , true)  = refl

  Four : Computation {ℓ-zero}
  Four .Category.ob = Unit
  Four .Category.Hom[_,_] _ _ = Turn
  Four .Category.id = false , false
  Four .Category._⋆_ = _+₄_
  Four .Category.⋆IdL _ = refl
  Four .Category.⋆IdR (false , false) = refl
  Four .Category.⋆IdR (true  , false) = refl
  Four .Category.⋆IdR (false , true) = refl
  Four .Category.⋆IdR (true  , true) = refl
  Four .Category.⋆Assoc (false , false) s t = refl
  Four .Category.⋆Assoc (true  , false) s t = carry s t
  Four .Category.⋆Assoc (false , true) s t =
    carry (quarter s) t ∙ cong quarter (carry s t)
  Four .Category.⋆Assoc (true , true) s t =
    carry (quarter (quarter s)) t ∙
    cong quarter (carry (quarter s) t ∙ cong quarter (carry s t))
  Four .Category.isSetHom = isSet× isSetBool isSetBool

  -- Reduction modulo two forgets half turns.
  parity : Functor Four Two
  parity .Functor.F-ob _ = tt
  parity .Functor.F-hom t = fst t
  parity .Functor.F-id = refl
  parity .Functor.F-seq (false , false) _ = refl
  parity .Functor.F-seq (true  , false) _ = refl
  parity .Functor.F-seq (false , true) (false , _) = refl
  parity .Functor.F-seq (false , true) (true  , _) = refl
  parity .Functor.F-seq (true  , true) (false , _) = refl
  parity .Functor.F-seq (true  , true) (true  , _) = refl

-- The concrete computation remembers the full turn modulo four.
dial : StraightImplementation Two Four
dial = span Four parity 𝟙⟨ Four ⟩

-- The concrete leg is the identity, so even the bridge run is recoverable.
strong : StrongInterpretability dial
strong = strongInterpretabilityId {A = Four}

-- Always choose zero or one quarter turn. This even respects identity.
exact : StrongRealizabilityForAllTransitions dial
exact _ {tt} f _ = tt , (f , false) , tt* , refl , refl

private
  -- Both odd turns double to a half turn.
  twiceOdd : (t : Turn) → fst t ≡ true → snd (t +₄ t) ≡ true
  twiceOdd (false , _) p = rec (true≢false (sym p))
  twiceOdd (true , false) _ = refl
  twiceOdd (true , true) _ = refl

  -- Only zero can be added to itself without changing it.
  idempotent : (t : Turn) → (t +₄ t) ≡ t → t ≡ (false , false)
  idempotent (false , false) _ = refl
  idempotent (false , true) p = rec (true≢false (sym (cong snd p)))
  idempotent (true , false) p = rec (true≢false (sym (cong fst p)))
  idempotent (true , true) p = rec (true≢false (sym (cong fst p)))

-- Composition alone fails for every exact realization strategy.
noBatching : (choose : StrongRealizabilityForAllTransitions dial) →
  Strategy.PreservesComposition dial choose → ⊥
noBatching choose batch = true≢false
  (sym (twiceOdd turn odd) ∙ cong (λ (t : Turn) → snd t) doubles)
  where
  module D = Strategy dial choose

  answer : Unit → Bool → Turn
  answer x f = snd (D.chosen x {tt} f)

  turn = answer tt true

  -- Exactness forces an odd turn for a toggle.
  odd : fst turn ≡ true
  odd = choose tt {tt} true tt* .snd .snd .snd .snd

  -- A second identical request starts at the sole state again.
  twice : (f : Bool) → (answer tt f +₄ answer tt f) ≡ answer tt (f +₂ f)
  twice f =
    sym (cong (answer tt f +₄_) (cong₂ answer
      (isPropUnit (fst (D.chosen tt {tt} f)) tt) (transportRefl f))) ∙
    cong (λ (p : Unit × Turn) → snd p) (sym (batch tt {tt} {tt} f f))

  -- Two toggles give the empty request. Two empty requests force zero.
  doubles : (turn +₄ turn) ≡ (false , false)
  doubles = twice true ∙ idempotent (answer tt false) (twice false)

noDeltaLens : DeltaLens dial → ⊥
noDeltaLens lens = noBatching (DeltaLens.realize lens) (DeltaLens.composition lens)

private
  -- The bit records the direction of the next quarter turn. Each
  -- pair of bit values determines the entire change modulo four.
  Memory : Computation {ℓ-zero}
  Memory .Category.ob = Bool
  Memory .Category.Hom[_,_] _ _ = Unit
  Memory .Category.id = tt
  Memory .Category._⋆_ _ _ = tt
  Memory .Category.⋆IdL _ = refl
  Memory .Category.⋆IdR _ = refl
  Memory .Category.⋆Assoc _ _ _ = refl
  Memory .Category.isSetHom = isSetUnit

  -- Changing direction twice makes the second turn undo the first.
  turns : Functor Memory Four
  turns .Functor.F-ob _ = tt
  turns .Functor.F-hom {false} {y} _ = y , false
  turns .Functor.F-hom {true} {y} _ = flipBit y , flipBit y
  turns .Functor.F-id {false} = refl
  turns .Functor.F-id {true} = refl
  turns .Functor.F-seq {false} {false} _ _ = refl
  turns .Functor.F-seq {false} {true} {false} _ _ = refl
  turns .Functor.F-seq {false} {true} {true} _ _ = refl
  turns .Functor.F-seq {true} {false} {false} _ _ = refl
  turns .Functor.F-seq {true} {false} {true} _ _ = refl
  turns .Functor.F-seq {true} {true} _ _ = refl

-- Only the bridge changes. The concrete state still carries no bit.
remember : StraightImplementation Two Four
remember = span Memory (parity ∘F turns) turns

-- A toggle reverses the direction for next time. The two directions
-- implement the same toggle but cancel in pairs, as batching requires.
alternate : DeltaLens remember
alternate .DeltaLens.realize false {tt} f _ = f , tt , tt* , refl , refl
alternate .DeltaLens.realize true {tt} false _ = true , tt , tt* , refl , refl
alternate .DeltaLens.realize true {tt} true _ = false , tt , tt* , refl , refl
alternate .DeltaLens.identity false = refl
alternate .DeltaLens.identity true = refl
alternate .DeltaLens.composition false {tt} {tt} false g = refl
alternate .DeltaLens.composition false {tt} {tt} true false = refl
alternate .DeltaLens.composition false {tt} {tt} true true = refl
alternate .DeltaLens.composition true {tt} {tt} false false = refl
alternate .DeltaLens.composition true {tt} {tt} false true = refl
alternate .DeltaLens.composition true {tt} {tt} true false = refl
alternate .DeltaLens.composition true {tt} {tt} true true = refl

-- If a toggle itself counts as simple, its inverse is another toggle.
-- We can absorb every request into the stored slack and never turn
-- the dial at all. This is a different way of remembering one bit.
module Absorb where
  open import Towers.Appendix.SlackSpan using (withSlack)
  open import Towers.Test using (anyTransition)

  delayed = withSlack dial (anyTransition Two)

  private
    -- The old advance equals the request followed by the new advance.
    cancel : (p f : Bool) → (p +₂ false) ≡ (f +₂ (f +₂ p))
    cancel false false = refl
    cancel true false = refl
    cancel false true = refl
    cancel true true = refl

  -- The slack bit flips with each toggle. The concrete run is zero.
  stationary : DeltaLens delayed
  stationary .DeltaLens.realize (((tt , tt) , p) , tt*) {tt} f _ =
    (((tt , tt) , f +₂ p) , tt*) , ((f , false , false) , cancel p f) , tt* , refl , refl
  stationary .DeltaLens.identity (((tt , tt) , p) , tt*) =
    ΣPathP (refl , Σ≡Prop (λ _ → isSetBool _ _) refl)
  stationary .DeltaLens.composition (((tt , tt) , p) , tt*) {tt} {tt} false g =
    ΣPathP (refl , Σ≡Prop (λ _ → isSetBool _ _) refl)
  stationary .DeltaLens.composition (((tt , tt) , p) , tt*) {tt} {tt} true false =
    ΣPathP (refl , Σ≡Prop (λ _ → isSetBool _ _) refl)
  stationary .DeltaLens.composition (((tt , tt) , false) , tt*) {tt} {tt} true true =
    ΣPathP (refl , Σ≡Prop (λ _ → isSetBool _ _) refl)
  stationary .DeltaLens.composition (((tt , tt) , true) , tt*) {tt} {tt} true true =
    ΣPathP (refl , Σ≡Prop (λ _ → isSetBool _ _) refl)

  -- Merely storing an identity advance cannot supply that bit.
  open import Towers.Appendix.NoSlackLens using (removeNoSlack)
  open import Towers.Test using (noSlack)

  noIdleLens : DeltaLens (withSlack dial (noSlack Two)) → ⊥
  noIdleLens lens = noDeltaLens (removeNoSlack dial isSetUnit lens)

-- A bound on the slack stored after each request says nothing about
-- how many successive requests it can absorb. Ordinary Liveness starts
-- with concrete progress, so a stationary dial never triggers it.
--
-- Instead let the caller keep toggling. Use the chosen bridge runs
-- as steps and ask to see a turn at some finite prefix. We need no
-- clock. We do need the boundaries between requests, since a pair
-- of toggles cancels. Neither toggle can count as Progress.
module TurnEventually where
  open import Towers.Appendix.LensLaws using (module Laws)
  open import Towers.Liveness.Base using (StrongStepLivenessAt)
  open import Towers.Test using (Test)

  module _ (I : Bridge Two Four) (lens : DeltaLens I) where
    open Bridge I
    private module D = Laws.Selected I lens

    -- Keep the choice of strategy when testing liveness. Another
    -- bridge run implementing the same toggle would prove too little.
    toggle : Test B
    toggle {x} {y} h = (abstractTransition h ≡ true) × D.Picks {x} (y , h)

    -- Applying liveness to the identity on B tests the actual run.
    -- An odd number of quarter turns leaves a visible change.
    turnsEventually : B.ob → Type₁
    turnsEventually = StrongStepLivenessAt (idImpl B)
      (λ h → fst (concreteTransition h) ≡ true) toggle

  -- Alternating makes a quarter turn on the very first request.
  immediate : ∀ x → turnsEventually remember alternate x
  immediate x T root more with more _ root
  ... | y , h , (odd , _) , t = y , h , t , odd

  -- All prefixes can keep the concrete effect zero. The stored
  -- advance still fits its budget after every toggle.
  never : ∀ x → turnsEventually Absorb.delayed Absorb.stationary x → ⊥
  never x live =
    let _ , _ , still , odd = live stopped refl more
    in true≢false (sym odd ∙ cong fst still)
    where
    open Absorb
    open Bridge delayed
    module D = Laws.Selected delayed stationary

    stopped : ∀ {y} → B [ x , y ] → Type₀
    stopped {y} h = concreteTransition {x} {y} h ≡ (false , false)

    more : ∀ {y} (h : B [ x , y ]) → stopped {y} h →
      Σ[ z ∈ B.ob ] Σ[ k ∈ B [ y , z ] ]
        toggle delayed stationary {y} {z} k × stopped {z} (B._⋆_ {x} {y} {z} h k)
    more {y} h e =
      let z , k = D.answer y (tt , true)
      in z , k , (refl , D.picks y (tt , true)) , cong (_+₄ (false , false)) e

-- In Two, two toggles cancel. No additive natural number measure
-- can assign a positive size to a toggle there. Now let each toggle
-- also increment an instruction counter. The flag returns to its
-- original value but the counter records both instructions, even
-- if a compiler eliminates both writes to the flag.
module CountedToggles where
  open import Cubical.Data.Nat using (ℕ; zero; suc)
  open import Cubical.Data.Nat.Order using (≤-refl; isProp≤; <-irrefl; ≤-trans; ≤SumLeft)
  open import Towers.Examples.Fixtures.Chain using (ticks)
  open import Towers.Test using (anyTransition)
  open import Towers.Appendix.SlackSpan using (withSlack)
  open import Towers.Appendix.SpendingSlack using (module SpendingSlack)
  open import Towers.Liveness.Measure using (module Count)

  -- Starting clear, the flag is determined by the instruction counter.
  flag : ℕ → Bool
  flag zero = false
  flag (suc n) = flipBit (flag n)

  -- A run from m to n records how many instructions took us there.
  A : Computation {ℓ-zero}
  A = ticks

  instructions : ∀ {m n} → A [ m , n ] → ℕ
  instructions f = fst f

  -- The chain composes runs by adding their lengths.
  module Budget = SpendingSlack (idImpl A) (anyTransition A) instructions (λ _ _ → refl)
  private
    module W = Bridge (withSlack (idImpl A) (anyTransition A))

    -- The caller is at 0, then 1, then 2. We are already at 2.
    start one done : W.B.ob
    start = (((0 , 2) , 2 , refl) , tt*)
    one   = (((1 , 2) , 1 , refl) , tt*)
    done  = (((2 , 2) , 0 , refl) , tt*)

    module Steps = Count W.B (λ {x} {y} → Budget.spends {x} {y}) start

    first : W.B [ start , one ]
    first = (((1 , refl) , ≤-refl) , isProp≤ _ _)

    second : W.B [ one , done ]
    second = (((1 , refl) , ≤-refl) , isProp≤ _ _)

  -- The two actual requests restore the flag but advance the counter.
  twice : (flag 2 ≡ flag 0) ×
    (instructions {0} {2} (W.abstractTransition {start} {done}
      (W.B._⋆_ {start} {one} {done} first second)) ≡ 2)
  twice = refl , refl

  -- Both requests can be answered from the original advance alone.
  spendBoth : Σ[ t ∈ W.B [ start , done ] ] Steps.Segment 2 {done} t
  spendBoth = _ , Steps.next {y = one} {z = done}
    (Steps.next {y = start} {z = one} {f = W.B.id {start}} Steps.start first
      (lift (≤-refl , refl))) second (lift (≤-refl , refl))

  -- Appendix.SpendingSlack rules out answering a third the same way.
  noThird : ∀ {y} {t : W.B [ start , y ]} → Steps.Segment 3 {y} t → ⊥
  noThird {y} {t} s = <-irrefl
    (≤-trans (≤SumLeft {n = 3} {k = Budget.remaining y}) (Budget.bound start {3} {y} {t} s))

-- A caller may issue ticks one at a time or batch them. The lower
-- layer sees only even ticks. Remembering at most one tick of advance
-- makes the two ways of issuing requests agree on the whole run.
module Batching where
  open import Cubical.Data.Sum using (inl; inr)
  open import Towers.Examples.Fixtures.Parity using (Even; M; lower; evenAtLeast; disjoint)
  open import Towers.Test using (Test)
  open import Cubical.Data.Nat using (ℕ; zero; suc)
  open import Cubical.Data.Nat.Order
  open import Cubical.Foundations.HLevels using (isProp×; isPropΣ)
  open import Towers.Appendix.SlackSpan using (withSlack)
  open import Towers.Appendix.LensLaws using (module Laws)

  -- Without slack the very first request would need an odd endpoint.
  noLens : DeltaLens lower → ⊥
  noLens lens with DeltaLens.realize lens (0 , tt) {1} zero-≤ tt*
  ... | (n , en) , _ , _ , p , _ = subst Even p en

  oneTick : Test M
  oneTick {n} {k} _ = k ≤ suc n

  private
    W = withSlack lower oneTick
    module W = Bridge W

    -- The next even tick is never more than one tick away.
    near : (n : ℕ) → evenAtLeast n .fst ≤ suc n
    near zero = ≤-sucℕ
    near (suc zero) = ≤-refl
    near (suc (suc n)) = suc-≤-suc (suc-≤-suc (near n))

    -- Any admissible endpoint is the least even tick at or beyond n.
    least : ∀ {n k m} → Even k → n ≤ k → k ≤ suc n → Even m → n ≤ m → k ≤ m
    least {n} {k} {m} ek nk bound em nm with ≤-split nm
    ... | inl strictly = ≤-trans bound strictly
    ... | inr sameTick with ≤-split nk
    ... | inr e = subst (λ j → j ≤ m) e nm
    ... | inl strictly = rec (disjoint n (subst Even (sym sameTick) em)
      (subst Even (≤-antisym bound strictly) ek))

    -- Advance from the stored even tick, not from the caller's tick.
    round : StrongRealizabilityForAllTransitions W
    round (((n , (k , ek)) , nk) , bound) {m} f _ =
      let l , el , ml = evenAtLeast m
          kl = least ek nk bound el (≤-trans f ml)
      in (((m , (l , el)) , ml) , near m) , ((f , kl) , isProp≤ _ _) , tt* , refl , refl

    evenProp : ∀ n → isProp (Even n)
    evenProp zero = isPropUnit
    evenProp (suc zero) ()
    evenProp (suc (suc n)) = evenProp n

    -- The requested endpoint fixes the stored tick. All remaining
    -- evidence consists of inequalities and parity checks.
    endpoint : (x y : W.B.ob) → W.abstractState x ≡ W.abstractState y → x ≡ y
    endpoint (((n , (k , ek)) , nk) , b) (((m , (l , el)) , ml) , c) p =
      Σ≡Prop (λ _ → isProp≤) (Σ≡Prop (λ _ → isProp≤)
        (λ i → p i , Σ≡Prop evenProp {u = k , ek} {v = l , el} sameTick i))
      where
      sameTick : k ≡ l
      sameTick = ≤-antisym (least ek nk b el (subst (_≤ l) (sym p) ml))
                     (least el ml c ek (subst (_≤ k) p nk))

    thin : (x y : W.B.ob) → isProp (W.B [ x , y ])
    thin x y = isPropΣ (isProp× isProp≤ isProp≤) (λ _ → M .Category.isSetHom _ _)

  -- Every way to split the request reaches the same even tick.
  oneTickLens : DeltaLens W
  oneTickLens = Laws.fromRuns W round (λ _ _ → Unit)
    (λ _ _ → tt) (λ _ → tt) (λ _ _ _ _ → tt)
    (λ x u v _ _ e → Σ≡Prop (thin x) (endpoint _ _ (cong fst e)))
