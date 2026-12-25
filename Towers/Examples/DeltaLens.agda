{-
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

open import Cubical.Foundations.Prelude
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

open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Nat.Order using
  (_≤_; ≤-trans; ≤-refl; ≤-reflexive; ≤-+ʳ; ≤-+ˡ)
open import Towers.Liveness.Measure using (module Count)
open import Towers.Test using (Test)

private
  -- Each step consumes at least one unit. Count from the last
  -- boundary backwards, keeping the unspent balance.
  countdown : ∀ {ℓ} (X : Computation {ℓ}) (step : Test X)
    (balance : Category.ob X → ℕ)
    (decrease : ∀ {x y} (g : X [ x , y ]) → step g → suc (balance y) ≤ balance x)
    (x : Category.ob X) {n : ℕ} {y : Category.ob X} {t : X [ x , y ]} →
    Count.Segment X step x n t → n + balance y ≤ balance x
  countdown X step balance decrease x Count.start = ≤-refl
  countdown X step balance decrease x (Count.next {n} {y} {z} s g pg) =
    ≤-trans (≤-reflexive (sym (+-suc n (balance z))))
      (≤-trans (≤-+ˡ (decrease g pg)) (countdown X step balance decrease x s))

-- Suppose we can count the work requested, and counts add when
-- requests are batched. Each positive request answered without doing
-- any of that work consumes at least one unit of stored slack.
-- This applies to any sequence of replies, however we choose them.
-- It cannot apply to the dial. Two toggles cancel, so no additive
-- natural number measure can assign a positive size to a toggle.
module SpendingSlack {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
  (S : Test A) (size : ∀ {a b} → A [ a , b ] → ℕ)
  (add : ∀ {a b c} (f : A [ a , b ]) (g : A [ b , c ]) →
    size (f ⋆⟨ A ⟩ g) ≡ size f + size g) where
  open import Towers.Appendix.SlackSpan using (withSlack)
  private
    module W = Bridge (withSlack I S)
    module I = Bridge I

  -- Measure the advance already stored at this crossing.
  remaining : W.B.ob → ℕ
  remaining (((_ , _) , p) , _) = size p

  -- Measure the original bridge run by its abstract effect. A
  -- concrete transition of zero cost need not have zero effect.
  spends : Test W.B
  spends ((f , h) , _) = Lift ℓ ((1 ≤ size f) × (size (I.abstractTransition h) ≡ 0))

  -- The residual square gives size p + 0 = size f + size q.
  decreases : ∀ {x y} (t : W.B [ x , y ]) → spends {x} {y} t →
    suc (remaining y) ≤ remaining x
  decreases {((_ , p) , _)} {((_ , q) , _)} ((f , h) , square) (lift (pos , empty)) =
    ≤-trans (≤-+ʳ pos) (≤-reflexive
      (sym (add f q) ∙ cong size (sym square) ∙ add p (I.abstractTransition h)
       ∙ cong (size p +_) empty ∙ +-zero (size p)))

  -- Suppose each toggle also increments an abstract instruction
  -- counter. Two toggles restore the flag but advance the counter
  -- twice. Count instructions and the bound applies.
  --
  -- If we are k instructions ahead, at most k successive toggles
  -- can spend that advance alone. To answer k + 1, some bridge run
  -- must account for at least one further abstract instruction.
  -- ProgressPreservation on I would then give concrete progress
  -- for the chosen tests. A compiler may still eliminate both
  -- writes to the flag.
  bound : (x : W.B.ob) {n : ℕ} {y : W.B.ob} {t : W.B [ x , y ]} →
    Count.Segment W.B (λ {a} {b} → spends {a} {b}) x n {y} t → n + remaining y ≤ remaining x
  bound = countdown W.B (λ {a} {b} → spends {a} {b})
    remaining (λ {a} {b} → decreases {a} {b})
