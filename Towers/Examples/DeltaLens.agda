{-
  The caller asks for a toggle. We implement it by turning a dial
  a quarter turn in either direction. Only the parity of the number
  of quarter turns matters to the caller.

  Two toggles cancel. A single batched request therefore asks us to
  do nothing. But if we use the same answer for each toggle, the
  dial makes a half turn. Neither choice of direction works.

  Here turns are effects of transitions. The bridge has just one
  state, so it cannot remember to reverse direction next time.
  Even with StrongInterpretability and exact realization of every
  request, the abstract leg admits no delta lens.
-}
module Towers.Examples.DeltaLens where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Bool using (Bool; false; true; isSetBool; true≢false)
open import Cubical.Data.Empty using (⊥; rec)
open import Cubical.Data.Unit using (Unit; tt; tt*; isPropUnit)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base using (Functor; 𝟙⟨_⟩)
open import Cubical.Categories.Span.Base using (span)
open import Towers.Straight.Base
open import Towers.Straight.Realizability using (StrongRealizabilityForAllTransitions)
open import Towers.Straight.Interpretability using (StrongInterpretability; strongInterpretabilityId)
open import Towers.Appendix.DeltaLens using (DeltaLens)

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

-- No strategy for this bridge can preserve both identities and composition.
noDeltaLens : DeltaLens dial → ⊥
noDeltaLens lens = true≢false (sym (twiceOdd turn odd) ∙ cong (λ (t : Turn) → snd t) doubles)
  where
  module D = DeltaLens lens

  -- Read the turn returned for a request, forgetting the sole endpoint.
  answer : Unit → Bool → Turn
  answer x f = snd (D.chosen x {tt} f)

  turn : Turn
  turn = answer tt true

  -- Exactness forces an odd turn for a toggle.
  odd : fst turn ≡ true
  odd = D.realize tt {tt} true tt* .snd .snd .snd .snd

  -- Transporting the second request along the endpoint equality
  -- changes neither its starting state nor the requested toggle.
  same : snd (D.successive tt {tt} {tt} true true) ≡ (turn +₄ turn)
  same = cong (turn +₄_) (cong₂ answer
    (isPropUnit (fst (D.chosen tt {tt} true)) tt) (transportRefl true))

  -- Composition identifies the two turns with the batch. Identity
  -- then forces the batch to be zero, contradicting the high bit.
  doubles : (turn +₄ turn) ≡ (false , false)
  doubles = sym same ∙
    cong (λ (p : Unit × Turn) → snd p) (sym (D.composition tt {tt} {tt} true true) ∙ D.identity tt)
