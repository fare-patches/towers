{-
  We can measure progress by how much work a computation
  has accomplished. Each positive threshold gives us a
  corresponding notion of Progress.

  Sometimes we can compute a number, such as a byte count.
  Sometimes we can exhibit a decomposition of the transition
  containing at least n occurrences of some chosen event.

  In either case, extending the computation at either end
  must preserve whatever progress we have already established.

  To use event counts as progress, we must also rule out
  counted events in any decomposition of an identity transition.
  Otherwise doing nothing could count as progress.

  A single transition may admit decompositions containing
  arbitrarily many counted events. For instance, sending the
  same notification twice may have the same effect as sending
  it once. See Examples.Halting.noFiniteCount.
-}
module Towers.Liveness.Measure where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Towers.Test using (Test)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ¬-<-zero)
open import Cubical.Categories.Category
open import Towers.Bridge
open import Towers.Liveness.Progress using (Progress)

-- A transition may tell us how many bytes we sent, or the size
-- of the largest packet we sent (zero if none). Extending the run
-- cannot decrease either measure. Only the first is additive.
record ProgressMeasure {ℓ} (C : Computation {ℓ}) : Type ℓ where
  no-eta-equality
  field
    -- How much did this transition accomplish?
    measure : ∀ {x y} → C [ x , y ] → ℕ

    -- Doing nothing accomplishes zero units.
    measureId : ∀ {x} → measure (Category.id C {x}) ≡ 0

    -- Earlier work cannot diminish what f accomplished.
    prepend : ∀ {a b c} (d : C [ a , b ]) (f : C [ b , c ]) →
      measure f ≤ measure (d ⋆⟨ C ⟩ f)

    -- Later work cannot undo what d accomplished.
    append : ∀ {a b c} (d : C [ a , b ]) (f : C [ b , c ]) →
      measure d ≤ measure (d ⋆⟨ C ⟩ f)

  -- moreThan n requires at least n + 1 units. We start with one
  -- because a threshold of zero would count doing nothing as progress.
  moreThan : ℕ → Progress C ℓ
  moreThan n .Progress.isProgress f = Lift ℓ (suc n ≤ measure f)
  moreThan n .Progress.idIsNotProgress {x} p =
    ¬-<-zero (subst (suc n ≤_) (measureId {x}) (lower p))
  moreThan n .Progress.transˡ d f p =
    lift (≤-trans (lower p) (prepend d f))
  moreThan n .Progress.transʳ d f p =
    lift (≤-trans (lower p) (append d f))

-- Suppose we count packets. The test event recognizes the act
-- of sending one packet. Other work may occur before, between
-- and after the sends we count. Sending a packet may itself take
-- several atomic steps.
module _ {ℓ} (C : Computation {ℓ}) (event : Test C) where
  private module C = Category C

  -- ContainsAtLeast n f exhibits n occurrences in a decomposition of f.
  -- At zero any transition qualifies. To count one more, split f into
  -- a prefix p containing n occurrences, a selected event g, and an
  -- arbitrary suffix q. Even q may contain further occurrences.
  ContainsAtLeast : ℕ → Test C
  ContainsAtLeast zero _ = Unit* {ℓ}
  ContainsAtLeast (suc n) {x} {y} f =
    Σ[ a ∈ C.ob ] Σ[ b ∈ C.ob ]
    Σ[ p ∈ C [ x , a ] ] Σ[ g ∈ C [ a , b ] ] Σ[ q ∈ C [ b , y ] ]
      ContainsAtLeast n p × event g × (((p C.⋆ g) C.⋆ q) ≡ f)

  -- Appending a selected event raises the guaranteed count from n to n + 1.
  addStep : ∀ {n x y z} {f : C [ x , y ]} (g : C [ y , z ]) →
    ContainsAtLeast n f → event g → ContainsAtLeast (suc n) (f C.⋆ g)
  -- Keep f as the prefix before g and take an empty suffix.
  addStep {f = f} g prev step =
    _ , _ , f , g , C.id , prev , step , C.⋆IdR _

  -- An event counts as one occurrence even with no surrounding work.
  containsStep : ∀ {x y} (g : C [ x , y ]) → event g → ContainsAtLeast 1 g
  -- Take both surrounding runs to be identities.
  containsStep g step = _ , _ , C.id , g , C.id , tt* , step ,
    (C.⋆IdR _ ∙ C.⋆IdL g)

  -- Keep all n occurrences in g by extending the prefix before the first.
  prepend : ∀ n {x y z} (f : C [ x , y ]) (g : C [ y , z ]) →
    ContainsAtLeast n g → ContainsAtLeast n (f C.⋆ g)
  -- Recurse into the prefix p before the last selected event h.
  prepend zero f g _ = tt*
  prepend (suc n) f g (a , b , p , h , q , prev , step , eq) =
    a , b , (f C.⋆ p) , h , q , prepend n f p prev , step ,
    (cong (C._⋆ q) (C.⋆Assoc f p h) ∙ C.⋆Assoc f (p C.⋆ h) q ∙
     cong (f C.⋆_) eq)

  -- Keep all n occurrences in f by extending the suffix after the last.
  append : ∀ n {x y z} (f : C [ x , y ]) (g : C [ y , z ]) →
    ContainsAtLeast n f → ContainsAtLeast n (f C.⋆ g)
  -- Only the suffix q following the last selected event h changes.
  append zero f g _ = tt*
  append (suc n) f g (a , b , p , h , q , prev , step , eq) =
    a , b , p , h , (q C.⋆ g) , prev , step ,
    (sym (C.⋆Assoc (p C.⋆ h) q g) ∙ cong (C._⋆ g) eq)

  -- eventProgress exclude n requires at least n + 1 occurrences.
  -- The caller must rule out even one occurrence inside an identity.
  -- For example, if incrementing a register and decrementing it again
  -- leaves no trace, counting increments would let us claim arbitrary
  -- progress for the identity by repeating that pair.
  eventProgress : (∀ {x} → ContainsAtLeast 1 (C.id {x}) → ⊥) →
    ℕ → Progress C ℓ
  -- One selected occurrence already contradicts exclude on an identity.
  -- The two extension lemmas preserve the whole count.
  eventProgress exclude n .Progress.isProgress = ContainsAtLeast (suc n)
  eventProgress exclude n .Progress.idIsNotProgress
    (a , b , p , g , q , _ , step , eq) =
    exclude (a , b , p , g , q , tt* , step , eq)
  eventProgress exclude n .Progress.transˡ = prepend (suc n)
  eventProgress exclude n .Progress.transʳ = append (suc n)

-- We may want to inspect an execution after each instruction.
-- A run of ten instructions that sends three packets has ten
-- instruction boundaries after the start. Knowing where it sent
-- the packets alone would leave other boundaries unknown.
module _ {ℓ} where
  module Count (C : Computation {ℓ}) (step : Test C)
               (x : Category.ob C) where
    -- Segment n f gives exactly n consecutive steps starting at x.
    -- Every step passes the test and their composite is f. Another
    -- decomposition of f may have a different length.
    --
    -- When building a finite prefix of an execution, we start empty
    -- and append each new step at the end.
    data Segment : ℕ → {y : Category.ob C} → C [ x , y ] → Type ℓ where
      -- Before the first step the accumulated transition is the identity.
      start : Segment zero (Category.id C)

      -- Extend the execution by one step, retaining its previous boundaries.
      next : ∀ {n y z} {f : C [ x , y ]} (s : Segment n f)
        (g : C [ y , z ]) → step g → Segment (suc n) (f ⋆⟨ C ⟩ g)

    private Arr = Σ[ y ∈ Category.ob C ] C [ x , y ]

    -- At s u identifies a boundary of s where the accumulated transition
    -- equals u. The initial boundary counts too. At each step we can
    -- select the new end or retain an earlier occurrence, even if the
    -- two prefixes have the same composite transition.
    At : ∀ {n y} {f : C [ x , y ]} → Segment n f → ∀ {z} → C [ x , z ] → Type ℓ
    At start {z} u = Path Arr (x , Category.id C) (z , u)
    At (next {f = f} s g _) {z} u = Path Arr (_ , f ⋆⟨ C ⟩ g) (z , u) ⊎ At s u

    -- The end of the whole segment is always a supplied boundary.
    last : ∀ {n y} {f : C [ x , y ]} (s : Segment n f) → At s f
    -- At the start use the empty run. After a step select the new end.
    last start = refl
    last (next _ _ _) = inl refl

  module _ (C : Computation {ℓ}) (event : Test C) where
    -- Counting needs no assumption about identities. We need exclude
    -- only when we turn the count into a notion of progress.
    --
    -- If each of n steps contains at least one counted event, the
    -- whole run contains at least n.
    segment→contains : ∀ {n x y} {f : C [ x , y ]} →
      Count.Segment C (ContainsAtLeast C event 1) x n f →
      ContainsAtLeast C event n f
    -- In the last step p ⋆ h ⋆ q, carry the previous count through p,
    -- count h, then append q.
    segment→contains Count.start = tt*
    segment→contains (Count.next {n} {f = f} s g step) =
      let a , b , p , h , q , _ , t , e = step
          prev = append C event n f p (segment→contains s)
          more = addStep C event {n} {f = f ⋆⟨ C ⟩ p} h prev t
          eq = cong (λ u → u ⋆⟨ C ⟩ q) (Category.⋆Assoc C f p h) ∙
               Category.⋆Assoc C f (p ⋆⟨ C ⟩ h) q ∙ cong (λ u → f ⋆⟨ C ⟩ u) e
      in subst (ContainsAtLeast C event (suc n)) eq
           (append C event (suc n) ((f ⋆⟨ C ⟩ p) ⋆⟨ C ⟩ h) q more)
