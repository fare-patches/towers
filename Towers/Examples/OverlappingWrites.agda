{-
  Two overlapping writes of 1 and 2 have both returned. A read
  starts afterwards, with no intervening write. Can we already say
  which write came last? If either read result remains possible
  from this very same execution prefix, no choice can stand.

  We restrict to three completed histories. This suffices to refute
  a strong linearization on any larger domain containing the fork.
  The pointwise positive result concerns just these three histories.
  We must not obtain the fork by hiding two different internal
  execution prefixes from a linearizer entitled to distinguish them.
-}
module Towers.Examples.OverlappingWrites where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; false; true; isSetBool; false≢true)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Categories.Category
open import Cubical.Categories.Instances.BinProduct using (_×C_)
open import Cubical.Categories.Instances.Discrete using (DiscreteCategory)
open import Towers.Bridge using (Computation)
open import Towers.Appendix.Linearizability using (module Linearization)

-- false denotes 1, true denotes 2. The common prefix is nothing.
Reports : Maybe Bool → Bool → Type₀
Reports nothing v = ⊥
Reports (just r) v = r ≡ v

-- Extension preserves any read result already reported.
Before : Maybe Bool → Maybe Bool → Type₀
Before h k = ∀ v → Reports h v → Reports k v

thin : ∀ h k → isProp (Before h k)
thin h nothing = isPropΠ λ _ → isPropΠ λ _ → isProp⊥
thin h (just _) = isPropΠ λ _ → isPropΠ λ _ → isSetBool _ _

concurrent : Computation
concurrent .Category.ob = Maybe Bool
concurrent .Category.Hom[_,_] = Before
concurrent .Category.id _ p = p
concurrent .Category._⋆_ f g v p = g v (f v p)
concurrent .Category.⋆IdL _ = refl
concurrent .Category.⋆IdR _ = refl
concurrent .Category.⋆Assoc _ _ _ = refl
concurrent .Category.isSetHom = isProp→isSet (thin _ _)

-- The last value determines the whole order of these two writes.
-- Extending a sequential history cannot change that order.
sequential : Computation
sequential = DiscreteCategory (Bool , isSet→isGroupoid isSetBool) ×C concurrent

Legal : Maybe Bool → Bool × Maybe Bool → Type₀
Legal h (last , r) = (h ≡ r) × (∀ v → Reports h v → last ≡ v)

module L = Linearization sequential concurrent
  (λ _ _ → isProp× (isSetBool _ _) (thin _ _)) Legal

-- After seeing the read, put the write of the returned value last.
pointwise : L.Pointwise
pointwise nothing = (false , nothing) , refl , λ _ ()
pointwise (just v) = (v , just v) , refl , λ _ p → p

noStrong : L.Strong → ⊥
noStrong (choose , mono) = false≢true (sym (forced false) ∙ forced true)
  where
  forced : (v : Bool) → choose nothing .fst .fst ≡ v
  forced v = mono {nothing} {just v} (λ _ ()) .fst ∙ choose (just v) .snd .snd v refl

noSection : L.Section → ⊥
noSection s = noStrong (L.strong s)
