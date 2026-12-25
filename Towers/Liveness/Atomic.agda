{-
  StrongLiveness implies Liveness when every progressing concrete
  transition starts with a designated step.

  Grouping several instructions into one transition can hide the
  point at which the abstract computation made progress. To find
  such a point, it suffices to expose one step at a time. We need
  no bound on how many steps remain, or even a guarantee that
  they form a finite sequence.

  Atomicity is relative to a chosen test. An instruction at one
  level may take several steps at the next level.
-}
module Towers.Liveness.Atomic where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Bridge
open import Towers.Test using (Test)
open import Towers.Liveness.Progress using (Progress)
open import Towers.Liveness.Base

open Progress using (isProgress; transˡ)

-- Exhibit a first step and keep the rest of the transition intact.
-- The remainder need neither make progress nor start with a step.
StartsWithStep : ∀ {ℓ} (C : Computation {ℓ}) → Test C → Progress C ℓ → Type ℓ
StartsWithStep C step Q = ∀ {x z} (f : C [ x , z ]) → isProgress Q f →
  Σ[ y ∈ Category.ob C ] Σ[ g ∈ C [ x , y ] ] Σ[ e ∈ C [ y , z ] ]
    step g × (f ≡ g ⋆⟨ C ⟩ e)

module AtomicFrom {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
         {D : Type ℓ} (depart : D → Bridge.B.ob I) where
  open Bridge I
  open From I depart

  -- Liveness at step boundaries suffices for ordinary liveness when
  -- every progressing run exposes a first step.
  strongLiveness→liveness : (P : Progress A ℓ) (Q : Progress C ℓ) (step : Test C) →
    StartsWithStep C step Q → StrongLiveness P step → Liveness P Q
  -- To expose the next atomic boundary, append fresh progress to
  -- the outstanding work. Split off one step and retain the suffix.
  -- An abstract accomplishment at that boundary is also an answer
  -- for the original run, with the suffix as concrete slack.
  strongLiveness→liveness P Q step split strong r T root more =
    strong r (PrefixOf C x T) initial next
    where
    x = concreteState (depart r)

    -- The empty prefix leaves no outstanding work.
    initial : PrefixOf C x T (Category.id C)
    -- Use the empty run at x for both the prefix and its suffix.
    initial = x , Category.id C , Category.id C , root , sym (Category.⋆IdL C _)

    -- The prefixes, including those inside a supplied transition,
    -- can always be extended by a step.
    next : Productive C x step (PrefixOf C x T)
    -- We may be unable to split e alone. Productivity supplies fresh
    -- progress h, and prefixing h with e preserves progress. So we
    -- can always split off a step k from their composite.
    next g (z , f , e , tf , p) with more f tf
    ... | w , h , q , th
      with split (e ⋆⟨ C ⟩ h) (transˡ Q e h q)
    ... | v , k , s , pk , eq =
      v , k , pk , w , (f ⋆⟨ C ⟩ h) , s , th ,
      (cong (λ u → u ⋆⟨ C ⟩ h) p ∙ Category.⋆Assoc C g e h ∙
       cong (λ u → g ⋆⟨ C ⟩ u) eq ∙ sym (Category.⋆Assoc C g k s))
