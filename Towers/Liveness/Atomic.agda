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

  -- To expose the next atomic boundary, append fresh progress to
  -- the outstanding work. Split off one step and retain the suffix.
  -- An abstract accomplishment at that boundary is also an answer
  -- for the original run, with the suffix as concrete slack.
  strong→live : (P : Progress A ℓ) (Q : Progress C ℓ) (step : Test C) →
    StartsWithStep C step Q → StrongLiveness P step → Liveness P Q
  strong→live P Q step split strong ((r , c) , d) T root more =
    finish (strong r Prefix initial next)
    where
    x = depart r
    -- The run since departure consists of the initial advance d
    -- followed by an acceptable f. The prefix g leaves e outstanding.
    Prefix : AcceptablePrefixes C (concreteState x)
    Prefix {y} g =
      Σ[ z ∈ Category.ob C ] Σ[ f ∈ C [ c , z ] ] Σ[ e ∈ C [ y , z ] ]
        T f × ((d ⋆⟨ C ⟩ f) ≡ (g ⋆⟨ C ⟩ e))

    -- Before we expose any steps, all of d is still outstanding.
    initial : Prefix (Category.id C)
    initial = c , Category.id C , d , root ,
      Category.⋆IdR C d ∙ sym (Category.⋆IdL C d)

    -- We may be unable to split e alone. Productivity supplies fresh
    -- progress h, and prefixing h with e preserves progress. So we
    -- can always split off a step k from their composite.
    next : Productive C (concreteState x) step Prefix
    next g (z , f , e , tf , p) with more f tf
    ... | w , h , q , th
      with split (e ⋆⟨ C ⟩ h) (transˡ Q e h q)
    ... | v , k , s , pk , eq =
      v , k , pk , w , (f ⋆⟨ C ⟩ h) , s , th ,
      (sym (Category.⋆Assoc C d f h) ∙ cong (λ u → u ⋆⟨ C ⟩ h) p ∙
       Category.⋆Assoc C g e h ∙ cong (λ u → g ⋆⟨ C ⟩ u) eq ∙ sym (Category.⋆Assoc C g k s))

    -- Keep the abstract accomplishment at the exposed boundary.
    -- The original execution has already advanced beyond it by e.
    finish : Accomplishment I (isProgress P) x Prefix →
      Accomplishment withSlack (isProgress P) ((x , c) , d) T
    finish (y , g , (z , f , e , tf , p) , pg) =
      ((y , z) , e) , ((g , f) , p) , tf , pg
