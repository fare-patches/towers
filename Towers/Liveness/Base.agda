{-
  Liveness means that "good things happen eventually".
  If the concrete computation keeps making progress,
  the abstract computation must eventually make progress too.

  We let the concrete computation run from a realization
  point. No one has to stop it or ask for an observation.
  By the time we check, the concrete computation may have advanced
  beyond the point of abstract progress.

  StrongLiveness requires a bridge run ending at one of the
  boundaries of the supplied execution. Liveness allows the
  remaining concrete work up to that boundary to count as slack.
  Neither guarantee singles out the first event of interest or
  gives us a way to stop the concrete computation there.

  Towers.Liveness.Trace proves that productive families and
  infinite traces give equivalent formulations of both guarantees.
-}
module Towers.Liveness.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (idSpan)
open import Towers.Bridge
open import Towers.Liveness.Progress using (Progress)
open import Cubical.Categories.Span.Comma

open Progress using (isProgress; transˡ)

module _ {ℓ} where
  module _ (C : Computation {ℓ}) (x : Category.ob C) where
    -- Membership may record which occurrence of a transition was reached.
    AcceptableFuture : Type (ℓ-suc ℓ)
    AcceptableFuture = ∀ {y} → C [ x , y ] → Type ℓ

    -- Every acceptable transition has a progressing extension that remains
    -- acceptable. A rooted family also accepts the identity.
    Productive : Progress C ℓ → AcceptableFuture → Type ℓ
    Productive progress acceptableFuture =
      ∀ {y} (f : C [ x , y ]) → acceptableFuture f →
      Σ[ z ∈ Category.ob C ] Σ[ g ∈ C [ y , z ] ]
        isProgress progress g × acceptableFuture (f ⋆⟨ C ⟩ g)

  module _ {A C : Computation {ℓ}} (I : Bridge A C) where
    open Bridge I
    Hit : Progress A ℓ → (x : B.ob) → AcceptableFuture C (concreteState x) → Type ℓ
    Hit progress x acceptableFuture =
      Σ[ y ∈ B.ob ] Σ[ f ∈ B.Hom[ x , y ] ]
        acceptableFuture (concreteTransition f) ×
        isProgress progress (abstractTransition {x} {y} f)

    StrongLivenessAt : Progress A ℓ → Progress C ℓ → B.ob → Type (ℓ-suc ℓ)
    StrongLivenessAt P Q x = (T : AcceptableFuture C (concreteState x)) →
      T (Category.id C) → Productive C _ Q T → Hit P x T

-- Every bridge state can serve as a starting point in a straight
-- implementation. In a skew one, depart selects the realization points.
-- The end of the bridge run need serve neither crossing role.
module From {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
         {D : Type ℓ} (depart : D → Bridge.B.ob I) where
  open Bridge I

  StrongLiveness : Progress A ℓ → Progress C ℓ → Type (ℓ-suc ℓ)
  StrongLiveness P Q = (r : D) → StrongLivenessAt I P Q (depart r)

  -- Remember how far the concrete computation has run from r. A transition
  -- of the comma span accounts for the old slack followed by fresh
  -- work as a bridge run followed by new slack.
  withSlack = commaCompose I (idSpan C)
  Start = Σ[ rc ∈ D × Category.ob C ] C [ concreteState (depart (fst rc)) , snd rc ]

  start : Start → Bridge.B.ob withSlack
  start ((r , c) , d) = ((depart r , c) , d)

  Liveness : Progress A ℓ → Progress C ℓ → Type (ℓ-suc ℓ)
  Liveness P Q = (s : Start) → StrongLivenessAt withSlack P Q (start s)

  -- Completing the residual preserves progress of the fresh step.
  strong→live : (P : Progress A ℓ) (Q : Progress C ℓ) →
    StrongLiveness P Q → Liveness P Q
  strong→live P Q strong ((r , c) , d) T root more =
    finish (strong r Prefix initial next)
    where
    x = depart r
    Prefix : AcceptableFuture C (concreteState x)
    Prefix {y} g =
      Σ[ z ∈ Category.ob C ] Σ[ f ∈ C [ c , z ] ] Σ[ e ∈ C [ y , z ] ]
        T f × ((d ⋆⟨ C ⟩ f) ≡ (g ⋆⟨ C ⟩ e))

    initial : Prefix (Category.id C)
    initial = c , Category.id C , d , root ,
      Category.⋆IdR C d ∙ sym (Category.⋆IdL C d)

    next : Productive C (concreteState x) Q Prefix
    next g (z , f , e , tf , p) with more f tf
    ... | w , h , q , th =
      w , (e ⋆⟨ C ⟩ h) , transˡ Q e h q ,
      w , (f ⋆⟨ C ⟩ h) , Category.id C , th ,
      (sym (Category.⋆Assoc C d f h) ∙ cong (λ u → u ⋆⟨ C ⟩ h) p ∙
       Category.⋆Assoc C g e h ∙ sym (Category.⋆IdR C _))

    finish : Hit I P x Prefix →
      Hit withSlack P ((x , c) , d) T
    finish (y , g , (z , f , e , tf , p) , pg) =
      ((y , z) , e) , ((g , f) , p) , tf , pg
