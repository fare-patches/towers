{-
  How much work can we hand off to another computation? A ShortTrip
  brings home a short translation of everything we did while away.
  The work needed to reach a safe point has its own recovery budget.
  BoundedReturnability guarantees a ShortTrip for every request
  within the input budget.

  Suppose a debugger reports at most ten bytecode steps. Resuming
  on the machine may previously have required two bytecode steps
  after the last source safe point. The source debugger must be
  prepared to explain twelve steps. Any further work it needs to
  reach a source safe point comes out of its own recovery budget.

  boundedReturnabilityCompose proves this for one direction. For the other,
  exchange the computations and reverse the order of the layers.
  boundedTripsCompose uses both directions. returnabilityCompose drops the
  input and output restrictions while keeping the recovery budget.
-}
module Towers.Skew.BoundedTrips where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Budget using (module Budgeted)
open import Towers.Skew.Trips

open SkewImplementation

module _ {ℓ} {Home Away : Computation {ℓ}} (I : SkewImplementation Home Away) where
  open SkewView I

  -- For a request f, recovery bounds the extra work k while away.
  -- The output test bounds the transition h we bring home for f ⋆ k.
  ShortTrip : TransitionCorrespondence I → Test Home → Test Away →
    (r : Going.ob) {z : Category.ob Away} → Away [ Going.awayState r , z ] → Type ℓ
  ShortTrip rel output recovery =
    Trip I (withShortTranslation I rel output) recovery

  -- The input test applies to f alone. Every admitted f needs an answer.
  BoundedReturnability : TransitionCorrespondence I → Test Away → Test Home → Test Away → Type ℓ
  BoundedReturnability rel input output recovery =
    (r : Going.ob) {z : Category.ob Away} (f : Away [ Going.awayState r , z ]) →
    input f → ShortTrip rel output recovery r f

  -- A bound on the recovery alone says nothing about its meaning.
  BoundsTranslations : TransitionCorrespondence I → Test Away → Test Home → Type ℓ
  BoundsTranslations rel S Q = ∀ r o h d → rel r o h d → S d → Q h

  -- One sufficient condition bounds every explanation. Combine the
  -- input and recovery tests before applying that stronger hypothesis.
  boundedReturnabilityFromTranslationBound :
    {rel : TransitionCorrespondence I} {P S T : Test Away} {Q : Test Home} →
    ComposableTests {C = Away} P S T → Returnability I rel S →
    BoundsTranslations rel T Q → BoundedReturnability rel P Q S
  boundedReturnabilityFromTranslationBound add report bound r f sf with report r f
  ... | o , k , sk , h , e =
    o , k , sk , h , bound r o h _ e (add f k sf sk) , e

-- The input and recovery are in the computation we are leaving.
-- The output describes the whole trip in the one we return to.
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  BoundedObservability : TransitionCorrespondence I → Test C → Test A → Test C → Type ℓ
  BoundedObservability = BoundedReturnability I

  BoundedRealizability : TransitionCorrespondence (reverseSkew I) →
    Test A → Test C → Test A → Type ℓ
  BoundedRealizability = BoundedReturnability (reverseSkew I)

module _ {ℓ} (C : Computation {ℓ}) where
  boundedReturnabilityId : (P S : Test C) → (∀ {x} → S (Category.id C {x})) →
    BoundedReturnability (aligned (idImpl C)) (alignedCorrespondence (idImpl C)) P P S
  boundedReturnabilityId P S ids x {y} f sf =
    y , Category.id C , ids , f , sf , f , sym (Category.⋆IdR C f) , refl

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M)
         (hi : TransitionCorrespondence U)
         (lo : TransitionCorrespondence L)
         where
  private module B = Budgeted U L up down

  -- below explains f followed by k as m. Prepend the stored lag d
  -- before asking upper. It appends u and reports h. The answer keeps
  -- k as concrete recovery and stores u in the composite observation.
  boundedReturnabilityCompose : {input recovery : Test C} {work middle : Test M}
    {output : Test A} →
    ComposableTests {C = M} down work middle →
    BoundedReturnability U hi middle output up →
    BoundedReturnability L lo input work recovery →
    BoundedReturnability B.composite (compositeCorrespondence U L up down hi lo)
      input output recovery
  boundedReturnabilityCompose add upper below (((r , s) , d) , sd) f sf =
    let v , k , sk , m , sm , q = below s f sf
        o , u , su , h , sh , p = upper r (d ⋆⟨ M ⟩ m) (add d m sd sm)
    in (((v , o) , u) , su) , k , sk , h , sh , m , q , p

-- A plain trip accepts every input and allows every output. Insert
-- and discard the trivial evidence for those two tests at the boundary.
private
  unrestricted : ∀ {ℓ} (X : Computation {ℓ}) → Test X
  unrestricted X _ = Unit*

  module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C)
           (rel : TransitionCorrespondence I) (S : Test C) where
    allowAll : Returnability I rel S → BoundedReturnability I rel (unrestricted C) (unrestricted A) S
    allowAll travel r f _ =
      let o , k , sk , h , e = travel r f
      in o , k , sk , h , tt* , e

    forgetTrivialTests :
      BoundedReturnability I rel (unrestricted C) (unrestricted A) S → Returnability I rel S
    forgetTrivialTests travel r f =
      let o , k , sk , h , _ , e = travel r f tt*
      in o , k , sk , h , e

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M)
         (hi : TransitionCorrespondence U)
         (lo : TransitionCorrespondence L) where
  private module B = Budgeted U L up down

  returnabilityCompose : {S : Test C} →
    Returnability U hi up → Returnability L lo S →
    Returnability B.composite (compositeCorrespondence U L up down hi lo) S
  returnabilityCompose {S} upper below =
    forgetTrivialTests B.composite (compositeCorrespondence U L up down hi lo) S
      (boundedReturnabilityCompose U L up down hi lo
        {unrestricted C} {S} {unrestricted M} {unrestricted M} {unrestricted A}
        (λ _ _ _ _ → tt*) (allowAll U hi up upper) (allowAll L lo S below))

-- At each end a trip may take an input and append a recovery.
-- In the other direction this end receives the reported transition.
record TripBudget {ℓ} (X : Computation {ℓ}) : Type (ℓ-suc ℓ) where
  no-eta-equality
  constructor budget
  field
    input output recovery : Test X

open TripBudget

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C)
         (up : TransitionCorrespondence I)
         (down : TransitionCorrespondence (reverseSkew I))
         (a : TripBudget A) (c : TripBudget C) where
  -- The two trips may use different correspondences. Neither is
  -- required to undo the other.
  BoundedTrips : Type ℓ
  BoundedTrips = BoundedObservability I up (c .input) (a .output) (c .recovery) ×
    BoundedRealizability I down (a .input) (c .output) (a .recovery)

-- At the previous switch, the sender had to recover before it could
-- continue. At this switch it reports what happened since. The receiver
-- must accept the two transitions together, in that order.
AcceptsReportAfterRecovery : ∀ {ℓ} {M : Computation {ℓ}} →
  TripBudget M → TripBudget M → Type ℓ
AcceptsReportAfterRecovery {M = M} receiver sender =
  ComposableTests {C = M} (sender .recovery) (sender .output) (receiver .input)

-- Each layer sets its own middle budget. Neither test has to be
-- closed under composition. The two directions spend different lags.
module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (u : TransitionCorrespondence U)
         (uʳ : TransitionCorrespondence (reverseSkew U))
         (l : TransitionCorrespondence L)
         (lʳ : TransitionCorrespondence (reverseSkew L))
         (a : TripBudget A) (m n : TripBudget M) (c : TripBudget C)
         where
  private
    up = m .recovery
    down = n .recovery
    module B = Budgeted U L up down

  -- u and l explain concrete work going up. uʳ and lʳ explain
  -- abstract work going down. m and n are the upper and lower
  -- layers' respective budgets for the same middle computation M.
  -- Going up, m receives from n. Going down, n receives from m.
  boundedTripsCompose :
    AcceptsReportAfterRecovery m n → AcceptsReportAfterRecovery n m →
    BoundedTrips U u uʳ a m → BoundedTrips L l lʳ n c →
    BoundedTrips B.composite (compositeCorrespondence U L up down u l)
      (compositeCorrespondence (reverseSkew L) (reverseSkew U) down up lʳ uʳ) a c
  boundedTripsCompose addUp addDown
      (upperUp , upperDown) (lowerUp , lowerDown) =
    boundedReturnabilityCompose U L up down u l
      {c .input} {c .recovery} {n .output} {m .input} {a .output}
      addUp upperUp lowerUp ,
    boundedReturnabilityCompose (reverseSkew L) (reverseSkew U) down up lʳ uʳ
      {a .input} {a .recovery} {m .output} {n .input} {c .output}
      addDown lowerDown upperDown

-- The middle transition includes both interface lags, even at zero work.
module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M)
         (hi : TransitionCorrespondence U)
         (lo : TransitionCorrespondence L)
         where
  private module B = Budgeted U L up down

  -- below turns the bound on f into one on m. addWork prepends the
  -- realization lag d. addLag appends the observation lag u. Only now
  -- can upper bound the abstract change h.
  boundsTranslationsCompose :
    {S : Test C} {work subtotal overall : Test M} {Q : Test A} →
    ComposableTests {C = M} down work subtotal →
    ComposableTests {C = M} subtotal up overall →
    BoundsTranslations U hi overall Q → BoundsTranslations L lo S work →
    BoundsTranslations B.composite (compositeCorrespondence U L up down hi lo) S Q
  boundsTranslationsCompose addWork addLag upper below
    (((r , s) , d) , sd) (((v , o) , u) , su) h f (m , q , p) sf =
    upper r o h _ p (addLag (d ⋆⟨ M ⟩ m) u
      (addWork d m sd (below s v m f q sf)) su)
