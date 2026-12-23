{-
  Asking to switch straight back can have a visible effect.
  A single concrete step to reach an observation point could
  commit a whole abstract transaction. Limit the work we ask
  for, the continuation needed to return, and the effect we
  bring home separately.

  In particular, returning to the same state need not mean
  doing nothing. See the notification in Examples.Resumption.
-}
module Towers.Appendix.ReturnCosts where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Bridge
open import Towers.Test
import Towers.Return as Return
open import Towers.Skew.Base
open import Towers.Skew.Composition using (module Stack)

module Costs {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away)
  {D R : Type ℓ} (depart : D → Journey.B.ob I) (arrive : R → Journey.B.ob I) where
  open Journey I
  private module T = Return.Between I depart arrive

  -- One affordable explanation suffices for each admitted request.
  -- The output covers the request and its continuation together.
  BoundedTrips : Test Away → Test Home → Test Away → Type ℓ
  BoundedTrips input output recovery = (x : D) {z : Category.ob Away}
    (f : Away [ awayState (depart x) , z ]) → input f →
    Σ[ trip ∈ T.Trip recovery (depart x) f ] output (homeTransition (trip .snd .fst))

  -- Bound every explanation between these crossings. This alone
  -- cannot supply a return if the bridge has no run between them.
  BoundsTranslations : Test Away → Test Home → Type ℓ
  BoundsTranslations P Q = ∀ x y (g : B [ depart x , arrive y ]) →
    P (awayTransition g) → Q (homeTransition g)

  -- A bound on all translations suffices if we can afford the continuation.
  boundTrips : {P S T' : Test Away} {Q : Test Home} →
    ComposableTests {C = Away} P S T' → T.Returnability S →
    BoundsTranslations T' Q → BoundedTrips P Q S
  -- Charge the continuation before translating the entire run.
  boundTrips {T' = W} combine travel bound x f pf with travel x f
  ... | trip@(y , g , k , sk , eq) =
    trip , bound x y g (subst W (sym eq) (combine f k pf sk))

  -- On an immediate return all work away counts against S.
  SpotTripAt : Test Home → Test Away → D → Type ℓ
  SpotTripAt Q S x = Σ[ y ∈ R ] Σ[ g ∈ B [ depart x , arrive y ] ]
    Q (homeTransition g) × S (awayTransition g)

  -- The caller chooses where to leave. The implementation chooses the return.
  SpotTrip : Test Home → Test Away → Type ℓ
  SpotTrip Q S = ∀ x → SpotTripAt Q S x

  -- With no slack the bridge must account for an empty run away.
  StrongSpotTrip : Test Home → Type ℓ
  StrongSpotTrip Q = SpotTrip Q (noSlack Away)

  -- For a pending request it may suffice to recover the starting state.
  -- This forgets both the run away and the evidence connecting the two runs.
  SameStateSpotTrip : Test Home → Type ℓ
  SameStateSpotTrip Q = (x : D) → Σ[ y ∈ R ]
    (awayState (arrive y) ≡ awayState (depart x)) ×
    (Σ[ h ∈ Home [ homeState (depart x) , homeState (arrive y) ] ] Q h)

  -- A silent return leaves the pending request well typed.
  sameState : {Q : Test Home} → StrongSpotTrip Q → SameStateSpotTrip Q
  -- Keep the endpoint identification from noSlack.
  sameState back x with back x
  ... | y , g , q , p , _ = y , p , homeTransition g , q

  -- A guarantee covering empty requests also pays for an immediate return.
  immediate : {P S : Test Away} {Q : Test Home} →
    (∀ {x} → P (Category.id Away {x})) → BoundedTrips P Q S → SpotTrip Q S
  -- Remove the leading identity from the trip equation.
  immediate {S = S} ids travel x with travel x (Category.id Away) ids
  ... | (y , g , k , sk , eq) , q =
    y , g , q , subst S (sym (eq ∙ Category.⋆IdL Away k)) sk

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I
  module Report = Costs bridgeSpan realizeAt observeAt
  module Resume = Costs (converseSpan bridgeSpan) observeAt realizeAt

module _ {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M)
  (L : SkewImplementation M C) (up down : Test M) where
  open Stack U L up down
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    open Category M using (_⋆_)

  -- The upper observer must accept the initial advance as well as
  -- the lower report. Its own recovery stays at the observation point.
  reportCompose : {P S : Test C} {Q T : Test M} {H : Test A} →
    ComposableTests {C = M} down Q T →
    Report.BoundedTrips U T H up → Report.BoundedTrips L P Q S →
    Report.BoundedTrips stack P H S
  -- Pass the lower report upstairs with the initial advance prepended.
  reportCompose add hi lo (l , u , d , sd) f pf with lo l f pf
  ... | (l′ , g , k , sk , eq) , q with hi u (d ⋆ L.abstractTransition g) (add d (L.abstractTransition g) sd q)
  ... | (u′ , h , e , se , p) , a =
    ((l′ , u′ , e , se) , buildAbstractRoundtripViaConcrete d e h g p , k , sk , eq) , a

  -- On resumption the lower layer must accept the observation
  -- advance followed by the intermediate work requested above.
  resumeCompose : {P S : Test A} {Q T : Test M} {H : Test C} →
    ComposableTests {C = M} up Q T →
    Resume.BoundedTrips U P Q S → Resume.BoundedTrips L T H down →
    Resume.BoundedTrips stack P H S
  -- Store the lower overshoot at the next realization point.
  resumeCompose add hi lo (l , u , d , sd) f pf with hi u f pf
  ... | (u′ , h , k , sk , eq) , q with lo l (d ⋆ U.concreteTransition h) (add d (U.concreteTransition h) sd q)
  ... | (l′ , g , e , se , p) , a =
    ((l′ , u′ , e , se) , buildConcreteRoundtripViaAbstract d e h g p , k , sk , eq) , a

  -- To bound every abstract report we must account for both advances,
  -- even when the concrete run is empty. See Examples.DisjointCrossingPoints.
  translationsCompose : {P : Test C} {Q T W : Test M} {H : Test A} →
    ComposableTests {C = M} down Q T → ComposableTests {C = M} T up W →
    Report.BoundsTranslations U W H → Report.BoundsTranslations L P Q →
    Report.BoundsTranslations stack P H
  -- The roundtrip equation identifies the upper input with the lower
  -- report between the two advances. Transport the combined bound along it.
  translationsCompose {W = W} before after hi lo (l , u , d , sd) (l′ , u′ , e , se)
    (((h , g) , k) , sq) p =
    hi u u′ h (subst W (Iso.fun (abstractRoundtripViaConcrete d e h g) (k , sq))
      (after (d ⋆ L.abstractTransition g) e
        (before d (L.abstractTransition g) sd (lo l l′ g p)) se))

  -- Conversely, bound every concrete realization, including both
  -- advances in the intermediate computation.
  realizationBoundsCompose : {P : Test A} {Q T W : Test M} {H : Test C} →
    ComposableTests {C = M} up Q T → ComposableTests {C = M} T down W →
    Resume.BoundsTranslations U P Q → Resume.BoundsTranslations L W H →
    Resume.BoundsTranslations stack P H
  -- The lower layer implements the upper answer between the two advances.
  realizationBoundsCompose {W = W} before after hi lo (l , u , d , sd) (l′ , u′ , e , se)
    (((h , g) , k) , sq) p =
    lo l l′ g (subst W (Iso.fun (concreteRoundtripViaAbstract d e h g) (k , sq))
      (after (d ⋆ U.concreteTransition h) e
        (before d (U.concreteTransition h) sd (hi u u′ h p)) se))
