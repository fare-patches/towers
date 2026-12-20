{-
  We have just switched computations and immediately ask to go
  back. What can change in the meantime? We choose a safe point
  for the return. Getting there may take work even though the
  caller requested no intervening transition.

  Observe a source state and immediately resume. Reloading registers
  can take machine instructions while the source computation does
  nothing. Conversely, load a source state and immediately observe.
  Can the debugger report it without executing a machine instruction?

  Call the computation we return to Home and the one we visit Away.
  In Roundtrip I we leave by realization r and return by observation o.
  In Roundtrip (reverseSkew I) we leave by observation and return by
  realization. In both cases StrongRoundtrip requires the identity
  in Away and accounts for the work in Home.

  Returning from the same state in Away is weaker. An event can
  leave the state unchanged. See Examples.Resumption for a notification
  and Skew.BoundedRoundtrips for independent budgets in both directions.
-}
module Towers.Skew.Roundtrip where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test
open import Towers.Realizability using (WeakRealizability)
open import Towers.Skew.Base
open import Towers.Skew.Lag using (identityLag)
open import Towers.Skew.Trip
open import Towers.Skew.Excursion using (Excursion)
open import Towers.Structural using (SplitTotal)

open SkewImplementation

private
  module _ {ℓ} (Away : Computation {ℓ}) where
    -- Transport the identity along the state equality p. The result
    -- together with the evidence of transport is unique.
    identityAlong : ∀ {x y} (p : y ≡ x) →
      isContr (singlP (λ i → Away [ x , p (~ i) ]) (Category.id Away))
    identityAlong {x} p =
      isContrSinglP (λ i → Away [ x , p (~ i) ]) (Category.id Away)

module _ {ℓ} {Home Away : Computation {ℓ}} (I : SkewImplementation Home Away) where
  open SkewView I

  -- The caller supplies r. Choose o, recovery d in Away passing S,
  -- and a transition h in Home accounting for d according to rel.
  RoundtripAt : TransitionCorrespondence I → Test Away → R.ob → Type ℓ
  RoundtripAt rel S r =
    Σ[ o ∈ O.ob ] Σ[ d ∈ Away [ R.concreteState r , O.concreteState o ] ] S d ×
    (Σ[ h ∈ Home [ R.abstractState r , O.abstractState o ] ] rel r o h d)

  Roundtrip : TransitionCorrespondence I → Test Away → Type ℓ
  Roundtrip rel S = ∀ r → RoundtripAt rel S r

  -- A trip with no intervening work explains id ⋆ d. Remove the
  -- identity once, whether or not the report carries a budget.
  returnFromIdleTrip : {rel : TransitionCorrespondence I} {S : Test Away}
    (r : R.ob) → TripAnswer I rel S r (Category.id Away) → RoundtripAt rel S r
  returnFromIdleTrip {rel} r (o , d , sd , h , e) =
    o , d , sd , h , subst (rel r o h) (Category.⋆IdL Away d) e

  roundtripFromTrip : {rel : TransitionCorrespondence I} {S : Test Away} →
    Trip I rel S → Roundtrip rel S
  roundtripFromTrip {rel} {S} travel r =
    returnFromIdleTrip {rel} {S} r (travel r (Category.id Away))

  -- Weak checks the two budgets independently. Strong requires
  -- the work in Home to correspond to doing nothing in Away.
  WeakRoundtrip : Test Home → Test Away → Type ℓ
  WeakRoundtrip Q S = Roundtrip (λ _ _ h _ → Q h) S

  StrongRoundtrip : TransitionCorrespondence I → Test Home → Type ℓ
  StrongRoundtrip rel Q = Roundtrip (withReportTest I rel Q) (identityLag Away)

  -- A pending request needs the same starting state in Away. This
  -- alone says nothing about which effects occurred on the way back.
  SameStateRoundtrip : Test Home → Type ℓ
  SameStateRoundtrip Q = (r : R.ob) →
    Σ[ o ∈ O.ob ] (O.concreteState o ≡ R.concreteState r) ×
      (Σ[ h ∈ Home [ R.abstractState r , O.abstractState o ] ] Q h)

  sameStateFromStrong : {rel : TransitionCorrespondence I} {Q : Test Home} →
    StrongRoundtrip rel Q → SameStateRoundtrip Q
  sameStateFromStrong back r =
    let o , _ , (p , _) , h , qh , _ = back r
    in o , p , h , qh

  -- If we drop the correspondence, we can always supply the identity
  -- at equal states. This tells us nothing about what h implements.
  sameStateEquiv : (Q : Test Home) →
    SameStateRoundtrip Q ≃ WeakRoundtrip Q (identityLag Away)
  sameStateEquiv Q = isoToEquiv (iso add forget restore (λ _ → refl))
    where
    add : SameStateRoundtrip Q → WeakRoundtrip Q (identityLag Away)
    add back r =
      let o , p , h , qh = back r
          d , q = identityAlong Away p .fst
      in o , d , (p , (λ i → q (~ i))) , h , qh

    forget : WeakRoundtrip Q (identityLag Away) → SameStateRoundtrip Q
    forget back r =
      let o , _ , (p , _) , h , qh = back r
      in o , p , h , qh

    restore : ∀ back → add (forget back) ≡ back
    restore back i r =
      let o , d , (p , q) , h , qh = back r
          d' , q' = identityAlong Away p .snd (d , (λ j → q (~ j))) i
      in o , d' , (p , (λ j → q' (~ j))) , h , qh

  -- The caller already chose f in Away. The path p lets us start it
  -- from the return witness o. Weak realizability lifts f to g but
  -- may overshoot by any k. Only the initial work h in Home pays Q.
  roundtripThenWeakLift : {Q : Test Home} → SameStateRoundtrip Q →
    WeakRealizability (observe I) → (r : R.ob) {z : Category.ob Away} →
    (f : Away [ R.concreteState r , z ]) →
    Σ[ o ∈ O.ob ] Σ[ p ∈ O.concreteState o ≡ R.concreteState r ]
    Σ[ h ∈ Home [ R.abstractState r , O.abstractState o ] ] Q h ×
    (Σ[ y ∈ O.ob ] Σ[ g ∈ O [ o , y ] ] Σ[ k ∈ Away [ z , O.concreteState y ] ]
      O.concreteTransition g ≡
        (subst (λ a → Away [ a , z ]) (sym p) f ⋆⟨ Away ⟩ k))
  roundtripThenWeakLift back liftRequest r {z} f with back r
  ... | o , p , h , qh = o , p , h , qh ,
    liftRequest o (subst (λ a → Away [ a , z ]) (sym p) f)

-- An excursion is indexed by the computation visited first (Away),
-- while a trip is indexed by the computation we return to (Home).
-- The same proof covers resumption with E through the abstract
-- computation and observation with E through the concrete one.
module _ {ℓ} {Away Home : Computation {ℓ}} (I : SkewImplementation Away Home) where
  open SkewView I

  -- total chooses a way back at the current Away state. E translates
  -- the identity between the two witnesses. small bounds that translation
  -- for every matching pair, though we only use it at the chosen one.
  strongRoundtripFromExcursion : (E : Excursion I) (Q : Test Home) →
    SplitTotal (realize I) →
    (∀ o r (p : R.abstractState r ≡ O.abstractState o) →
      Q (Excursion.takeHome E o r
        (subst (λ a → Away [ O.abstractState o , a ]) (sym p) (Category.id Away)))) →
    StrongRoundtrip (reverseSkew I) (realizedEffects I E) Q
  strongRoundtripFromExcursion E Q total small o with total (O.abstractState o)
  ... | r , p =
    let d , q = identityAlong Away p .fst
    in r , d , (p , (λ i → q (~ i))) , _ , small o r p , refl
