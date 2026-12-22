{-
  What can switching computations cost even when we ask to switch
  straight back? A spot trip requests no work while away. We may
  still have to advance to a safe point. The transition we bring
  home must account for that advance.

  Load a source state and immediately observe it. Must the machine
  execute any instructions first? In the other direction, observe
  the machine and immediately resume. Reloading registers may take
  machine instructions even when the source takes no steps.

  StrongSpotTrip requires the identity transition away and bounds
  the corresponding work at home. Returning from the same state
  alone would miss a notification that leaves the state unchanged.
  See Examples.Resumption.

  Every Returnability guarantee covers the identity request. The
  converse need not hold. A spot trip only tests the switch itself.
-}
module Towers.Skew.SpotTrip where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Journey
open import Towers.Test
open import Towers.Realizability using (WeakRealizability)
open import Towers.Skew.Pair
open import Towers.Skew.Slack using (identitySlack)
open import Towers.Skew.Trips
open import Towers.Skew.Excursion using (Excursion)
open import Cubical.Categories.Functor.Modal using (SplitSurjectiveOb)

open CrossingPair

private
  module _ {ℓ} (Away : Computation {ℓ}) where
    -- Transport the identity along the state equality p. The result
    -- together with the evidence of transport is unique.
    identityAlong : ∀ {x y} (p : y ≡ x) →
      isContr (singlP (λ i → Away [ x , p (~ i) ]) (Category.id Away))
    identityAlong {x} p =
      isContrSinglP (λ i → Away [ x , p (~ i) ]) (Category.id Away)

module _ {ℓ} {Home Away : Computation {ℓ}} (I : CrossingPair Home Away) where
  open SkewView I

  -- The caller supplies x. Choose y, recovery d in Away passing S,
  -- and a transition h in Home accounting for d according to rel.
  SpotTripAt : TransitionCorrespondence I → Test Away → Going.ob → Type ℓ
  SpotTripAt rel S x =
    Σ[ y ∈ Coming.ob ] Σ[ d ∈ Away [ Going.awayState x , Coming.awayState y ] ] S d ×
    Answer I rel x y d

  SpotTrip : TransitionCorrespondence I → Test Away → Type ℓ
  SpotTrip rel S = ∀ x → SpotTripAt rel S x

  -- A trip with no intervening work explains id ⋆ d. Remove the
  -- identity once, whether or not the report carries a budget.
  spotTripFromTrip : {rel : TransitionCorrespondence I} {S : Test Away}
    (x : Going.ob) → Trip I rel S x (Category.id Away) → SpotTripAt rel S x
  spotTripFromTrip {rel} x (y , d , sd , h , e) =
    y , d , sd , h , subst (rel x y h) (Category.⋆IdL Away d) e

  spotTripFromReturnability : {rel : TransitionCorrespondence I} {S : Test Away} →
    Returnability I rel S → SpotTrip rel S
  spotTripFromReturnability {rel} {S} travel x =
    spotTripFromTrip {rel} {S} x (travel x (Category.id Away))

  -- Weak checks both budgets but drops the correspondence.
  -- Strong retains the correspondence, requires no work away
  -- and applies Q to the work at home.
  WeakSpotTrip : Test Home → Test Away → Type ℓ
  WeakSpotTrip Q S = SpotTrip (λ _ _ h _ → Q h) S

  StrongSpotTrip : TransitionCorrespondence I → Test Home → Type ℓ
  StrongSpotTrip rel Q = SpotTrip (withShortTranslation I rel Q) (identitySlack Away)

  -- A pending request needs the same starting state in Away. This
  -- alone says nothing about which effects occurred on the way back.
  SameStateSpotTrip : Test Home → Type ℓ
  SameStateSpotTrip Q = (x : Going.ob) →
    Σ[ y ∈ Coming.ob ] (Coming.awayState y ≡ Going.awayState x) ×
      (Σ[ h ∈ Home [ Going.homeState x , Coming.homeState y ] ] Q h)

  sameStateFromStrong : {rel : TransitionCorrespondence I} {Q : Test Home} →
    StrongSpotTrip rel Q → SameStateSpotTrip Q
  sameStateFromStrong back x =
    let y , _ , (p , _) , h , qh , _ = back x
    in y , p , h , qh

  -- If we drop the correspondence, we can always supply the identity
  -- at equal states. This tells us nothing about what h implements.
  sameStateEquiv : (Q : Test Home) →
    SameStateSpotTrip Q ≃ WeakSpotTrip Q (identitySlack Away)
  sameStateEquiv Q = isoToEquiv (iso add forget restore (λ _ → refl))
    where
    add : SameStateSpotTrip Q → WeakSpotTrip Q (identitySlack Away)
    add back x =
      let y , p , h , qh = back x
          d , q = identityAlong Away p .fst
      in y , d , (p , (λ i → q (~ i))) , h , qh

    forget : WeakSpotTrip Q (identitySlack Away) → SameStateSpotTrip Q
    forget back x =
      let y , _ , (p , _) , h , qh = back x
      in y , p , h , qh

    restore : ∀ back → add (forget back) ≡ back
    restore back i x =
      let y , d , (p , q) , h , qh = back x
          d' , q' = identityAlong Away p .snd (d , (λ j → q (~ j))) i
      in y , d' , (p , (λ j → q' (~ j))) , h , qh

  -- The caller already chose f in Away. The path p lets us start it
  -- from the return witness y. Weak realizability lifts f to g but
  -- may overshoot by any k. Only the initial work h in Home pays Q.
  spotTripThenWeakLift : {Q : Test Home} → SameStateSpotTrip Q →
    WeakRealizability (coming I) → (x : Going.ob) {z : Category.ob Away} →
    (f : Away [ Going.awayState x , z ]) →
    Σ[ y ∈ Coming.ob ] Σ[ p ∈ Coming.awayState y ≡ Going.awayState x ]
    Σ[ h ∈ Home [ Going.homeState x , Coming.homeState y ] ] Q h ×
    (Σ[ y′ ∈ Coming.ob ] Σ[ g ∈ Coming [ y , y′ ] ] Σ[ k ∈ Away [ z , Coming.awayState y′ ] ]
      Coming.awayTransition g ≡
        (subst (λ a → Away [ a , z ]) (sym p) f ⋆⟨ Away ⟩ k))
  spotTripThenWeakLift back liftRequest x {z} f with back x
  ... | y , p , h , qh = y , p , h , qh ,
    liftRequest y (subst (λ a → Away [ a , z ]) (sym p) f)

  -- The excursion and the spot trip have the same Home.
  -- total chooses a way back at the current Away state. E translates
  -- the identity between the two witnesses. small bounds that translation
  -- for every matching pair, though we only use it at the chosen one.
  strongSpotTripFromExcursion : (E : Excursion I) (Q : Test Home) →
    SplitSurjectiveOb Coming.awayLeg →
    (∀ x y (p : Coming.awayState y ≡ Going.awayState x) →
      Q (Excursion.takeHome E x y
        (subst (λ a → Away [ Going.awayState x , a ]) (sym p) (Category.id Away)))) →
    StrongSpotTrip (excursionCorrespondence I E) Q
  strongSpotTripFromExcursion E Q total small x with total (Going.awayState x)
  ... | y , p =
    let d , q = identityAlong Away p .fst
    in y , d , (p , (λ i → q (~ i))) , _ , small x y p , refl
