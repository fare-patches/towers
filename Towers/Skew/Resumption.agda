{-
  After observing the concrete computation, can we resume it?
  We choose a reachable representation and account for any abstract
  advance on the way. Each computation has its own simplicity budget.

  Reloading spilled registers may take concrete work without any
  abstract advance. Finishing a pending assignment may advance both
  computations. The latter can be fine for “continue”, but can put
  us past the point where the caller wanted to choose a branch.

  This is the return trip of Skew.ReturnBounds with the roles of
  observation and realization exchanged. We still move forward in
  time. The implementation chooses where to resume.

  Returning to the same abstract state need not mean doing nothing.
  A transition can emit an event and leave the state unchanged.
  sameStateEquiv shows that requiring equal states amounts to
  asking for an abstract identity without checking whether the
  concrete work implements it. See Towers.Examples.Resumption.
-}
module Towers.Skew.Resumption where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Realizability
open import Towers.Skew.Base
open import Towers.Skew.Lag using (identityLag)
open import Towers.Skew.ForwardObservation
open import Towers.Skew.ReturnBounds using (BoundedReturn; alignedReturn)
open import Towers.Skew.Excursion using (module Excursion; ExcursionThroughAbstract)
open import Towers.Structural using (SplitTotal)

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewView I

  -- From observation o choose realization r. The reversed return
  -- asks first for an abstract advance h passing P, then concrete
  -- work d passing S. The last field is rel o r d h.
  Resumption : TransitionCorrespondence (reverseSkew I) →
    Test A → Test C → Type ℓ
  Resumption rel P S = ∀ o → BoundedReturn (reverseSkew I) rel S P o

  -- Weak resumption checks both budgets but ignores whether d
  -- implements h. Strong resumption requires d to implement the
  -- abstract identity. The concrete work may still be substantial.
  -- This meets any abstract budget that admits identities.
  WeakResumption : Test A → Test C → Type ℓ
  WeakResumption = Resumption (λ _ _ _ _ → Unit*)

  StrongResumption : TransitionCorrespondence (reverseSkew I) → Test C → Type ℓ
  StrongResumption rel = Resumption rel (identityLag A)

  -- For a request already chosen at o we only need the state
  -- equality p to start that request at r. Keep this smaller
  -- interface for clients such as resumeThenRealizeWeakly.
  SameStateResumption : Test C → Type ℓ
  SameStateResumption S = (o : O.ob) →
    Σ[ r ∈ R.ob ] (R.abstractState r ≡ O.abstractState o) ×
      (Σ[ d ∈ C [ O.concreteState o , R.concreteState r ] ] S d)

  -- Forget the explanation of the concrete work. Keep the path p
  -- identifying the abstract states, even if several such paths exist.
  sameStateFromStrong : {rel : TransitionCorrespondence (reverseSkew I)}
    {S : Test C} → StrongResumption rel S → SameStateResumption S
  sameStateFromStrong resume o =
    let r , _ , (p , _) , d , sd , _ = resume o
    in r , p , d , sd

  private
    -- Start with the identity at x and move its target along the
    -- reverse of p. The dependent singleton lemma gives both this
    -- transition and uniqueness of the transition with its evidence.
    identityAlong : ∀ {x y} (p : y ≡ x) →
      isContr (singlP (λ i → A [ x , p (~ i) ]) (Category.id A))
    identityAlong {x} p =
      isContrSinglP (λ i → A [ x , p (~ i) ]) (Category.id A)

  -- Given p, there is exactly one way (up to equality) to supply
  -- an abstract transition h together with a path from h to the
  -- identity along p. This does not identify d with an identity.
  sameStateEquiv : (S : Test C) →
    SameStateResumption S ≃ WeakResumption (identityLag A) S
  sameStateEquiv S = isoToEquiv (iso add forget restore (λ _ → refl))
    where
    add : SameStateResumption S → WeakResumption (identityLag A) S
    add resume o =
      let r , p , d , sd = resume o
          h , q = identityAlong p .fst
      in r , h , (p , (λ i → q (~ i))) , d , sd , tt*

    forget : WeakResumption (identityLag A) S → SameStateResumption S
    forget = sameStateFromStrong {rel = λ _ _ _ _ → Unit*} {S}

    restore : ∀ resume → add (forget resume) ≡ resume
    restore resume i o =
      let r , h , (p , q) , d , sd , _ = resume o
          h' , q' = identityAlong p .snd (h , (λ j → q (~ j))) i
      in r , h' , (p , (λ j → q' (~ j))) , d , sd , tt*

  -- One sufficient condition. For each abstract state, total picks
  -- a realization r of that very state. Allowing an advance first
  -- could leave us past the state we wanted to resume at.
  --
  -- An excursion E through the abstract computation lets us specify
  -- both endpoints. Use o and the chosen r. The equality p lets us
  -- ask E to realize the identity between their abstract states.
  -- small requires the resulting concrete work to pass S for every
  -- matching pair, although we use it only for the chosen r.
  resumeByRealization : (E : ExcursionThroughAbstract I) (S : Test C) →
    SplitTotal (realize I) →
    (∀ o r (p : R.abstractState r ≡ O.abstractState o) →
      S (Excursion.takeHome E o r
        (subst (λ a → A [ O.abstractState o , a ]) (sym p) (Category.id A)))) →
    StrongResumption (realizedEffects I E) S
  resumeByRealization E S total small o with total (O.abstractState o)
  ... | r , p =
    let h , q = identityAlong p .fst
    in r , h , (p , (λ i → q (~ i))) , _ , small o r p , refl

  -- First take d from observation o to realization r within budget S.
  -- The equality p lets us ask for h starting at the meaning of r.
  -- Weak realizability supplies g ending at realization y. Its
  -- abstract transition is h to z followed by an unrestricted k
  -- from z to the state represented by y. Only d must pass S.
  resumeThenRealizeWeakly : {S : Test C} → SameStateResumption S →
    WeakRealizability (realize I) → (o : O.ob) {z : Category.ob A} →
    (h : A [ O.abstractState o , z ]) →
    Σ[ r ∈ R.ob ] Σ[ p ∈ R.abstractState r ≡ O.abstractState o ]
    Σ[ d ∈ C [ O.concreteState o , R.concreteState r ] ] S d ×
    (Σ[ y ∈ R.ob ] Σ[ g ∈ R [ r , y ] ] Σ[ k ∈ A [ z , R.abstractState y ] ]
      R.abstractTransition g ≡
        (subst (λ a → A [ a , z ]) (sym p) h ⋆⟨ A ⟩ k))
  resumeThenRealizeWeakly resume weaklyRealizable o {z} h with resume o
  ... | r , p , d , sd = r , p , d , sd ,
    weaklyRealizable r (subst (λ a → A [ a , z ]) (sym p) h)

module _ {ℓ} {A C : Computation {ℓ}} where
  -- In an aligned implementation the same witness x serves both
  -- purposes. We can resume in place if S admits doing nothing.
  alignedResumption : (I : Implementation A C) (S : Test C) →
    (∀ {x} → S (Category.id C {x})) →
    StrongResumption (aligned I) (alignedEffects (converseSpan I)) S
  alignedResumption I S ids =
    alignedReturn (converseSpan I) S (identityLag A) ids (refl , refl)
