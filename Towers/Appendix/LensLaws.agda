{-
  A strategy can be described by the runs it selects. If it selects
  identities and composites, and selects just one run for each request,
  the two delta lens laws follow. This lets us build a lens by checking
  the choices in each layer separately.

  Conversely, over a set of abstract states the runs chosen by a delta
  lens are closed under composition. We use sethood to identify two
  proofs that we reached the state from which the next request starts.
-}
module Towers.Appendix.LensLaws where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base using (Functor)
open import Towers.Straight.Base
open import Towers.Straight.Realizability using (StrongRealizabilityForAllTransitions)
open import Towers.Appendix.DeltaLens

-- A run records both where we ended and how we got there.
Run : ∀ {ℓ} (X : Computation {ℓ}) → Category.ob X → Type ℓ
Run X x = Σ[ y ∈ Category.ob X ] X [ x , y ]

module Laws {ℓ} {A C : Computation {ℓ}} (I : Bridge A C) where
  open Bridge I
  open Functor

  -- The entire abstract request implemented by a bridge run.
  request : ∀ {x} → Run B x → Run A (abstractState x)
  request (y , h) = abstractState y , abstractTransition h

  module Choice (pick : StrongRealizabilityForAllTransitions I) where
    open Strategy I pick public

    -- Include the requested endpoint so we can compare different
    -- representations of the same request.
    answer : (x : B.ob) → Run A (abstractState x) → Run B x
    answer x (_ , f) = chosen x f

    correct : (x : B.ob) (f : Run A (abstractState x)) → request (answer x f) ≡ f
    correct x (_ , f) i = let _ , _ , _ , p , e = pick x f tt* in p i , e i

    -- A second choice is made from the endpoint of the first.
    -- Together they implement the composite request even if the
    -- strategy itself fails to respect batching.
    successiveCorrect : (x : B.ob) {a b : Category.ob A}
      (f : A [ abstractState x , a ]) (g : A [ a , b ]) →
      request (successive x f g) ≡ (b , f ⋆⟨ A ⟩ g)
    successiveCorrect x {b = b} f g =
      let y , h , _ , p , e = pick x f tt*
          g′ = subst (λ a → A [ a , b ]) (sym p) g
          z , k , _ , q , d = pick y g′ tt*
      in ΣPathP (refl , abstractLeg .F-seq h k) ∙
         (λ i → q i , abstractTransition h ⋆⟨ A ⟩ d i) ∙
         (λ i → b , e i ⋆⟨ A ⟩ subst-filler (λ a → A [ a , b ]) (sym p) g (~ i))

    -- It suffices to recognize identity and every pair of successive
    -- answers as the chosen answers to their own requests.
    build : ((x : B.ob) → answer x (request (x , B.id)) ≡ (x , B.id)) →
      ((x : B.ob) {a b : Category.ob A}
       (f : A [ abstractState x , a ]) (g : A [ a , b ]) →
       answer x (request (successive x f g)) ≡ successive x f g) → DeltaLens I
    build picksId pair .DeltaLens.realize = pick
    build picksId pair .DeltaLens.identity x =
      cong (chosen x) (sym (abstractLeg .F-id)) ∙ picksId x
    build picksId pair .DeltaLens.composition x f g =
      cong (answer x) (sym (successiveCorrect x f g)) ∙ pair x f g

  module Selected (lens : DeltaLens I) where
    open DeltaLens lens using (realize; identity; composition)
    open Choice realize public

    -- Replaying the abstract effect selects the given run.
    Picks : ∀ {x} → Run B x → Type ℓ
    Picks {x} h = answer x (request h) ≡ h

    picks : (x : B.ob) (f : Run A (abstractState x)) → Picks (answer x f)
    picks x f = cong (answer x) (correct x f)

    picksId : (x : B.ob) → Picks {x} (x , B.id)
    picksId x = cong (chosen x) (abstractLeg .F-id) ∙ identity x

    -- Splitting the request selects the two supplied runs in order.
    closed : isSet (Category.ob A) → ∀ {x y z} (h : B [ x , y ]) (k : B [ y , z ]) →
      Picks {x} (y , h) → Picks {y} (z , k) → Picks {x} (z , h B.⋆ k)
    closed setA {x} {y} {z} h k ph pk =
      cong (chosen x) (abstractLeg .F-seq h k) ∙
      composition x (abstractTransition h) (abstractTransition k) ∙
      (λ i → let y′ , h′ = ph i
                 z′ , k′ = chosen y′ (subst (λ a → A [ a , abstractState z ])
                          (sym (paths i)) (abstractTransition k))
             in z′ , h′ B.⋆ k′) ∙
      (λ i → let z′ , k′ = chosen y {abstractState z} (transportRefl (abstractTransition {y} {z} k) i) in z′ , h B.⋆ k′)
        ∙
      (λ i → pk i .fst , h B.⋆ pk i .snd)
      where
      paths : PathP (λ i → abstractState (ph i .fst) ≡ abstractState y)
        (λ j → correct x (request (y , h)) j .fst) refl
      paths = isProp→PathP (λ i → setA _ _) _ _

  -- A description of the allowed runs suffices when their abstract
  -- effects determine them, and the strategy always chooses one.
  fromRuns : (pick : StrongRealizabilityForAllTransitions I)
    (allowed : (x : B.ob) → Run B x → Type ℓ) →
    ((x : B.ob) (f : Run A (abstractState x)) → allowed x (Choice.answer pick x f)) →
    ((x : B.ob) → allowed x (x , B.id)) →
    (∀ {x y z} (h : B [ x , y ]) (k : B [ y , z ]) →
      allowed x (y , h) → allowed y (z , k) → allowed x (z , h B.⋆ k)) →
    ((x : B.ob) (u v : Run B x) → allowed x u → allowed x v → request u ≡ request v → u ≡ v) →
    DeltaLens I
  fromRuns pick allowed ok ids seq unique = D.build
    (λ x → replay x _ (ids x))
    (λ x f g → let y , h , _ , p , _ = pick x f tt*
                   t = subst (λ a → A [ a , _ ]) (sym p) g
                   z , k = D.chosen y t
               in replay x _ (seq h k (ok x (_ , f)) (ok y (_ , t))))
    where
    module D = Choice pick
    replay : (x : B.ob) (u : Run B x) → allowed x u → D.answer x (request u) ≡ u
    replay x u a = unique x _ u (ok x (request u)) a (D.correct x (request u))
