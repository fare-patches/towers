{-
  When requests are paths in a graph, choosing how to realize each
  edge suffices. Execute the chosen lifts in order, keeping the bridge
  state after each one. Splitting a path anywhere gives the same run.

  The crucial hypothesis is that a request remembers its sequence of
  edges. A test picking out atomic steps alone gives no such guarantee.
  In Examples.DeltaLens two toggles and the empty request are equal.
  Here they would be different paths even if their endpoints agreed.
-}
module Towers.Appendix.FreeEdits where

open import Cubical.Foundations.Prelude hiding (Path)
open import Cubical.Data.Graph.Base using (Graph; Node; Edge)
open import Cubical.Data.Graph.Path using (Path; pnil; pcons; _++_)
open import Cubical.Data.Sigma hiding (Path)
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base using (Functor)
open import Cubical.Categories.Instances.Free using (FreeCategory)
open import Towers.Straight.Base
open import Towers.Straight.Realizability using (StrongStepRealizability; liftAlong)
open import Towers.Test using (Test; anyTransition)
open import Towers.Appendix.DeltaLens using (DeltaLens)

module _ {ℓ} (G : Graph ℓ ℓ) (nodes : isSet (Node G))
         (edges : ∀ x y → isSet (Edge G x y)) where
  private A = FreeCategory G nodes edges

  -- An atomic request is precisely a path of length one.
  SingleEdge : Test A
  SingleEdge {x} {y} f = Σ[ e ∈ Edge G x y ] pcons e pnil ≡ f

  module _ {C : Computation {ℓ}} (I : StraightImplementation A C)
           (step : StrongStepRealizability I SingleEdge) where
    open StraightImplementation I
    private
      -- Carry the endpoint equality to the next edge. That way the
      -- recursion always consumes the original tail of the path.
      follow : (x : B.ob) {a b : Node G} (p : abstractState x ≡ a)
        (f : Path G a b) → Σ[ y ∈ B.ob ] Σ[ h ∈ B [ x , y ] ]
          Σ[ q ∈ abstractState y ≡ b ]
            PathP (λ i → Path G (p i) (q i)) (abstractTransition h) f
      follow x p pnil = x , B.id , p ,
        (abstractLeg .Functor.F-id ◁ (λ i → pnil {v = p i}))
      follow x p (pcons e f) =
        let y , h , _ , q , eh = liftAlong I {SingleEdge} {anyTransition C}
              step x p (pcons e pnil) (e , refl)
            z , k , r , ek = follow y q f
        in z , h B.⋆ k , r , (abstractLeg .Functor.F-seq h k) ◁ (λ i → eh i ++ ek i)

      run : (x : B.ob) {a b : Node G} → abstractState x ≡ a →
        Path G a b → Σ[ y ∈ B.ob ] B [ x , y ]
      run x p f = let y , h , _ = follow x p f in y , h

      -- Appending a path continues from the very same bridge state.
      split : (x : B.ob) {a b c : Node G} (p : abstractState x ≡ a)
        (f : Path G a b) (g : Path G b c) →
        run x p (f ++ g) ≡
          (let y , h , q , _ = follow x p f
               z , k = run y q g
           in z , h B.⋆ k)
      split x p pnil g = ΣPathP (refl , sym (B.⋆IdL (run x p g .snd)))
      split x p (pcons e f) g =
        let y , h , _ , q , _ = liftAlong I {SingleEdge} {anyTransition C}
              step x p (pcons e pnil) (e , refl)
            z , k , r , _ = follow y q f
            w , l = run z r g
        in cong (λ (t : Σ[ v ∈ B.ob ] B [ y , v ]) → t .fst , h B.⋆ t .snd)
             (split y q f g) ∙ ΣPathP (refl , sym (B.⋆Assoc h k l))

    -- Every chosen realization of the generators extends to a delta lens.
    freeEdits : DeltaLens I
    freeEdits .DeltaLens.realize x f _ =
      let y , h , q , e = follow x refl f in y , h , tt* , q , e
    freeEdits .DeltaLens.identity x = refl
    freeEdits .DeltaLens.composition x {b = b} f g =
      split x refl f g ∙
      (λ i → let y , h , q , _ = follow x refl f
                 z , k = run y (λ j → q ((~ i) ∧ j))
                   (subst-filler (λ v → Path G v b) (sym q) g i)
             in z , h B.⋆ k)

    -- On a single edge we recover exactly the run supplied by step.
    onEdge : (x : B.ob) {b : Node G} (e : Edge G (abstractState x) b) →
      DeltaLens.chosen freeEdits x (pcons e pnil) ≡
        (let y , h , _ = step x (pcons e pnil) (e , refl) in y , h)
    onEdge x {b} e =
      let y , h , _ = liftAlong I {SingleEdge} {anyTransition C}
            step x refl (pcons e pnil) (e , refl)
      in ΣPathP (refl , B.⋆IdR h) ∙
         (λ i → let z , k , _ = transportRefl (step x {b}) i (pcons e pnil) (e , refl)
                in z , k)
