{-
  A skew roundtrip starting in synchrony can yield a straight run
  if we can bring the two layers back into synchrony at the end.

  Call a bridge state exact when the two layers agree on the
  intermediate state, with the equality supplied as part of the data.
  Between exact endpoints the two bridges have the same runs,
  even if the layers disagree along the way. Cubical proves this
  comparison for spans. Here we show how to reach an exact endpoint.

  After observation, the upper layer may be ahead. Execute the
  outstanding intermediate transition below. Strong realizability lets
  us do so without changing the abstract answer.

  After realization, the lower layer may be ahead. Observe that
  advance above, then use the same finishing step below. This time
  we may have to extend the abstract run. We keep that extension.
-}
module Towers.Appendix.SkewComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Isomorphism using (pathToIso-Comm)
open import Cubical.Categories.Span.Cospan using (module PullbackToCospan)
open import Towers.Straight.Base
open import Towers.Test
open import Towers.Straight.Observability using (Observability)
open import Towers.Straight.Realizability using (StrongRealizability)
open import Towers.Skew.Base using (SkewImplementation)
open import Towers.Straight.AsSkew using (fromStraight)
open import Towers.Skew.Composition using (module Stack)

open Category hiding (_⋆_)
open Functor

module Exact {ℓ} {A M C : Computation {ℓ}}
             (U : StraightImplementation A M) (L : StraightImplementation M C) where
  -- The bridge is independent of the tests on crossing points.
  -- Accept all slack here and test only what we need to execute.
  private
    module U = StraightImplementation U
    module L = StraightImplementation L
    module D = StraightImplementation (U I⋆ L)
    module K = Stack (fromStraight U) (fromStraight L) (anyTransition M) (anyTransition M)
    module S = SkewImplementation K.stack
    open Category M using (_⋆_)
    -- Read an identification of intermediate states as a transition.
    at : ∀ {a b} → a ≡ b → M [ a , b ]
    at = pathToMorphism {C = M}

  -- At an exact state the equality supplies the initial slack.
  start : D.B.ob → S.RealizationPoint
  -- Take the supplied equality in the direction from upper to lower.
  start ((x , y) , p) = y , x , at p , tt*

  -- Cubical identifies runs between exact endpoints with runs
  -- in the pullback. Both outside projections agree by definition.
  open PullbackToCospan U L public
    using (point; inclusion; fullyFaithful; includeSpan; pointEmbedding)
    renaming (restrictHom to restrictRun)

  -- The same equality lets us start a realization from an observation
  -- point. Changing which layer supplies the common future is idle
  -- on both outside computations.
  readPoint : D.B.ob → S.ObservationPoint
  -- Reverse the identification to obtain observation slack.
  readPoint ((x , y) , p) = y , x , isIso.inv (pathToIso {C = M} p .snd) , tt*

  -- At an exact point we can switch roles without advancing either side.
  switch : (x : D.B.ob) → S.B [ point x , S.observeAt (readPoint x) ]
  -- Pair both identity runs. The two intermediate changes of
  -- representation cancel because they are inverse.
  switch ((x , y) , p) = K.buildAbstractRoundtripViaConcrete (at p) u U.B.id L.B.id
    (U.concreteLeg .F-id ∙ sym (cong (_⋆ u) (cong (at p ⋆_) (L.abstractLeg .F-id) ∙
      M .⋆IdR _) ∙ isIso.ret (pathToIso {C = M} p .snd)))
    where u = isIso.inv (pathToIso {C = M} p .snd)

  -- Eliminate observation slack t by running it on the lower layer.
  -- This reaches an exact state with the upper state unchanged. The
  -- concrete work passes Q and the abstract effect is the identity.
  finish : {P : Test M} {Q : Test C} → StrongRealizability L P Q →
    (x : U.B.ob) (y : L.B.ob) (t : M [ L.abstractState y , U.concreteState x ]) → P t →
    Σ[ v ∈ L.B.ob ] Σ[ p ∈ U.concreteState x ≡ L.abstractState v ]
    Σ[ k ∈ S.B [ S.observeAt (y , x , t , tt*) , point ((x , v) , p) ] ]
    Q (S.concreteTransition k) × (S.abstractTransition k ≡ A .id)
  -- Realize t exactly from y while keeping the upper state x fixed.
  finish lifting x y t ok with lifting y t ok
  ... | v , k , sk , q , e =
    v , sym q , K.buildConcreteRoundtripViaAbstract t (at (sym q)) U.B.id k proof , sk , U.abstractLeg .F-id
    where
    -- The lower run accounts for t up to the endpoint equality q.
    proof : L.abstractTransition k ≡ (t ⋆ U.concreteTransition U.B.id) ⋆ at (sym q)
    -- Remove the upper identity and transport t along q.
    proof = sym
      (cong (_⋆ at (sym q)) (cong (t ⋆_) (U.concreteLeg .F-id) ∙ M .⋆IdR t)
       ∙ pathToIso-Comm {C = M} refl (sym q) t (L.abstractTransition k) (λ i → e (~ i))
       ∙ cong (_⋆ L.abstractTransition k) (cong fst (pathToIso-refl {C = M}))
       ∙ M .⋆IdL _)

  -- Given a run from an exact state to an observation point, keep
  -- its abstract effect and append only the concrete work needed
  -- to realize the final slack. The caller supplies the test for it.
  completeObservation : {P : Test M} {Q : Test C} → StrongRealizability L P Q →
    (x : D.B.ob) (o : S.ObservationPoint) → P (o .snd .snd .fst) →
    (g : S.B [ S.realizeAt (start x) , S.observeAt o ]) →
    Σ[ v ∈ L.B.ob ] Σ[ p ∈ U.concreteState (o .snd .fst) ≡ L.abstractState v ]
    Σ[ h ∈ D.B [ x , ((o .snd .fst , v) , p) ] ]
    Σ[ k ∈ C [ S.O.concreteState o , L.concreteState v ] ]
    Q k × (D.abstractTransition h ≡ S.abstractTransition g) ×
      (D.concreteTransition h ≡ S.concreteTransition g ⋆⟨ C ⟩ k)
  -- Append finish to g. Both endpoints now agree exactly, so
  -- restrictRun gives the straight run with the same projections.
  completeObservation {P} {Q} liftSlack x (y , u , t , _) ok g
    with finish {P} {Q} liftSlack u y t ok
  ... | v , p , k , sk , idle =
    v , p , restrictRun {x} {((u , v) , p)} (g S.B.⋆ k) , S.concreteTransition k , sk ,
    (S.abstractLeg .F-seq g k ∙ cong (λ a → S.abstractTransition g ⋆⟨ A ⟩ a) idle ∙
     A .⋆IdR _) , S.concreteLeg .F-seq g k

  -- Observe the overshoot above. The new observation slack must
  -- pass the lower layer's exact realization test. The resulting
  -- straight run extends the given run on both sides of the bridge.
  completeRealization : {P T : Test M} {Q : Test C} →
    MiddleCompatible {M = M} P T → Observability U P → StrongRealizability L T Q →
    (x : D.B.ob) (r : S.RealizationPoint) →
    (g : S.B [ S.observeAt (readPoint x) , S.realizeAt r ]) →
    Σ[ y ∈ D.B.ob ] Σ[ h ∈ D.B [ x , y ] ]
    Σ[ a ∈ A [ S.R.abstractState r , D.abstractState y ] ]
    Σ[ k ∈ C [ S.R.concreteState r , D.concreteState y ] ]
    Q k × (D.abstractTransition h ≡ S.abstractTransition g ⋆⟨ A ⟩ a) ×
      (D.concreteTransition h ≡ S.concreteTransition g ⋆⟨ C ⟩ k)
  -- Switch at x, follow g, then observe the advance ul above.
  -- Compatibility lets completeObservation discharge the new slack below.
  completeRealization {P} {T} {Q} compat observe liftSlack x (l , u , ul , _) g
    with observe u ul
  ... | u′ , uu′ , lu′ , ok , e =
    let -- Catch up above while the lower layer stays put.
        j = K.buildAbstractRoundtripViaConcrete ul lu′ uu′ L.B.id
          (e ∙ cong (_⋆ lu′) (sym (cong (ul ⋆_) (L.abstractLeg .F-id) ∙ M .⋆IdR ul)))
        run = (switch x S.B.⋆ g) S.B.⋆ j
        v , p , h , k , sk , abstractEq , concreteEq =
          completeObservation {T} {Q} liftSlack x (l , u′ , lu′ , tt*) (compat lu′ ok) run
    in ((u′ , v) , p) , h , U.abstractTransition uu′ , k , sk ,
       (abstractEq ∙ U.abstractLeg .F-seq _ uu′ ∙
        cong (λ f → U.abstractTransition f ⋆⟨ A ⟩ U.abstractTransition uu′)
          (U.B.⋆IdL (g .fst .fst .fst))) ,
       (concreteEq ∙ cong (λ f → L.concreteTransition f ⋆⟨ C ⟩ k)
         (L.B.⋆IdR _ ∙ L.B.⋆IdL (g .fst .fst .snd)))
