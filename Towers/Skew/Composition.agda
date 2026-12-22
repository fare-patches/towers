{-
  Two workers independently compress two blocks of data. The upper
  layer records only the first block as finished, the lower only the
  second. Neither can reach the other's state without undoing work.
  Yet each can finish the remaining block and reach the same state.

  A state of the composite bridge records both accounts a and x,
  a common future z and the work each still has to do to reach it.
  In rewriting terminology a and x are joinable. Confluence would
  guarantee joinability for every pair of states reached from a
  common ancestor. We only need a join for the pair we put in B.

  Once chosen, z can advance but cannot be revised. Each layer must
  account for the same work whether it catches up before or after
  that advance. If the next block depends on an input still to come,
  choosing a z that assumes its value could rule out a legitimate
  continuation. To keep every choice open, stop short of that input.

  To resume execution, we need to get from the state a supplied by
  the upper layer to a state x accepted by the lower one. To observe,
  we need to get from x to a. Each advance must fit its own budget.
  A common future alone guarantees neither direction.

  For a run from realization to observation, the upper layer must
  account for the initial advance, the work reported by the lower
  layer and the final advance, in that order.
-}
module Towers.Skew.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Cospan
open import Towers.Implementation
open import Towers.Test using (Test; anyTransition)
open import Towers.Skew.Base using (SkewImplementation; realization; observation; Observability; Realizability)

module Stack {ℓ} {A M C : Computation {ℓ}}
             (U : SkewImplementation A M) (L : SkewImplementation M C)
             (toObservation toRealization : Test M) where
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    open CospanMaps M
    open Category M using (_⋆_)

  open SkewImplementation
  stack : SkewImplementation A C

  -- The middle states are related by a cospan a → z ← x. For
  -- independent tasks, pair the advances componentwise, even when
  -- different layers are ahead on different tasks. See Cicala2019.
  stack .bridgeSpan = composeViaCospan U.bridgeSpan L.bridgeSpan

  -- In both directions the machine identifies the lower point first.
  -- Resume from the upper point and advance to the lower one.
  stack .Point realization =
    Σ[ s ∈ L.Point realization ] Σ[ r ∈ U.Point realization ]
    Σ[ d ∈ M [ U.concreteState (U.atPoint realization r) ,
                L.abstractState (L.atPoint realization s) ] ] toRealization d
  -- Observe from the lower point and advance to the upper one.
  stack .Point observation =
    Σ[ v ∈ L.Point observation ] Σ[ o ∈ U.Point observation ]
    Σ[ u ∈ M [ L.abstractState (L.atPoint observation v) ,
                U.concreteState (U.atPoint observation o) ] ] toObservation u
  -- At realization x is already at the common future, so the right
  -- leg is the identity. At observation a is there, so the left leg
  -- is the identity. See Niefield2012 for companion and conjoint.
  stack .atPoint realization (s , r , d , _) =
    ((U.atPoint realization r , L.atPoint realization s) , _) , companion d .snd
  stack .atPoint observation (v , o , u , _) =
    ((U.atPoint observation o , L.atPoint observation v) , _) , conjoint u .snd

  -- The common future at the start is the lower state. At the end
  -- it is the upper state. Thus the lower run followed by u fixes
  -- the entire run between common futures, even if neither layer
  -- stays ahead throughout. If the two layers report middle runs
  -- p and q respectively, they must agree that d ⋆ q ⋆ u ≡ p.
  account : ∀ {a b x y} (d : M [ U.concreteState a , L.abstractState x ])
    (u : M [ L.abstractState y , U.concreteState b ]) (w : U.B [ a , b ]) (l : L.B [ x , y ]) →
    Iso (Cell (companion d) (conjoint u) (U.concreteTransition w) (L.abstractTransition l))
        ((d ⋆ L.abstractTransition l) ⋆ u ≡ U.concreteTransition w)
  account d u w l = companionConjoint d u (U.concreteTransition w) (L.abstractTransition l)

  -- Pair the two layer runs with the induced run of common futures.
  join : ∀ {a b x y} (d : M [ U.concreteState a , L.abstractState x ])
    (u : M [ L.abstractState y , U.concreteState b ]) (w : U.B [ a , b ]) (l : L.B [ x , y ]) →
    U.concreteTransition w ≡ (d ⋆ L.abstractTransition l) ⋆ u →
    SkewImplementation.B stack [ (((a , x) , _) , companion d .snd) ,
                                  (((b , y) , _) , conjoint u .snd) ]
  join d u w l eq = ((w , l) , c .fst) , c .snd
    where c = Iso.inv (account d u w l) (sym eq)

  -- Going from O to R, the lower layer accounts for the upper run
  -- with the observation slack before it and realization slack after it.
  reverseAccount : ∀ {a b x y} (u : M [ L.abstractState x , U.concreteState a ])
    (d : M [ U.concreteState b , L.abstractState y ]) (w : U.B [ a , b ]) (l : L.B [ x , y ]) →
    Iso (Cell (conjoint u) (companion d) (U.concreteTransition w) (L.abstractTransition l))
        ((u ⋆ U.concreteTransition w) ⋆ d ≡ L.abstractTransition l)
  reverseAccount u d w l = conjointCompanion u d (U.concreteTransition w) (L.abstractTransition l)

  -- Pair the runs from an observation point to a realization point.
  reverseJoin : ∀ {a b x y} (u : M [ L.abstractState x , U.concreteState a ])
    (d : M [ U.concreteState b , L.abstractState y ]) (w : U.B [ a , b ]) (l : L.B [ x , y ]) →
    L.abstractTransition l ≡ (u ⋆ U.concreteTransition w) ⋆ d →
    SkewImplementation.B stack [ (((a , x) , _) , conjoint u .snd) ,
                                  (((b , y) , _) , companion d .snd) ]
  reverseJoin u d w l eq = ((w , l) , c .fst) , c .snd
    where c = Iso.inv (reverseAccount u d w l) (sym eq)

  -- Observe below, then observe above, including the initial advance d.
  -- The upper continuation u stays in the observation point. Only the
  -- lower continuation k runs on the machine.
  observabilityCompose : {S : Test C} →
    Observability U toObservation → Observability L S → Observability stack S
  observabilityCompose hi lo (s , r , d , _) f with lo s f
  ... | v , l , k , sk , e with hi r (d ⋆ L.abstractTransition l)
  ... | o , w , u , su , eq = (v , o , u , su) , join d u w l eq , k , sk , e

  -- Realize above, then realize below, including the initial advance u.
  -- The lower continuation d stays in the realization point. Only k
  -- extends the request made of the abstract computation.
  realizabilityCompose : {S : Test A} →
    Realizability U S → Realizability L toRealization → Realizability stack S
  realizabilityCompose hi lo (v , o , u , _) f with hi o f
  ... | r , w , k , sk , e with lo v (u ⋆ U.concreteTransition w)
  ... | s , l , d , sd , eq = (s , r , d , sd) , reverseJoin u d w l eq , k , sk , e

open Stack public using (observabilityCompose; realizabilityCompose)

-- Allow any middle transition when no slack policy is specified.
composeSkew : ∀ {ℓ} {A M C : Computation {ℓ}} →
  SkewImplementation A M → SkewImplementation M C → SkewImplementation A C
composeSkew {M = M} U L = Stack.stack U L (anyTransition M) (anyTransition M)
