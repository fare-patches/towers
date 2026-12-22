{-
  How do we compose two implementations when their crossing points
  in the middle computation need never coincide?

  Suppose we implement A in M and M in C. The upper and lower
  implementations may each have their own account of the current
  state of M. Either may be ahead of the other. If several tasks
  proceed in parallel, each implementation may be ahead on some
  and behind on others.

  We reconcile the two accounts by exhibiting a common future
  in M, together with the transitions by which each can reach it.
  We call these transitions computational slack.

  As the computation proceeds, the common future may advance
  (in all the different ways that both computations allow)
  but cannot be revised. From either point of view, the old slack
  followed by the advance of the common future must equal the
  local transition followed by the new slack.

  To realize, the upper layer must be able to advance in M to
  where the lower layer can take over. To observe, the lower
  layer must be able to advance in M to where the upper layer
  can take over. Each direction has its own test for admissible slack.

  We prove that Observability and Realizability each compose.
  The crossing points of the composite implementation record
  the slack in the middle computation.
-}
module Towers.Skew.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Cospan
open import Towers.Implementation
open import Towers.Test using (Test; anyTransition)
open import Towers.Skew.Base using (SkewImplementation; Observability; Realizability)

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

  -- The cospan a → z ← x records how the two middle states reach
  -- a common future z (see Cicala2019). In rewriting terminology,
  -- a and x are joinable. Confluence would guarantee this for every
  -- pair reached from a common ancestor. We only need a join for
  -- the pair we put in the bridge.
  --
  -- Choosing z commits us to both advances. If either assumes a
  -- value for an input still to come, we may rule out a legitimate
  -- continuation. To keep every choice open, stop short of that input.
  stack .bridgeSpan = composeViaCospan U.bridgeSpan L.bridgeSpan

  -- In both directions the machine identifies the lower point first.
  -- Resume from the upper point and advance to the lower one.
  stack .RealizationPoint =
    Σ[ s ∈ L.RealizationPoint ] Σ[ r ∈ U.RealizationPoint ]
    Σ[ d ∈ M [ U.R.concreteState r , L.R.abstractState s ] ] toRealization d
  -- Observe from the lower point and advance to the upper one.
  stack .ObservationPoint =
    Σ[ v ∈ L.ObservationPoint ] Σ[ o ∈ U.ObservationPoint ]
    Σ[ u ∈ M [ L.O.abstractState v , U.O.concreteState o ] ] toObservation u
  -- At realization x is already at the common future, so the right
  -- leg is the identity. At observation a is there, so the left leg
  -- is the identity. See Niefield2012 for companion and conjoint.
  stack .realizeAt (s , r , d , _) =
    ((U.realizeAt r , L.realizeAt s) , _) , companion d .snd
  stack .observeAt (v , o , u , _) =
    ((U.observeAt o , L.observeAt v) , _) , conjoint u .snd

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
