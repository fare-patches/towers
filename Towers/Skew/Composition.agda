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
open import Towers.Crossability using (Departures)
open import Towers.Implementation
open import Towers.Test using (Test; anyTransition)
open import Towers.Skew.Base using
  ( SkewImplementation; Observability; Realizability
  ; TotalObservationReachability; TotalRealizationReachability)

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

  -- A composite bridge state consists of a state of each bridge,
  -- a common future in M and two slack transitions leading from
  -- the respective accounts of M to that future (see Cicala2019).
  -- Neither account need be ahead of the other.
  --
  -- In rewriting terminology the two states in M are joinable.
  -- Confluence would guarantee this for every pair reached from a
  -- common ancestor. We only need a join for the pair we put in B.
  --
  -- Choosing the common future commits us to both advances. If
  -- either assumes a value for an input still to come, we may rule
  -- out a legitimate continuation. To keep every choice open, stop
  -- short of that input.
  stack .bridgeSpan = composeViaCospan U.bridgeSpan L.bridgeSpan

  -- At realization the lower layer is already at the common future.
  -- Only the upper layer has to advance. At observation the roles
  -- are exchanged. See Niefield2012 for companion and conjoint.
  stack .RealizationPoint =
    Σ[ rL ∈ L.RealizationPoint ] Σ[ rU ∈ U.RealizationPoint ]
    Σ[ ul ∈ M [ U.R.concreteState rU , L.R.abstractState rL ] ] toRealization ul
  stack .ObservationPoint =
    Σ[ oL ∈ L.ObservationPoint ] Σ[ oU ∈ U.ObservationPoint ]
    Σ[ lu ∈ M [ L.O.abstractState oL , U.O.concreteState oU ] ] toObservation lu
  stack .realizeAt (rL , rU , ul , _) =
    ((U.realizeAt rU , L.realizeAt rL) , _) , companion ul .snd
  stack .observeAt (oL , oU , lu , _) =
    ((U.observeAt oU , L.observeAt oL) , _) , conjoint lu .snd

  -- The upper bridge runs from u to u′, the lower from l to l′.
  -- We name each transition by its endpoints. For instance, ul
  -- goes from the upper account of M at u to the lower one at l.
  --
  -- A roundtrip from A through C and back. This characterization
  -- applies anywhere in B where the initial slack goes from upper
  -- to lower and the final slack from lower to upper. Neither
  -- endpoint needs to be a designated crossing point. In particular,
  -- it applies to every run from R to O.
  --
  -- In M the upper run must equal the initial slack ul, followed by the
  -- lower run, followed by the final slack l′u′. This equality
  -- determines the entire transition between common futures.
  abstractRoundtripViaConcrete : ∀ {u u′ l l′}
    (ul : M [ U.concreteState u , L.abstractState l ])
    (l′u′ : M [ L.abstractState l′ , U.concreteState u′ ])
    (uu′ : U.B [ u , u′ ]) (ll′ : L.B [ l , l′ ]) →
    Iso (Cell (companion ul) (conjoint l′u′) (U.concreteTransition uu′) (L.abstractTransition ll′))
        ((ul ⋆ L.abstractTransition ll′) ⋆ l′u′ ≡ U.concreteTransition uu′)
  abstractRoundtripViaConcrete ul l′u′ uu′ ll′ =
    companionConjoint ul l′u′ (U.concreteTransition uu′) (L.abstractTransition ll′)

  -- Use that equality to build a run in the composite bridge.
  buildAbstractRoundtripViaConcrete : ∀ {u u′ l l′}
    (ul : M [ U.concreteState u , L.abstractState l ])
    (l′u′ : M [ L.abstractState l′ , U.concreteState u′ ])
    (uu′ : U.B [ u , u′ ]) (ll′ : L.B [ l , l′ ]) →
    U.concreteTransition uu′ ≡ (ul ⋆ L.abstractTransition ll′) ⋆ l′u′ →
    SkewImplementation.B stack [ (((u , l) , _) , companion ul .snd) ,
                                  (((u′ , l′) , _) , conjoint l′u′ .snd) ]
  buildAbstractRoundtripViaConcrete ul l′u′ uu′ ll′ eq = ((uu′ , ll′) , c .fst) , c .snd
    where c = Iso.inv (abstractRoundtripViaConcrete ul l′u′ uu′ ll′) (sym eq)

  -- A roundtrip from C through A and back. Exchange the roles of
  -- the layers. Time still runs forward. The initial slack goes
  -- from lower to upper and the final slack from upper to lower.
  -- Again this applies anywhere in B with these endpoint conditions,
  -- in particular to every run from O to R.
  --
  -- In M the lower run must equal the initial slack lu, followed by
  -- the upper run, followed by the final slack u′l′.
  concreteRoundtripViaAbstract : ∀ {u u′ l l′}
    (lu : M [ L.abstractState l , U.concreteState u ])
    (u′l′ : M [ U.concreteState u′ , L.abstractState l′ ])
    (uu′ : U.B [ u , u′ ]) (ll′ : L.B [ l , l′ ]) →
    Iso (Cell (conjoint lu) (companion u′l′) (U.concreteTransition uu′) (L.abstractTransition ll′))
        ((lu ⋆ U.concreteTransition uu′) ⋆ u′l′ ≡ L.abstractTransition ll′)
  concreteRoundtripViaAbstract lu u′l′ uu′ ll′ =
    conjointCompanion lu u′l′ (U.concreteTransition uu′) (L.abstractTransition ll′)

  buildConcreteRoundtripViaAbstract : ∀ {u u′ l l′}
    (lu : M [ L.abstractState l , U.concreteState u ])
    (u′l′ : M [ U.concreteState u′ , L.abstractState l′ ])
    (uu′ : U.B [ u , u′ ]) (ll′ : L.B [ l , l′ ]) →
    L.abstractTransition ll′ ≡ (lu ⋆ U.concreteTransition uu′) ⋆ u′l′ →
    SkewImplementation.B stack [ (((u , l) , _) , conjoint lu .snd) ,
                                  (((u′ , l′) , _) , companion u′l′ .snd) ]
  buildConcreteRoundtripViaAbstract lu u′l′ uu′ ll′ eq = ((uu′ , ll′) , c .fst) , c .snd
    where c = Iso.inv (concreteRoundtripViaAbstract lu u′l′ uu′ ll′) (sym eq)

  -- Observe below, then above, including the initial slack ul.
  -- The upper continuation stays in the observation point. Only
  -- the lower continuation k runs on the machine.
  observabilityCompose : {S : Test C} →
    Observability U toObservation → Observability L S → Observability stack S
  observabilityCompose hi lo (rL , rU , ul , _) f with lo rL f
  ... | oL , ll′ , k , sk , e with hi rU (ul ⋆ L.abstractTransition ll′)
  ... | oU , uu′ , l′u′ , ok , eq =
    (oL , oU , l′u′ , ok) , buildAbstractRoundtripViaConcrete ul l′u′ uu′ ll′ eq , k , sk , e

  -- Realize above, then below, including the initial slack lu.
  -- The lower continuation stays in the realization point. Only k
  -- extends the request made of the abstract computation.
  realizabilityCompose : {S : Test A} →
    Realizability U S → Realizability L toRealization → Realizability stack S
  realizabilityCompose hi lo (oL , oU , lu , _) f with hi oU f
  ... | rU , uu′ , k , sk , e with lo oL (lu ⋆ U.concreteTransition uu′)
  ... | rL , ll′ , u′l′ , ok , eq =
    (rL , rU , u′l′ , ok) , buildConcreteRoundtripViaAbstract lu u′l′ uu′ ll′ eq , k , sk , e

  -- Every machine input must be covered. Only the middle states
  -- actually reported by L need an observation above. The extra
  -- work above stays in the composite crossing point.
  totalObservationReachabilityFrom : {S : Test C} →
    (∀ oL → Departures U.observe toObservation (L.O.abstractState oL)) →
    TotalObservationReachability L S →
    TotalObservationReachability stack S
  totalObservationReachabilityFrom hi lo c with lo c
  ... | oL , f , sf = (oL , hi oL) , f , sf

  totalObservationReachabilityCompose : {S : Test C} →
    TotalObservationReachability U toObservation → TotalObservationReachability L S →
    TotalObservationReachability stack S
  totalObservationReachabilityCompose {S} hi =
    totalObservationReachabilityFrom {S} (λ oL → hi (L.O.abstractState oL))

  -- Going down, U chooses the middle state. The composite still
  -- lists the lower crossing first, just as it does on the way up.
  totalRealizationReachabilityFrom : {S : Test A} →
    TotalRealizationReachability U S →
    (∀ rU → Departures L.realize toRealization (U.R.concreteState rU)) →
    TotalRealizationReachability stack S
  totalRealizationReachabilityFrom hi lo a with hi a
  ... | rU , f , sf with lo rU
  ... | rL , d , sd = (rL , rU , d , sd) , f , sf

  totalRealizationReachabilityCompose : {S : Test A} →
    TotalRealizationReachability U S → TotalRealizationReachability L toRealization →
    TotalRealizationReachability stack S
  totalRealizationReachabilityCompose {S} hi lo =
    totalRealizationReachabilityFrom {S} hi (λ rU → lo (U.R.concreteState rU))

open Stack public using (observabilityCompose; realizabilityCompose;
  totalObservationReachabilityCompose; totalRealizationReachabilityCompose)

-- Allow any middle transition when no slack policy is specified.
composeSkew : ∀ {ℓ} {A M C : Computation {ℓ}} →
  SkewImplementation A M → SkewImplementation M C → SkewImplementation A C
composeSkew {M = M} U L = Stack.stack U L (anyTransition M) (anyTransition M)
