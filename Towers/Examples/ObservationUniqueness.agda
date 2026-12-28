{-
  Does a concrete state determine its observation? In Witnesses
  we vary the evidence for a single answer. In Policies we change
  the answer itself by changing when we read a flag.
-}
module Towers.Examples.ObservationUniqueness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; isSetBool; true≢false; notEquiv)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category

{-
  Give every observation an extra bit. Both witnesses report the
  same state. Fix either bit at each end and the transition itself
  is the unique lift. This gives faithful interpretability. The bit
  defeats strong interpretability because the state cannot tell us
  which bit we used. Unlike the slack in Policies below,
  this bit never changes the abstract state or transition.
-}
module Witnesses where
  open import Cubical.Categories.Instances.FullSubcategory
  open import Cubical.Foundations.Equiv using (idEquiv)
  import Cubical.Categories.Span as S
  open import Towers.Bridge using (Bridge; Computation)
  open import Cubical.Categories.Span.Relation using (LeftUnique)
  open import Towers.Straight.Interpretability using (FaithfulInterpretability; StrongInterpretability; observationUnique)

  module _ {ℓ} (X : Computation {ℓ}) where
    -- Attach an independent value of type D to each state.
    observe : Type ℓ → Bridge X X
    observe D = S.span (FullSubcategory X (λ _ → D))
      (FullInclusion X _) (FullInclusion X _)

  module _ (X : Computation {ℓ-zero}) (x : Category.ob X) where
    -- The extra bit leaves transition recovery intact for fixed endpoints.
    faithful : FaithfulInterpretability (observe X Bool)
    -- The induced category inherits the original transitions.
    faithful _ _ = idEquiv _ .snd

    -- Distinct annotations never change the abstract state reported.
    agrees : LeftUnique (observe X Bool)
    -- The two projections forget exactly the same data.
    agrees _ _ p = p

    -- The concrete state cannot recover the annotation.
    notStrong : StrongInterpretability (observe X Bool) → ⊥
    -- Apply uniqueness at x to the two Boolean annotations.
    notStrong h = true≢false
      (λ i → observationUnique (observe X Bool) (h .fst) x
        ((x , true) , refl) ((x , false) , refl) i .fst .snd)

  {-
    An unused bit makes no difference to the computation, but swapping
    its values gives a nontrivial loop of implementations. Thus the
    type of implementations need not be a set. The same issue arises
    for comparisons that choose extra witness data.
  -}
  open import Cubical.Foundations.Univalence using (ua; uaβ)

  module _ (X : Computation {ℓ-zero}) (x : Category.ob X) where
    private
      -- Turn Boolean negation into a loop of implementations by univalence.
      swap : observe X Bool ≡ observe X Bool
      swap = cong (observe X) (ua notEquiv)

      -- Follow the false annotation around a loop and read the result.
      act : observe X Bool ≡ observe X Bool → Bool
      act p = transport (λ i → Category.ob (S.Span.apex (p i))) (x , false) .snd

    -- Equality of implementations can itself carry information.
    notSetImplementations : isSet (Bridge X X) → ⊥
    -- A constant loop preserves false, whereas swap changes it to true.
    notSetImplementations set = true≢false
      (sym (uaβ notEquiv false) ∙ cong act (set _ _ swap refl) ∙
       transportRefl false)

  -- The same obstruction occurs one dimension higher. A comparison can
  -- choose a type as its output witness, keeping every state and transition fixed.
  open import Cubical.Categories.Functor.Base
  open import Cubical.Categories.Span.Map using (SpanMap)
  module _ (X : Computation {ℓ-suc ℓ-zero}) (x : Category.ob X) where
    private
      T = observe X Type₀

      -- Replace every type annotation by D while retaining each run.
      choose : Type₀ → SpanMap T T
      choose D .SpanMap.map .Functor.F-ob (y , _) = y , D
      choose D .SpanMap.map .Functor.F-hom f = f
      choose D .SpanMap.map .Functor.F-id = refl
      choose D .SpanMap.map .Functor.F-seq _ _ = refl
      choose D .SpanMap.leg₁ = Functor≡ (λ _ → refl) (λ _ → refl)
      choose D .SpanMap.leg₂ = Functor≡ (λ _ → refl) (λ _ → refl)

      -- Negate the chosen Boolean annotation along a loop of comparisons.
      swap : choose Bool ≡ choose Bool
      swap = cong choose (ua notEquiv)

      -- Follow a value through the chosen types along the loop.
      act : choose Bool ≡ choose Bool → Bool
      act p = transport (λ i → (SpanMap.map (p i) ⟅ x , Bool ⟆) .snd) false

    -- Even equality of comparisons can carry information.
    notSetComparisons : isSet (SpanMap T T) → ⊥
    -- Distinguish swap from the constant loop by their action on false.
    notSetComparisons set = true≢false
      (sym (uaβ notEquiv false) ∙ cong act (set _ _ swap refl) ∙
       transportRefl false)

  -- Even a unique immediate observation can miss a loop of bridge
  -- states. Let B carry an extra type, ignored by both legs. At every
  -- crossing we choose Bool. The concrete computation determines the crossing point
  -- exactly, but swapping the two bits gives a loop in B that cannot
  -- come from a loop of observation points.
  import Towers.Skew.Base as Skew
  import Towers.Skew.Interpretability as SkewInterpretability
  open import Towers.Straight.AsSkew using (uniqueImmediateObservation)
  open import Towers.Test using (noSlack)
  open import Towers.Appendix.ObservationEmbedding using (FullEmbedding)
  open import Cubical.Foundations.Equiv using (isEquiv)

  module _ (X : Computation {ℓ-suc ℓ-zero}) (x : Category.ob X) where
    open Skew.SkewImplementation hiding (observe)

    private
      -- Fix both kinds of crossing at Bool, leaving the other types in B.
      fixed : Skew.SkewImplementation X X
      fixed .bridge = observe X Type₀
      fixed .ObservationPoint = Category.ob X
      fixed .RealizationPoint = Category.ob X
      fixed .observeAt y = y , Bool
      fixed .realizeAt y = y , Bool

    -- The unused types do not obstruct strong interpretation.
    strongWithUnusedType : SkewInterpretability.StrongInterpretability fixed (noSlack X)
    -- On crossing points the concrete state map and the run maps are identities.
    strongWithUnusedType =
      uniqueImmediateObservation fixed (λ _ _ → idEquiv _ .snd) ,
      λ _ _ → idEquiv _ .snd

    -- The inclusion nevertheless misses a loop of the observed bridge state.
    noFullEmbedding : FullEmbedding (O.include fixed) → ⊥
    -- Negation changes false to true, but a path coming from an
    -- observation point transports in the constant type Bool.
    noFullEmbedding (emb , _) with emb x x .isEquiv.equiv-proof (λ i → x , ua notEquiv i) .fst
    ... | p , e = true≢false
      (sym (uaβ notEquiv false) ∙
       cong (λ q → transport (λ i → snd (q i)) false) (sym e) ∙
       transportRefl false)

{-
  Two observers can each have a unique answer and still disagree.
  Start with a clear flag and take no concrete steps. One observer
  reads false immediately. Another finishes a pending store in
  the intermediate computation and reads true. Both policies give
  strong interpretation when used separately.

  Allow both reports and we lose uniqueness. Require a clear flag
  instead and we keep uniqueness, but once the flag is set we
  cannot observe at all. Strong interpretation alone does not
  promise an answer.

  Compare Witnesses above, where two observations
  differ only in the evidence they carry.
-}
module Policies where
  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Unit using (Unit; tt; tt*; isPropUnit)
  open import Cubical.Functions.Embedding using (isEmbedding→Inj)
  open import Towers.Examples.Fixtures.Return using (Bottom; Label)
  open import Towers.Straight.Base
  open import Towers.Test
  open import Towers.Skew.Base
  open import Towers.Appendix.Totality using (TotalObservationReachability)
  import Towers.Skew.Composition as C
  open import Towers.Skew.Interpretability
  open import Towers.Straight.AsSkew using (fromStraight; strongInterpretabilityId; uniqueImmediateObservation→embedding)

  private
    layer = fromStraight (idImpl Bottom)
    strongLayer = strongInterpretabilityId Bottom

    -- Here a transition is determined by its endpoints. Thus we can
    -- specify slack by saying where the flag must end up.
    policy : (Bool → Bool) → Test Bottom
    policy choose {x} {y} _ = choose x ≡ y

    now finish either : Test Bottom
    now = policy (λ x → x)
    finish = policy (λ _ → true)
    either _ = Unit

    idle = Category.id Bottom {false}
    -- The only nonempty change available from the clear state.
    setFlag : Bottom [ false , true ]
    setFlag = λ ()

    module Stack (up : Test Bottom) where
      composite = C.Stack.stack layer layer up now
      open SkewImplementation composite public using (R; O)
      faithful = faithfulInterpretabilityCompose layer layer up now (strongLayer .snd) (strongLayer .snd)
      report = interpret composite (faithful→ordinary composite faithful)

      -- The same starting witness and the very same concrete identity
      -- are used in all three cases.
      start : R.ob
      -- Start with both layers at false.
      start = false , false , idle , refl

      -- Choose a report b reachable by the permitted intermediate slack.
      stop : ∀ {b} (slack : Bottom [ false , b ]) → up {false} {b} slack → O.ob
      stop {b} slack ok = false , b , slack , ok

    -- All flag transitions with the same endpoints agree.
    flagProp : ∀ b → isProp (Label b)
    -- The labels are empty or have a single inhabitant.
    flagProp false = isProp⊥
    flagProp true = isPropUnit

    -- The policy fixes the next flag. The return to the concrete computation
    -- uses no slack. Once the two flags are fixed, the transition
    -- and the evidence that it passes the test are unique.
    uniquePolicy : (choose : Bool → Bool) → UniqueNextObservation layer (policy choose)
    -- Identify both reported bits with choose c. The remaining data
    -- are unique once those bits agree.
    uniquePolicy choose c x y =
      Σ≡Prop (λ _ → isPropΣ (isPropΠ λ _ → flagProp _) λ _ → isSetBool _ _)
        (sym (x .snd .snd) ∙ y .snd .snd)

    -- A policy may ask for an unreachable state. Uniqueness suffices.
    fixedPolicy : (choose : Bool → Bool) →
      StrongInterpretability (Stack.composite (policy choose))
        (noSlack Bottom)
    -- Combine the chosen upper policy with immediate observation below.
    fixedPolicy choose =
      strongInterpretabilityCompose layer layer (policy choose) now
        (noSlack Bottom)
        (uniquePolicy choose , strongLayer .snd) strongLayer

  module ReadNow where
    open Stack now
    -- Reading immediately gives a unique observation.
    strong : StrongInterpretability composite (noSlack Bottom)
    -- Choose the current bit at every state.
    strong = fixedPolicy (λ x → x)

    -- An idle run from false still reads false.
    reportsFalse : report start (stop {false} idle refl) idle ≡ idle
    -- Evaluate the report with empty intermediate slack.
    reportsFalse = refl

  module FinishStore where
    open Stack finish
    -- Finishing the store also gives a unique observation.
    strong : StrongInterpretability composite (noSlack Bottom)
    -- Require true at the upper endpoint.
    strong = fixedPolicy (λ _ → true)

    -- The very same idle concrete run now reads true.
    reportsTrue : report start (stop {true} setFlag refl) idle ≡ setFlag
    -- Evaluate the report with the store as intermediate slack.
    reportsTrue = refl

  -- A fixed choice can be impossible. No amount of extra work can
  -- clear the flag to meet this observation policy.
  module RequireClear where
    open Stack (policy (λ _ → false))
    -- Requiring false gives uniqueness even where observation is impossible.
    strong : StrongInterpretability composite (noSlack Bottom)
    -- Apply fixedPolicy with the constant false function.
    strong = fixedPolicy (λ _ → false)

    -- No concrete allowance can make this policy usable from true.
    noObservation : (S : Test Bottom) → NextObservation composite S true → ⊥
    -- Both advances preserve true, contradicting the required false.
    noObservation S ((_ , b , d , p) , f , _) = subst Label (sym p) (d (f tt))

  module AllowEither where
    open Stack either

    readNow finishStore : O.ob
    readNow = stop {false} idle tt
    finishStore = stop {true} setFlag tt

    -- The empty advance supports the old value.
    reportsFalse : report start readNow idle ≡ idle
    -- Use readNow as the endpoint.
    reportsFalse = refl

    -- The store supports the new value.
    reportsTrue : report start finishStore idle ≡ setFlag
    -- Use finishStore instead, keeping the same concrete run.
    reportsTrue = refl

    -- Reading immediately always works, even when we have another choice.
    total : TotalObservationReachability layer either
    -- Choose the empty advance at each state.
    total {z = c} _ _ = c , Category.id Bottom , tt

    -- Allowing either report fails the upper uniqueness premise already.
    ambiguousSlack : UniqueNextObservation layer either → ⊥
    -- Compare the identity and the store at false.
    ambiguousSlack next =
      true≢false (cong fst (next false (true , setFlag , tt) (false , idle , tt)))

    -- Even with no concrete slack the stack has two immediate reports.
    notStrong : StrongInterpretability composite (noSlack Bottom) → ⊥
    -- Uniqueness would identify their observation points and hence their bits.
    notStrong (unique , _) =
      true≢false (cong O.abstractState
        (isEmbedding→Inj (uniqueImmediateObservation→embedding composite unique) finishStore readNow refl))

    -- Keep the very same composite, including both observations of false.
    -- Require the concrete computation to finish the store before we observe it.
    -- At true the intermediate layer can only report true.
    alwaysFinish : TotalObservationReachability composite finish
    -- Set the concrete bit and leave the intermediate bit unchanged.
    alwaysFinish _ _ = (true , true , (λ x → x) , tt) , (λ _ → tt) , refl

    private
      -- Ask for an observation without first running the machine.
      finishAt : ∀ c → NextObservation composite finish c
      finishAt c = alwaysFinish (Category.id Bottom {c}) tt*

      -- Every observation admitted by finish agrees with this one.
      forced : ∀ c (x : NextObservation composite finish c) → finishAt c ≡ x
      -- The concrete endpoint must be true and the intermediate bit
      -- cannot decrease. Only proofs between fixed endpoints remain.
      forced c ((false , _) , _ , p) = Cubical.Data.Empty.rec (true≢false p)
      forced c ((true , false , d , _) , _) = Cubical.Data.Empty.rec (d tt)
      forced c ((true , true , d , tt) , f , p) i =
        (true , true , isPropΠ (λ _ → isPropUnit) (λ x → x) d i , tt) ,
        isPropΠ (λ _ → isPropUnit) (λ _ → tt) f i , isSetBool _ _ refl p i

    -- Requiring the store on the outside restores strong interpretation.
    strongAfterStore : StrongInterpretability composite finish
    -- Use forced for uniqueness and keep the original faithful lifts.
    strongAfterStore = (λ c → isContr→isProp (finishAt c , forced c)) , faithful
