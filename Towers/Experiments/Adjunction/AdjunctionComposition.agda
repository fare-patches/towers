{-
  When do two layers that each recover a transition after a round
  trip still do so together? We give sufficient conditions. After
  the two prescribed advances the layers must still connect, and
  we must be able to identify the middle work uniquely once the
  extra work at both ends has been included.

  Experimental. The computational motivation remains insufficient.
  Open question. Could composing bisimulations explain which of our
  assumptions on the middle computation are necessary?

  Think of a bytecode trace with a known prologue and epilogue.
  If every relevant trace splits uniquely into those parts and a
  body, we can recover the body for the source debugger. We need
  no way to execute the prologue or epilogue backwards.

  AdvanceSlack says how the realization slack changes when we advance
  both endpoints. The equivalence required of wrap below gives
  existence as well as uniqueness of the body, for each fixed pair
  of endpoints. Under these hypotheses adjunctionCompose constructs
  both translations and proves both round-trip laws.
-}
module Towers.Experiments.Adjunction.AdjunctionComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Budget
open import Towers.Skew.Excursion
open import Towers.Experiments.Adjunction.RoundtripRecovery

open SkewImplementation
open Excursion
open AdjunctionUpToSimple
open Functor
open NatTrans

module StackAdjunctions {ℓ} {A M C : Computation {ℓ}}
    (U : SkewImplementation A M) (L : SkewImplementation M C)
    (obsSlack realSlack : Test M)
    {P : Test A} {Q Q' : Test M} {S : Test C}
    {T : Functor (DirectionalSkewView.R U) (DirectionalSkewView.R U)}
    {V : Functor (DirectionalSkewView.R L) (DirectionalSkewView.R L)}
    {δ : NatTrans (𝟙⟨ _ ⟩) T} {ε : NatTrans (𝟙⟨ _ ⟩) V}
    (hi : AdjunctionUpToSimple U P Q T δ)
    (lo : AdjunctionUpToSimple L Q' S V ε) where

  private
    module B = Budgeted U L obsSlack realSlack
    open DirectionalSkewView U renaming (R to RU; O to OU)
    open DirectionalSkewView L renaming (R to RL; O to OL)
    open DirectionalSkewView B.composite
    module M = Category M
    -- Each composite witness includes one witness per layer. The order
    -- follows the direction of travel, down for r and up for o.
    upperR : R.ob → RU.ob
    upperR (((r , _) , _) , _) = r
    lowerR : R.ob → RL.ob
    lowerR (((_ , r) , _) , _) = r
    downSlack : (r : R.ob) →
      M [ RU.concreteState (upperR r) , RL.abstractState (lowerR r) ]
    downSlack ((_ , d) , _) = d

    lowerO : O.ob → OL.ob
    lowerO (((o , _) , _) , _) = o
    upperO : O.ob → OU.ob
    upperO (((_ , o) , _) , _) = o
    upSlack : (o : O.ob) →
      M [ OL.abstractState (lowerO o) , OU.concreteState (upperO o) ]
    upSlack ((_ , u) , _) = u

  -- δ moves the upper realization by T and ε the lower one by V.
  -- next joins the new endpoints and admitted checks its budget.
  -- square equates two ways to advance across the interface.
  -- natural says the new slack transitions still agree when r changes by g.
  record AdvanceSlack : Type ℓ where
    no-eta-equality
    field
      next : (r : R.ob) →
        M [ RU.concreteState (T ⟅ upperR r ⟆) , RL.abstractState (V ⟅ lowerR r ⟆) ]
      admitted : ∀ r → realSlack (next r)
      square : ∀ r → downSlack r M.⋆ RL.abstractTransition (ε ⟦ lowerR r ⟧) ≡
        RU.concreteTransition (δ ⟦ upperR r ⟧) M.⋆ next r
      natural : ∀ {r r'} (g : R [ r , r' ]) →
        next r M.⋆ RL.abstractTransition (F-hom V (g .fst .snd)) ≡
        RU.concreteTransition (F-hom T (g .fst .fst)) M.⋆ next r'

  -- To ask the lower layer for the middle transition k, include the
  -- travel to its start (upSlack), the travel from its end (downSlack)
  -- and the advance ε that the lower round trip adds at the end.
  wrap : (o : O.ob) (r : R.ob) →
    M [ OU.concreteState (upperO o) , RU.concreteState (upperR r) ] →
    M [ OL.abstractState (lowerO o) , RL.abstractState (V ⟅ lowerR r ⟆) ]
  wrap o r k =
    ((upSlack o M.⋆ k) M.⋆ downSlack r) M.⋆ RL.abstractTransition (ε ⟦ lowerR r ⟧)

  module _ (a : AdvanceSlack) where
    open AdvanceSlack a

    -- Shift a composite realization by moving both witnesses and
    -- replacing the old slack with next. The square for each r makes
    -- the two advances one transition of the composite.
    shift : Functor R R
    shift .F-ob r = ((T ⟅ upperR r ⟆ , V ⟅ lowerR r ⟆) , next r) , admitted r
    shift .F-hom {r} {r'} g =
      (F-hom T (g .fst .fst) , F-hom V (g .fst .snd)) , natural {r} {r'} g
    shift .F-id = ΣPathP (ΣPathP (F-id T , F-id V) ,
      isProp→PathP (λ _ → M.isSetHom _ _) _ _)
    shift .F-seq f g = ΣPathP (ΣPathP (F-seq T _ _ , F-seq V _ _) ,
      isProp→PathP (λ _ → M.isSetHom _ _) _ _)

    advance : NatTrans (𝟙⟨ R ⟩) shift
    advance .N-ob r = (δ ⟦ upperR r ⟧ , ε ⟦ lowerR r ⟧) , square r
    advance .N-hom g = ΣPathP (ΣPathP (N-hom δ _ , N-hom ε _) ,
      isProp→PathP (λ _ → M.isSetHom _ _) _ _)

  module _ (a : AdvanceSlack) (unique : ∀ o r → isEquiv (wrap o r)) where
    open AdvanceSlack a

    private
      -- factor inverts the operation of surrounding k with extra work.
      -- It does not invert any of the individual transitions in M.
      factor : ∀ o r →
        M [ OL.abstractState (lowerO o) , RL.abstractState (V ⟅ lowerR r ⟆) ] →
        M [ OU.concreteState (upperO o) , RU.concreteState (upperR r) ]
      factor o r = invEq (wrap o r , unique o r)

      -- lo interprets f all the way to the advanced lower destination.
      -- Recover the part between the endpoints that hi expects.
      middle : ∀ o r → C [ O.concreteState o , R.concreteState r ] →
        M [ OU.concreteState (upperO o) , RU.concreteState (upperR r) ]
      middle o r f = factor o r (interpretTransition lo (lowerO o) (lowerR r) f)

      -- Uniqueness forces the recovered transition to be natural at both ends.
      beforeMiddle : ∀ {o o'} (g : O [ o , o' ]) r f →
        middle o r (O.concreteTransition {o} {o'} g ⋆⟨ C ⟩ f) ≡
        OU.concreteTransition (g .fst .snd) M.⋆ middle o' r f
      beforeMiddle {o} {o'} g r f =
        let u = OU.concreteTransition (g .fst .snd)
            v = OL.abstractTransition (g .fst .fst)
            k = middle o' r f
            s = upSlack o
            t = downSlack r
            e = RL.abstractTransition (ε ⟦ lowerR r ⟧)
            eq = sym (M.⋆Assoc s u k) ∙ cong (M._⋆ k) (g .snd) ∙
              M.⋆Assoc v _ _
            path = cong (M._⋆ e) (cong (M._⋆ t) eq ∙ M.⋆Assoc v _ t)
              ∙ M.⋆Assoc v _ e
              ∙ cong (v M.⋆_) (secEq (wrap o' r , unique o' r)
                (interpretTransition lo (lowerO o') (lowerR r) f))
        in cong (factor o r)
             (lo .up .before (g .fst .fst) (lowerR r) f ∙ sym path)
           ∙ retEq (wrap o r , unique o r) (u M.⋆ k)

      -- Moving the destination changes the lower advance from e to e′.
      -- nat moves the lower change v past e′, turning v into w. The
      -- slack square then lets us recognize the same wrapped transition.
      afterMiddle : ∀ o {r r'} (g : R [ r , r' ]) f →
        middle o r' (f ⋆⟨ C ⟩ R.concreteTransition {r} {r'} g) ≡
        middle o r f M.⋆ RU.concreteTransition (g .fst .fst)
      afterMiddle o {r} {r'} g f =
        let u = RU.concreteTransition (g .fst .fst)
            v = RL.abstractTransition (g .fst .snd)
            w = RL.abstractTransition (F-hom V (g .fst .snd))
            k = middle o r f
            s = upSlack o
            e = RL.abstractTransition (ε ⟦ lowerR r ⟧)
            e' = RL.abstractTransition (ε ⟦ lowerR r' ⟧)
            nat = sym (F-seq RL.abstractLeg _ _) ∙ cong (RL.abstractTransition)
              (N-hom ε (g .fst .snd)) ∙ F-seq RL.abstractLeg _ _
            eq = cong (M._⋆ downSlack r') (sym (M.⋆Assoc s k u)) ∙
              M.⋆Assoc _ u _ ∙ cong ((s M.⋆ k) M.⋆_) (sym (g .snd)) ∙
              sym (M.⋆Assoc _ _ v)
            path = cong (M._⋆ e') eq ∙ M.⋆Assoc _ v e' ∙
              cong (((s M.⋆ k) M.⋆ downSlack r) M.⋆_) nat ∙
              sym (M.⋆Assoc _ e w) ∙ cong (M._⋆ w)
                (secEq (wrap o r , unique o r)
                  (interpretTransition lo (lowerO o) (lowerR r) f))
        in cong (factor o r')
             (lo .up .after (lowerO o) (g .fst .snd) f ∙ sym path)
           ∙ retEq (wrap o r' , unique o r') (k M.⋆ u)

    adjunctionCompose :
      AdjunctionUpToSimple B.composite P S (shift a) (advance a)
    adjunctionCompose .down = B.realization (hi .down) (lo .down)
    adjunctionCompose .up .takeHome o r f =
      interpretTransition hi (upperO o) (upperR r) (middle o r f)
    adjunctionCompose .up .before {o} {o'} g r f =
      cong (interpretTransition hi (upperO o) (upperR r))
        (beforeMiddle {o} {o'} g r f) ∙
      hi .up .before (g .fst .snd) (upperR r) (middle o' r f)
    adjunctionCompose .up .after o {r} {r'} g f =
      cong (interpretTransition hi (upperO o) (upperR r'))
        (afterMiddle o {r} {r'} g f) ∙
      hi .up .after (upperO o) (g .fst .fst) (middle o r f)
    adjunctionCompose .abstractSimple r = hi .abstractSimple (upperR r)
    adjunctionCompose .concreteSimple r = lo .concreteSimple (lowerR r)
    -- Starting in A, the lower round trip yields wrap o r k. Factoring
    -- recovers k, leaving just the upper round trip to account for.
    adjunctionCompose .abstractRoundtripRecovery o r h =
      let k = hi .down .takeHome (upperO o) (upperR r) h
      in cong (interpretTransition hi (upperO o) (upperR r))
           (cong (factor o r) (lo .abstractRoundtripRecovery (lowerO o) (lowerR r)
             ((upSlack o M.⋆ k) M.⋆ downSlack r)) ∙
            retEq (wrap o r , unique o r) k) ∙
         hi .abstractRoundtripRecovery (upperO o) (upperR r) h
    -- Starting in C, the upper round trip appends d. The square
    -- exchanges d followed by next r for the old slack followed by e.
    -- This restores the whole lower interpretation for its round trip.
    adjunctionCompose .concreteRoundtripRecovery o r f =
      let k = middle o r f
          s = upSlack o
          d = RU.concreteTransition (δ ⟦ upperR r ⟧)
          e = RL.abstractTransition (ε ⟦ lowerR r ⟧)
      in cong (lo .down .takeHome (lowerO o) (V ⟅ lowerR r ⟆))
           (cong (M._⋆ next r)
             (cong (s M.⋆_)
                (hi .concreteRoundtripRecovery (upperO o) (upperR r) k)
              ∙ sym (M.⋆Assoc s k d)) ∙
            M.⋆Assoc _ d _ ∙ cong ((s M.⋆ k) M.⋆_) (sym (square r)) ∙
            sym (M.⋆Assoc _ _ e) ∙ secEq (wrap o r , unique o r)
              (interpretTransition lo (lowerO o) (lowerR r) f)) ∙
         lo .concreteRoundtripRecovery (lowerO o) (lowerR r) f
