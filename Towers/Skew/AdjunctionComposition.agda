{-
  When do two layers that each recover a transition after a round
  trip still do so together? We give sufficient conditions. After
  the two prescribed advances the layers must still connect, and
  we must be able to identify the middle work uniquely once the
  extra work at both ends has been included.

  Think of a bytecode trace with a known prologue and epilogue.
  If every relevant trace splits uniquely into those parts and a
  body, we can recover the body for the source debugger. We need
  no way to execute the prologue or epilogue backwards.

  AdvanceLag says how the realization lag changes when we advance
  both endpoints. The equivalence required of wrap below gives
  existence as well as uniqueness of the body, for each fixed pair
  of endpoints. Under these hypotheses adjunctionCompose constructs
  both translations and proves both round-trip laws.
-}
module Towers.Skew.AdjunctionComposition where

open import Cubical.Foundations.Prelude hiding (lower)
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
open import Towers.Skew.Transposition

open SkewImplementation
open Excursion
open AdjunctionUpToSimple
open Functor
open NatTrans

module StackAdjunctions {ℓ} {A M C : Computation {ℓ}}
    (U : SkewImplementation A M) (L : SkewImplementation M C)
    (obsLag realLag : Test M)
    {P : Test A} {Q Q' : Test M} {S : Test C}
    {T : Functor (View.O (realize U)) (View.O (realize U))}
    {V : Functor (View.O (realize L)) (View.O (realize L))}
    {δ : NatTrans (𝟙⟨ _ ⟩) T} {ε : NatTrans (𝟙⟨ _ ⟩) V}
    (hi : AdjunctionUpToSimple U P Q T δ)
    (lo : AdjunctionUpToSimple L Q' S V ε) where

  private
    module B = Budgeted U L obsLag realLag
    module O = View (observe B.composite)
    module R = View (realize B.composite)
    module OU = View (observe U)
    module RU = View (realize U)
    module OL = View (observe L)
    module RL = View (realize L)
    module M = Category M
    -- Read a realization from upper to lower. Read an observation
    -- from source (lower) to target (upper). Both connect through M.
    upper : R.O.ob → RU.O.ob
    upper z = z .fst .fst .fst
    lower : R.O.ob → RL.O.ob
    lower z = z .fst .fst .snd
    source : O.O.ob → OL.O.ob
    source z = z .fst .fst .fst
    target : O.O.ob → OU.O.ob
    target z = z .fst .fst .snd
    lag : (r : R.O.ob) → M [ RU.concrete (upper r) , RL.φ ⟅ lower r ⟆ ]
    lag z = z .fst .snd

  -- δ moves the upper realization by T and ε the lower one by V.
  -- next joins the new endpoints and admitted checks its budget.
  -- square equates two ways to advance across the interface.
  -- natural says the new lags still agree when r changes by g.
  record AdvanceLag : Type ℓ where
    no-eta-equality
    field
      next : (r : R.O.ob) →
        M [ RU.concrete (T ⟅ upper r ⟆) , RL.φ ⟅ V ⟅ lower r ⟆ ⟆ ]
      admitted : ∀ r → realLag (next r)
      square : ∀ r → lag r M.⋆ F-hom RL.φ (ε ⟦ lower r ⟧) ≡
        RU.effect (δ ⟦ upper r ⟧) M.⋆ next r
      natural : ∀ {r r'} (g : R.O [ r , r' ]) →
        next r M.⋆ F-hom RL.φ (F-hom V (g .fst .snd)) ≡
        RU.effect (F-hom T (g .fst .fst)) M.⋆ next r'

  -- In order, the observation lag, the effect being translated,
  -- the realization lag and the lower advance in M.
  wrap : (o : O.O.ob) (r : R.O.ob) →
    M [ OU.φ ⟅ target o ⟆ , RU.concrete (upper r) ] →
    M [ OL.concrete (source o) , RL.φ ⟅ V ⟅ lower r ⟆ ⟆ ]
  wrap o r k = ((o .fst .snd M.⋆ k) M.⋆ lag r) M.⋆ F-hom RL.φ (ε ⟦ lower r ⟧)

  module _ (a : AdvanceLag) where
    open AdvanceLag a

    -- Shift a composite realization by moving both witnesses and
    -- replacing the old lag with next. The square for each r makes
    -- the two advances one transition of the composite.
    shift : Functor R.O R.O
    shift .F-ob r = ((T ⟅ upper r ⟆ , V ⟅ lower r ⟆) , next r) , admitted r
    shift .F-hom {r} {r'} g =
      (F-hom T (g .fst .fst) , F-hom V (g .fst .snd)) , natural {r} {r'} g
    shift .F-id = ΣPathP (ΣPathP (F-id T , F-id V) ,
      isProp→PathP (λ _ → M.isSetHom _ _) _ _)
    shift .F-seq f g = ΣPathP (ΣPathP (F-seq T _ _ , F-seq V _ _) ,
      isProp→PathP (λ _ → M.isSetHom _ _) _ _)

    advance : NatTrans (𝟙⟨ R.O ⟩) shift
    advance .N-ob r = (δ ⟦ upper r ⟧ , ε ⟦ lower r ⟧) , square r
    advance .N-hom g = ΣPathP (ΣPathP (N-hom δ _ , N-hom ε _) ,
      isProp→PathP (λ _ → M.isSetHom _ _) _ _)

  module _ (a : AdvanceLag) (unique : ∀ o r → isEquiv (wrap o r)) where
    open AdvanceLag a

    private
      -- factor inverts the operation of surrounding k with extra work.
      -- It does not invert any of the individual transitions in M.
      factor : ∀ o r → M [ OL.concrete (source o) , RL.φ ⟅ V ⟅ lower r ⟆ ⟆ ] →
        M [ OU.φ ⟅ target o ⟆ , RU.concrete (upper r) ]
      factor o r = invEq (wrap o r , unique o r)

      -- lo interprets f all the way to the advanced lower destination.
      -- Recover the part between the endpoints that hi expects.
      middle : ∀ o r → C [ O.φ ⟅ o ⟆ , R.concrete r ] →
        M [ OU.φ ⟅ target o ⟆ , RU.concrete (upper r) ]
      middle o r f = factor o r (interpretTransition lo (source o) (lower r) f)

      -- Uniqueness forces the recovered effect to be natural at both ends.
      pre : ∀ {o o'} (g : O.O [ o , o' ]) r f →
        middle o r (F-hom O.φ {o} {o'} g ⋆⟨ C ⟩ f) ≡
        F-hom OU.φ (g .fst .snd) M.⋆ middle o' r f
      pre {o} {o'} g r f =
        let u = F-hom OU.φ (g .fst .snd)
            v = OL.effect (g .fst .fst)
            k = middle o' r f
            s = o .fst .snd
            t = lag r
            e = F-hom RL.φ (ε ⟦ lower r ⟧)
            eq = sym (M.⋆Assoc s u k) ∙ cong (M._⋆ k) (g .snd) ∙
              M.⋆Assoc v _ _
            path = cong (M._⋆ e) (cong (M._⋆ t) eq ∙ M.⋆Assoc v _ t)
              ∙ M.⋆Assoc v _ e
              ∙ cong (v M.⋆_) (secEq (wrap o' r , unique o' r)
                (interpretTransition lo (source o') (lower r) f))
        in cong (factor o r)
             (lo .up .before (g .fst .fst) (lower r) f ∙ sym path)
           ∙ retEq (wrap o r , unique o r) (u M.⋆ k)

      -- Moving the destination changes the lower advance from e to e′.
      -- nat moves the lower change v past e′, turning v into w. The
      -- lag square then lets us recognize the same wrapped transition.
      post : ∀ o {r r'} (g : R.O [ r , r' ]) f →
        middle o r' (f ⋆⟨ C ⟩ R.effect {r} {r'} g) ≡
        middle o r f M.⋆ RU.effect (g .fst .fst)
      post o {r} {r'} g f =
        let u = RU.effect (g .fst .fst)
            v = F-hom RL.φ (g .fst .snd)
            w = F-hom RL.φ (F-hom V (g .fst .snd))
            k = middle o r f
            s = o .fst .snd
            e = F-hom RL.φ (ε ⟦ lower r ⟧)
            e' = F-hom RL.φ (ε ⟦ lower r' ⟧)
            nat = sym (F-seq RL.φ _ _) ∙ cong (F-hom RL.φ)
              (N-hom ε (g .fst .snd)) ∙ F-seq RL.φ _ _
            eq = cong (M._⋆ lag r') (sym (M.⋆Assoc s k u)) ∙
              M.⋆Assoc _ u _ ∙ cong ((s M.⋆ k) M.⋆_) (sym (g .snd)) ∙
              sym (M.⋆Assoc _ _ v)
            path = cong (M._⋆ e') eq ∙ M.⋆Assoc _ v e' ∙
              cong (((s M.⋆ k) M.⋆ lag r) M.⋆_) nat ∙
              sym (M.⋆Assoc _ e w) ∙ cong (M._⋆ w)
                (secEq (wrap o r , unique o r)
                  (interpretTransition lo (source o) (lower r) f))
        in cong (factor o r')
             (lo .up .after (source o) (g .fst .snd) f ∙ sym path)
           ∙ retEq (wrap o r' , unique o r') (k M.⋆ u)

    adjunctionCompose :
      AdjunctionUpToSimple B.composite P S (shift a) (advance a)
    adjunctionCompose .down = B.realization (hi .down) (lo .down)
    adjunctionCompose .up .takeHome o r f =
      interpretTransition hi (target o) (upper r) (middle o r f)
    adjunctionCompose .up .before {o} {o'} g r f =
      cong (interpretTransition hi (target o) (upper r))
        (pre {o} {o'} g r f) ∙
      hi .up .before (g .fst .snd) (upper r) (middle o' r f)
    adjunctionCompose .up .after o {r} {r'} g f =
      cong (interpretTransition hi (target o) (upper r'))
        (post o {r} {r'} g f) ∙
      hi .up .after (target o) (g .fst .fst) (middle o r f)
    adjunctionCompose .abstractSimple r = hi .abstractSimple (upper r)
    adjunctionCompose .concreteSimple r = lo .concreteSimple (lower r)
    -- Starting in A, the lower round trip yields wrap o r k. Factoring
    -- recovers k, leaving just the upper round trip to account for.
    adjunctionCompose .abstractRoundtripRecovery o r h =
      let k = hi .down .takeHome (target o) (upper r) h
      in cong (interpretTransition hi (target o) (upper r))
           (cong (factor o r) (lo .abstractRoundtripRecovery (source o) (lower r)
             ((o .fst .snd M.⋆ k) M.⋆ lag r)) ∙
            retEq (wrap o r , unique o r) k) ∙
         hi .abstractRoundtripRecovery (target o) (upper r) h
    -- Starting in C, the upper round trip appends d. The square
    -- exchanges d followed by next r for the old lag followed by e.
    -- This restores the whole lower interpretation for its round trip.
    adjunctionCompose .concreteRoundtripRecovery o r f =
      let k = middle o r f
          s = o .fst .snd
          d = RU.effect (δ ⟦ upper r ⟧)
          e = F-hom RL.φ (ε ⟦ lower r ⟧)
      in cong (lo .down .takeHome (source o) (V ⟅ lower r ⟆))
           (cong (M._⋆ next r)
             (cong (s M.⋆_) (hi .concreteRoundtripRecovery (target o) (upper r) k)
              ∙ sym (M.⋆Assoc s k d)) ∙
            M.⋆Assoc _ d _ ∙ cong ((s M.⋆ k) M.⋆_) (sym (square r)) ∙
            sym (M.⋆Assoc _ _ e) ∙ secEq (wrap o r , unique o r)
              (interpretTransition lo (source o) (lower r) f)) ∙
         lo .concreteRoundtripRecovery (source o) (lower r) f
