{-
  Suppose observation and realization each compute one answer for
  every input and respect sequential composition. If translating a
  transition across and back recovers it exactly, the two translation
  procedures give an ordinary adjunction. We also derive what happens
  when the round trip adds a prescribed advance.

  Experimental. The computational motivation remains insufficient.
  Open question. Under what additional hypotheses would the two functors
  induce a bisimulation between the computations?

  Resuming a debugger and immediately stopping it may set a flag.
  Both ways of accounting for the switch must then include the same
  flag update, even though we asked for no work.

  This is a useful special case, but a narrow one. A debugger may
  need to reach a safe point before it can observe anything. A loader
  may need to reuse whichever representation is already in memory.
  Here O must read every concrete state c, and R must choose a
  representation of each abstract state a from a alone.

  The graph of a functor uses the input itself as the witness.
  The adjunction O ⊣ R pairs transitions O c → a with transitions
  c → R a, consistently as c and a vary. Conversely, when both tests
  admit identities, such an adjunction supplies the exact round trips.
  With an advance δ, the triangle laws below end at δ and R δ.

  The concrete leg of observation is the identity. If we also
  require R to be fully faithful, the exact adjunction O ⊣ R is a
  reflection. Every c can then advance to R (O c), and every
  transition from c to any R a factors uniquely through that
  advance. Even two encodings of the same value that cannot be
  converted into one another can defeat this requirement.
-}
module Towers.Experiments.Adjunction.Functors where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Adjoint using (module NaturalBijection)
import Cubical.Categories.Span.Base as S
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.Excursion
open import Towers.Test
open import Towers.Experiments.Adjunction.RoundtripRecovery

open SkewImplementation
open Excursion
open NaturalBijection

module _ {ℓ} {A C : Computation {ℓ}}
         (O : Functor C A) (R : Functor A C) where

  -- A state itself serves as the witness. The other endpoint is
  -- obtained by applying O on the way up and R on the way down.
  fromFunctors : SkewImplementation A C
  fromFunctors .observe = S.span C (𝟙⟨ C ⟩) O
  fromFunctors .realize = S.span A (𝟙⟨ A ⟩) R

  -- What happens if we switch levels and immediately switch back?
  -- For functors, applying takeHome to an identity gives a transition
  -- from the starting state to the state reached on return.
  --
  -- Why do immediate switches tell us about arbitrary work here?
  -- After observing c, first realize O c without doing any abstract
  -- work. We can then realize any h starting at O c by applying R.
  -- The after law says this gives exactly the same concrete transition
  -- as realizing h in one go. An arbitrary span need not even let
  -- us realize O c. A bound on spot trips alone gives no such rule.
  --
  -- An excursion through A gives η : Id_C ⇒ RO. An excursion through
  -- C gives θ : Id_A ⇒ OR. By Yoneda each determines its excursion:
  -- send h : O c → a to η c ⋆ R h, and f : R a → c to θ a ⋆ O f.
  -- This is Grandis's future homotopy equivalence (Grandis2005, §2.1,
  -- Grandis2009, §3.3.1). His future equivalence also requires
  -- Oη = θO and ηR = Rθ. The two excursions alone impose neither.
  --
  -- The adjunction below pairs the first excursion with an
  -- interpretation instead. Its ε goes from OR to T.
  open AdjunctionUpToSimple

  module _ (P : Test A) (S : Test C) where
    ExactFunctorAdjunction : Type ℓ
    ExactFunctorAdjunction =
      AdjunctionUpToSimple fromFunctors P S (𝟙⟨ A ⟩) (idTrans (𝟙⟨ A ⟩))

    -- exactRoundtripIso supplies the inverse translations. Moving the
    -- destination or the start gives the two required naturality laws.
    recoverAdjunction : ExactFunctorAdjunction → O ⊣ R
    recoverAdjunction e ._⊣_.adjIso = exactRoundtripIso fromFunctors e _ _
    recoverAdjunction e ._⊣_.adjNatInD f k = e .down .after _ k f
    recoverAdjunction e ._⊣_.adjNatInC g h = e .up .before h _ g

    module _ (idsA : ∀ {a} → P (Category.id A {a}))
             (idsC : ∀ {c} → S (Category.id C {c})) (adj : O ⊣ R) where
      open _⊣_ adj

      -- ♭ translates down and ♯ translates up. The inverse laws of the
      -- bijection give the round trips after we append identity steps.
      functorAdjunction : ExactFunctorAdjunction
      functorAdjunction .down .takeHome c a f = f ♭
      functorAdjunction .down .before h a f = sym (adjNatInC' f h)
      functorAdjunction .down .after c k f = adjNatInD f k
      functorAdjunction .up .takeHome c a g = g ♯
      functorAdjunction .up .before h a g = adjNatInC g h
      functorAdjunction .up .after c k g = sym (adjNatInD' g k)
      functorAdjunction .abstractSimple a = idsA
      functorAdjunction .concreteSimple a =
        subst S (sym (Functor.F-id R)) idsC
      functorAdjunction .abstractRoundtripRecovery c a h =
        Iso.ret adjIso h ∙ sym (Category.⋆IdR A h)
      functorAdjunction .concreteRoundtripRecovery c a f =
        Iso.sec adjIso f ∙ sym (Category.⋆IdR C f) ∙
        cong (λ g → f ⋆⟨ C ⟩ g) (sym (Functor.F-id R))

  -- The ordinary triangles now end at the specified advance. Both
  -- paths go forward. In particular ε a can land after a.
  module FunctorLaws {P : Test A} {S : Test C} {T : Functor A A}
      {δ : NatTrans (𝟙⟨ A ⟩) T} (e : AdjunctionUpToSimple fromFunctors P S T δ) where
    open NatTrans
    private
      module A = Category A
      module C = Category C
      D = e .down
      U = e .up

    -- Realize the identity at the observed state O c. For a machine
    -- transition f, the two source routes both reduce to O f.
    η : NatTrans (𝟙⟨ C ⟩) (R ∘F O)
    η .N-ob c = D .takeHome c (O ⟅ c ⟆) A.id
    η .N-hom {x} {y} f =
      commute D {x} {y} {O ⟅ x ⟆} {O ⟅ y ⟆}
        f (Functor.F-hom O f) A.id A.id
        (A.⋆IdR _ ∙ sym (A.⋆IdL _))

    -- Interpret the identity at R a. Here both machine routes reduce
    -- to R f, and the resulting source transition ends at T a.
    ε : NatTrans (O ∘F R) T
    ε .N-ob a = U .takeHome (R ⟅ a ⟆) a C.id
    ε .N-hom {x} {y} f =
      commute U {R ⟅ x ⟆} {R ⟅ y ⟆} {x} {y}
        (Functor.F-hom R f) f C.id C.id
        (C.⋆IdR _ ∙ sym (C.⋆IdL _))

    -- Observe the concrete return η at c, then follow ε. The result
    -- must be the prescribed advance at the observed state O c.
    observeTriangle : ∀ c →
      Functor.F-hom O (η ⟦ c ⟧) A.⋆ ε ⟦ O ⟅ c ⟆ ⟧ ≡ δ ⟦ O ⟅ c ⟆ ⟧
    observeTriangle c =
      sym (U .before (η ⟦ c ⟧) (O ⟅ c ⟆) C.id) ∙
      cong (U .takeHome c (O ⟅ c ⟆)) (C.⋆IdR _) ∙
      e .abstractRoundtripRecovery c (O ⟅ c ⟆) A.id ∙ A.⋆IdL _

    -- Start instead at R a. Follow η there by the realization of ε.
    -- This must implement exactly the advance at a.
    realizeTriangle : ∀ a →
      η ⟦ R ⟅ a ⟆ ⟧ C.⋆ Functor.F-hom R (ε ⟦ a ⟧)
        ≡ Functor.F-hom R (δ ⟦ a ⟧)
    realizeTriangle a =
      sym (D .after (R ⟅ a ⟆) (ε ⟦ a ⟧) A.id) ∙
      cong (D .takeHome (R ⟅ a ⟆) (T ⟅ a ⟆)) (A.⋆IdL _) ∙
      e .concreteRoundtripRecovery (R ⟅ a ⟆) a C.id ∙ C.⋆IdL _
