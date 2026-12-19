{-
  For graph spans an ordinary adjunction O ⊣ R realizes transitions
  by transposing a morphism O c → a to a transition c → R a.
-}
module Towers.Skew.Graphs where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Adjoint using (module NaturalBijection)
import Cubical.Categories.Span.Base as S
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.Realization
open import Towers.Test
open import Towers.Skew.Transposition

open SkewImplementation
open TransitionRealization
open NaturalBijection

module _ {ℓ} {A C : Computation {ℓ}}
         (O : Functor C A) (R : Functor A C) where

  graphs : SkewImplementation A C
  graphs .observe = S.span C (𝟙⟨ C ⟩) O
  graphs .realize = S.span A (𝟙⟨ A ⟩) R

  open AdjunctionUpToSimple

  module _ (P : Test A) (S : Test C) where
    ExactGraphAdjunction : Type ℓ
    ExactGraphAdjunction =
      AdjunctionUpToSimple graphs P S (𝟙⟨ A ⟩) (idTrans (𝟙⟨ A ⟩))

    recoverAdjunction : ExactGraphAdjunction → O ⊣ R
    recoverAdjunction e ._⊣_.adjIso = exactTransposition graphs e _ _
    recoverAdjunction e ._⊣_.adjNatInD f k = e .down .after _ k f
    recoverAdjunction e ._⊣_.adjNatInC g h = e .up .before h _ g

    module _ (idsA : ∀ {a} → P (Category.id A {a}))
             (idsC : ∀ {c} → S (Category.id C {c})) (adj : O ⊣ R) where
      open _⊣_ adj

      graphAdjunction : ExactGraphAdjunction
      graphAdjunction .down .realizeTransition c a f = f ♭
      graphAdjunction .down .before h a f = sym (adjNatInC' f h)
      graphAdjunction .down .after c k f = adjNatInD f k
      graphAdjunction .up .realizeTransition c a g = g ♯
      graphAdjunction .up .before h a g = adjNatInC g h
      graphAdjunction .up .after c k g = sym (adjNatInD' g k)
      graphAdjunction .abstractSimple a = idsA
      graphAdjunction .concreteSimple a =
        subst S (sym (Functor.F-id R)) idsC
      graphAdjunction .abstractRoundTrip c a h =
        Iso.ret adjIso h ∙ sym (Category.⋆IdR A h)
      graphAdjunction .concreteRoundTrip c a f =
        Iso.sec adjIso f ∙ sym (Category.⋆IdR C f) ∙
        cong (λ g → f ⋆⟨ C ⟩ g) (sym (Functor.F-id R))

  -- The ordinary triangles now end at the specified advance. Both
  -- paths go forward. In particular ε a can land after a.
  module GraphLaws {P : Test A} {S : Test C} {T : Functor A A}
      {δ : NatTrans (𝟙⟨ A ⟩) T} (e : AdjunctionUpToSimple graphs P S T δ) where
    open NatTrans
    private
      module A = Category A
      module C = Category C
      D = e .down
      U = e .up

    η : NatTrans (𝟙⟨ C ⟩) (R ∘F O)
    η .N-ob c = D .realizeTransition c (O ⟅ c ⟆) A.id
    η .N-hom {x} {y} f =
      sym (D .before f (O ⟅ y ⟆) A.id) ∙
      cong (D .realizeTransition x (O ⟅ y ⟆))
        (A.⋆IdR _ ∙ sym (A.⋆IdL _)) ∙
      D .after x (Functor.F-hom O f) A.id

    ε : NatTrans (O ∘F R) T
    ε .N-ob a = U .realizeTransition (R ⟅ a ⟆) a C.id
    ε .N-hom {x} {y} f =
      sym (U .before (Functor.F-hom R f) y C.id) ∙
      cong (U .realizeTransition (R ⟅ x ⟆) y)
        (C.⋆IdR _ ∙ sym (C.⋆IdL _)) ∙
      U .after (R ⟅ x ⟆) f C.id

    observeTriangle : ∀ c →
      Functor.F-hom O (η ⟦ c ⟧) A.⋆ ε ⟦ O ⟅ c ⟆ ⟧ ≡ δ ⟦ O ⟅ c ⟆ ⟧
    observeTriangle c =
      sym (U .before (η ⟦ c ⟧) (O ⟅ c ⟆) C.id) ∙
      cong (U .realizeTransition c (O ⟅ c ⟆)) (C.⋆IdR _) ∙
      e .abstractRoundTrip c (O ⟅ c ⟆) A.id ∙ A.⋆IdL _

    realizeTriangle : ∀ a →
      η ⟦ R ⟅ a ⟆ ⟧ C.⋆ Functor.F-hom R (ε ⟦ a ⟧)
        ≡ Functor.F-hom R (δ ⟦ a ⟧)
    realizeTriangle a =
      sym (D .after (R ⟅ a ⟆) (ε ⟦ a ⟧) A.id) ∙
      cong (D .realizeTransition (R ⟅ a ⟆) (T ⟅ a ⟆)) (A.⋆IdL _) ∙
      e .concreteRoundTrip (R ⟅ a ⟆) a C.id ∙ C.⋆IdL _
