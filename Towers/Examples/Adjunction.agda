{-
  For graph spans the direction of the ordinary adjunction follows
  from execution. A request O c → a transposes to a transition c → R a.
  The induced translation recovers R, including its action on effects.
-}
module Towers.Examples.Adjunction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Adjoint using (module NaturalBijection)
import Cubical.Categories.Span.Base as S
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.RoundTrip
open import Towers.Skew.Execution

open SkewImplementation
open Execution
open RoundTrip
open Triangles
open NaturalBijection
open CommaAdjunction

module _ {ℓ} {A C : Computation {ℓ}}
         (O : Functor C A) (R : Functor A C) (adj : O ⊣ R) where
  open _⊣_ adj
  module C = Category C
  module A = Category A

  graphs : SkewImplementation A C
  graphs .observe = S.span C (𝟙⟨ C ⟩) O
  graphs .realize = S.span A (𝟙⟨ A ⟩) R

  execute : Execution graphs
  execute .run c a f = f ♭
  execute .before h a f = sym (adjNatInC' f h)
  execute .after c k f = adjNatInD f k

  trip : (a : A.ob) → RoundTrip graphs a
  trip a .start = a
  trip a .finish = R ⟅ a ⟆
  trip a .prefix = A.id
  trip a .delay = C.id
  trip a .suffix = (C.id {R ⟅ a ⟆}) ♯

  laws : (a : A.ob) → Triangles graphs execute (trip a)
  laws a .realization r h = h , A.⋆IdL h , sym (
    C.⋆IdL _ ∙ adjNatInD (trip a .suffix) h ∙
    cong (C._⋆ Functor.F-hom R h) (Iso.sec adjIso C.id) ∙ C.⋆IdL _)
  laws a .observation o h = h ♭ ,
    (sym (adjNatInC C.id (h ♭)) ∙ cong _♯ (C.⋆IdR _) ∙ Iso.ret adjIso h) ,
    sym (C.⋆IdR _ ∙ cong _♭ (A.⋆IdR h))

  graphAdjunction : CommaAdjunction graphs
  graphAdjunction .unit = trip
  graphAdjunction .counit = execute
  graphAdjunction .triangles = laws

  translateGraph : ∀ {a b} (h : A [ a , b ]) →
    translate graphAdjunction h ≡ Functor.F-hom R h
  translateGraph {a} {b} h =
    cong (λ k → C.id ⋆⟨ C ⟩ execute .run (R ⟅ a ⟆) b (trip a .suffix A.⋆ k))
      (A.⋆IdR h) ∙ sym (laws a .realization b h .snd .snd)

  compilerGraph : compiler graphAdjunction
    (λ a → translateGraph (A.id {a}) ∙ R .Functor.F-id) ≡ R
  compilerGraph = Functor≡ (λ _ → refl) translateGraph
