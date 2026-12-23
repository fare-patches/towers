{-
  A concrete run alone may leave the upper computation ambiguous.
  Keep the lower bridge run and the way both layers advance to
  their common future. If the upper concrete leg is a full embedding,
  we can reconstruct the entire composite run from this record.

  The record works even between crossings. It includes the motion
  of the common future and both commuting squares. No uniqueness of
  slack or interpretation hypothesis on the lower layer is needed.
-}
module Towers.Appendix.RetainingSlack where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding using (isEmbedding; ×Monotone↪)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span.Base as S
open import Towers.Bridge
import Towers.Straight.Interpretability as Straight
open import Cubical.Categories.Span.Cospan using (composeViaCospan)
open import Cubical.Foundations.HLevels using (isSet×)
open Functor

private
  -- Carry extra data along an embedding without changing it.
  keep : ∀ {ℓ} {X Y : Type ℓ} (f : X → Y) (D : Y → Type ℓ) →
    isEmbedding f →
    isEmbedding {B = Σ Y D} (λ (x : Σ X (λ x → D (f x))) → (f (x .fst) , x .snd))
  keep f D emb x y =
    (invEquiv ΣPath≃PathΣ ∙ₑ
     Σ-cong-equiv-fst {B = λ p → PathP (λ i → D (p i)) (x .snd) (y .snd)}
       (cong f , emb (x .fst) (y .fst)) ∙ₑ ΣPath≃PathΣ) .snd

module _ {ℓ} {A M C : Computation {ℓ}} (U : Bridge A M) (L : Bridge M C) where
  private
    module U = Bridge U
    module L = Bridge L
    module K = Bridge (composeViaCospan U L)

  -- Replace the upper bridge state by its intermediate image.
  -- The type of the record depends only on the lower bridge.
  Context = Bridge.B (composeViaCospan (S.idSpan M) L)

  -- Project just the upper run, retaining the entire reconciliation.
  retain : Functor K.B Context
  retain .F-ob (((u , l) , z) , p) = ((U.concreteState u , l) , z) , p
  retain .F-hom (((f , g) , h) , sq) = ((U.concreteTransition f , g) , h) , sq
  retain .F-id = ΣPathP (ΣPathP (ΣPathP (U.concreteLeg .F-id , refl) , refl) ,
    isProp→PathP (λ _ → isSet× (Category.isSetHom M) (Category.isSetHom M) _ _) _ _)
  retain .F-seq (((f , _) , _) , _) (((g , _) , _) , _) =
    ΣPathP (ΣPathP (ΣPathP (U.concreteLeg .F-seq f g , refl) , refl) ,
      isProp→PathP (λ _ → isSet× (Category.isSetHom M) (Category.isSetHom M) _ _) _ _)

  -- Give this richer concrete computation the original abstract meaning.
  recorded : Bridge A Context
  recorded = S.span K.B K.abstractLeg retain

  -- Given both endpoints we need only recover the upper transition.
  faithfulRecord : isFullyFaithful U.concreteLeg → isFullyFaithful retain
  -- The common future's advance and its squares depend on f only
  -- through the intermediate transition it implements.
  faithfulRecord liftU (((u , l) , z) , p) (((v , k) , w) , q) =
    Σ-cong-equiv-fst
      {B = λ t → (((p .fst ⋆⟨ M ⟩ t .snd) , (p .snd ⋆⟨ M ⟩ t .snd)) ≡
        (((t .fst .fst) ⋆⟨ M ⟩ q .fst) , (L.abstractTransition (t .fst .snd) ⋆⟨ M ⟩ q .snd)))}
      (≃-× (≃-× (_ , liftU u v) (idEquiv (L.B [ l , k ]))) (idEquiv (M [ z , w ]))) .snd

  -- With unique upper representatives, the record also fixes the endpoints.
  strongRecord : Straight.StrongInterpretability U → Straight.StrongInterpretability recorded
  -- Keep the lower state, common future and advances along the embedding.
  strongRecord (emb , ff) =
    let pair = ×Monotone↪ (U.concreteState , emb) ((λ x → x) , λ _ _ → idEquiv _ .snd)
        states = ×Monotone↪ pair ((λ x → x) , λ _ _ → idEquiv _ .snd)
        arcs = λ (s : (Category.ob M × L.B.ob) × Category.ob M) →
          M [ s .fst .fst , s .snd ] × M [ L.abstractState (s .fst .snd) , s .snd ]
    in keep _ arcs (states .snd) , faithfulRecord ff
