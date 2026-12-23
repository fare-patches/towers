{-
  To reconstruct a roundtrip from realization to observation,
  keep the two crossing points and the lower bridge run. If the
  upper layer satisfies FaithfulInterpretability, we can recover
  the entire roundtrip, even how the common future advanced.

  Between arbitrary bridge states we may need a longer log.
  Keep the lower bridge run, the upper run's intermediate projection
  and how both layers advance to their common future, including
  how that future itself advances. Straight.StrongInterpretability
  of the upper bridge then lets us recover the entire composite run.

  We can omit the intermediate projection if the final upper slack
  can be cancelled. See Examples.SkewInterpretability.LostEvent
  for a failure of cancellation. We never need the lower layer to
  interpret a concrete run. We kept its bridge run.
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

import Towers.Skew.Interpretability as Skew
open import Towers.Skew.Base using (SkewImplementation)
open import Towers.Skew.Composition using (module Stack)
open import Towers.Test using (Test)

module _ {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M)
         (L : SkewImplementation M C) (up down : Test M) where
  private
    module L = SkewImplementation L
    module K = SkewImplementation (Stack.stack U L up down)

    -- Expose the lower bridge itself as the concrete computation.
    logged : SkewImplementation M L.B
    logged .SkewImplementation.bridgeSpan = S.span L.B L.abstractLeg (𝟙⟨ L.B ⟩)
    logged .SkewImplementation.RealizationPoint = L.RealizationPoint
    logged .SkewImplementation.ObservationPoint = L.ObservationPoint
    logged .SkewImplementation.realizeAt = L.realizeAt
    logged .SkewImplementation.observeAt = L.observeAt

  -- For fixed crossing points the lower bridge run determines the
  -- composite roundtrip. The two slack transitions come with the points.
  recoverRoundtrip : Skew.FaithfulInterpretability U → (r : K.R.ob) (o : K.O.ob) →
    isEquiv (λ (g : K.B [ K.realizeAt r , K.observeAt o ]) → g .fst .fst .snd)
  -- Apply composition to the logged layer. Its concrete leg is the
  -- identity, so its interpretation just returns the supplied run.
  recoverRoundtrip hi = Skew.stackFaithfulInterpretability U logged up down hi
    (λ _ _ → idEquiv _ .snd)

open import Cubical.Categories.Morphism using (isMonic)
import Cubical.HITs.PropositionalTruncation as PT

module _ {ℓ} {M : Computation {ℓ}} where
  open Category M

  -- Given the initial upper slack p and the common future's advance h,
  -- recover the intermediate projection f from p ⋆ h ≡ f ⋆ q.
  -- The log must come from a run. Cancellation alone cannot make an
  -- arbitrary transition factor through the final upper slack q.
  recoverProjection : ∀ {a b z w} (p : Hom[ a , z ]) (h : Hom[ z , w ])
    (q : Hom[ b , w ]) → isMonic M q →
    PT.∥ Σ[ f ∈ Hom[ a , b ] ] p ⋆ h ≡ f ⋆ q ∥₁ →
    Σ[ f ∈ Hom[ a , b ] ] p ⋆ h ≡ f ⋆ q
  -- The square fixes f uniquely, so mere existence suffices.
  recoverProjection p h q cancel = PT.rec
    (λ { (f , e) (g , d) → Σ≡Prop (λ _ → isSetHom _ _) (cancel (sym e ∙ d)) })
    (λ x → x)
