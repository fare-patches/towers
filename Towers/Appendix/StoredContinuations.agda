{-
  A skew implementation can keep both continuations in its bridge.
  When we observe, the bridge records how the concrete computation
  would reach an observation point. When we realize, it records how
  the abstract computation would reach a realization point.

  Adding an identity layer at each end makes both original
  computations intermediate. The new crossing points thus
  internalize even the two outermost simplicity tests. The caller
  can now observe or realize where it stopped (noSlack). The next
  roundtrip must account for the work we recorded (Examples.Residual).

  We can recover each original guarantee if the opposite crossing
  allows an empty continuation.
-}
module Towers.Appendix.StoredContinuations where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (idSpan)
open import Towers.Bridge using (Computation)
open import Towers.Test using (Test; noSlack)
import Towers.Skew.Base as K
open import Towers.Skew.Composition using (module Stack)
open import Towers.Straight.AsSkew using (fromStraight)
open import Towers.Straight.Return using (returnabilityId)

module Store {ℓ} {A C : Computation {ℓ}} (I : K.SkewImplementation A C)
    (P : Test A) (S : Test C) where
  private
    module Top = Stack (fromStraight (idSpan A)) I (noSlack A) P
    module Both = Stack Top.stack (fromStraight (idSpan C)) S (noSlack C)

  -- The outer endpoints name where the caller stopped. The crossing
  -- points retain the plan for reaching the original interface.
  stored = Both.stack

  -- Observation consumes no further concrete slack at the outer interface.
  storeObservation : K.Observability I S → K.Observability stored (noSlack C)
  -- The lower identity records the request. The original observer
  -- chooses the continuation that the stack stores at its endpoint.
  storeObservation obs = Both.observabilityCompose {noSlack C}
    (Top.observabilityCompose {S} (returnabilityId A (noSlack A) (refl , refl)) obs)
    (returnabilityId C (noSlack C) (refl , refl))

  -- Realization similarly stores the remaining abstract work.
  storeRealization : K.Realizability I P → K.Realizability stored (noSlack A)
  -- This time the upper identity accepts the request exactly.
  storeRealization run = Both.realizabilityCompose {noSlack A}
    (Top.realizabilityCompose {noSlack A} (returnabilityId A (noSlack A) (refl , refl)) run)
    (returnabilityId C (noSlack C) (refl , refl))

  private
    module I = K.SkewImplementation I

    -- The outer layer returned after an empty advance e. Move the
    -- stored continuation k back to the actual end of the request f.
    unpack : (D : Computation {ℓ}) (T : Test D) {x y z w : Category.ob D}
      (f : D [ x , y ]) (e : D [ y , z ]) → noSlack D e →
      (k : D [ z , w ]) → T k → (g : D [ x , w ]) →
      ((f ⋆⟨ D ⟩ e) ⋆⟨ D ⟩ k) ≡ g →
      Σ[ d ∈ D [ y , w ] ] T d × (g ≡ f ⋆⟨ D ⟩ d)
    -- Transport the budget and equation together, then erase the identity.
    unpack D T f e (p , q) k sk g eq =
      let d , sd , r = transport (λ i → Σ[ t ∈ D [ p i , _ ] ]
            T t × (((f ⋆⟨ D ⟩ q i) ⋆⟨ D ⟩ t) ≡ g)) (k , sk , eq)
      in d , sd , sym r ∙ cong (λ h → h ⋆⟨ D ⟩ d) (Category.⋆IdR D f)

  -- If realization can start without an advance, the stored observer
  -- suffices to recover an observer with the original concrete budget.
  recoverObservation : (∀ {x} → P (Category.id A {x})) →
    K.Observability stored (noSlack C) → K.Observability I S
  -- The lower roundtrip equation accounts for the original concrete
  -- run followed by the stored continuation. Keep the inner bridge run.
  recoverObservation ids obs r f with obs
    (I.R.concreteState r , (r , I.R.abstractState r , Category.id A , ids) ,
      Category.id C , refl , refl) f
  ... | (_ , (o , _) , k , sk) , (((t@(((a , g) , _) , _) , h) , m) , sq) , e , se , eq =
    let p = Iso.fun (Both.abstractRoundtripViaConcrete (Category.id C) k t h) (m , sq)
    in o , g , unpack C S f e se k sk (I.concreteTransition g)
      (cong (λ v → v ⋆⟨ C ⟩ k) (sym eq ∙ sym (Category.⋆IdL C h)) ∙ p)

  -- Dually an empty observation advance lets us recover realizability.
  recoverRealization : (∀ {x} → S (Category.id C {x})) →
    K.Realizability stored (noSlack A) → K.Realizability I P
  -- Use the upper roundtrip equation to recover the abstract continuation.
  recoverRealization ids run o f with run
    (I.O.concreteState o , (o , I.O.abstractState o , Category.id A , refl , refl) ,
      Category.id C , ids) f
  ... | (_ , (r , _ , k , sk) , _) , ((((((h , g) , m) , sq) , _) , _) , _) , e , se , eq =
    let p = Iso.fun (Top.concreteRoundtripViaAbstract (Category.id A) k h g) (m , sq)
    in r , g , unpack A P f e se k sk (I.abstractTransition g)
      (cong (λ v → v ⋆⟨ A ⟩ k) (sym eq ∙ sym (Category.⋆IdL A h)) ∙ p)
