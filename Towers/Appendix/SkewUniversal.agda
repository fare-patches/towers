{-
  To map a computation into the bridge of a skew stack, give its
  runs in each layer and choose how their common future advances.
  The two ways of reaching the new future must agree on each side.
  These are exactly the naturality equations for two transformations.

  The correspondence goes both ways, including the choice of future.
  We need no least common future in the intermediate computation M.
  The simplicity tests only enter when we ask where we can cross.
  See Examples.ForwardSimulation.Parity for a choice that lets a
  clock running in pairs of ticks answer a request for a single tick.
-}
module Towers.Appendix.SkewUniversal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Instances.Comma using (module Comma)
open import Cubical.Categories.Span.Cospan using (composeViaCospan)
open import Towers.Bridge

-- Skew.Composition uses this same bridge for every pair of tests.
module Into {ℓ} {A M C : Computation {ℓ}}
            (U : Bridge A M) (L : Bridge M C) (X : Computation {ℓ}) where
  private
    module U = Bridge U
    module L = Bridge L
    module K = Comma (U.concreteLeg ×F L.abstractLeg) (Δ M)
    module V = K.Universal X
    open NatTrans

  B = Bridge.B (composeViaCospan U L)

  Accounts : Type ℓ
  Accounts = Σ[ u ∈ Functor X U.B ] Σ[ l ∈ Functor X L.B ]
             Σ[ z ∈ Functor X M ]
             NatTrans (U.concreteLeg ∘F u) z × NatTrans (L.abstractLeg ∘F l) z

  -- The comma category asks for a single square in M × M.
  assemble : Accounts → Functor X B
  assemble (u , l , z , p , q) = V.pair ((u ,F l) , z , both)
    where
    both : NatTrans ((U.concreteLeg ×F L.abstractLeg) ∘F (u ,F l)) (Δ M ∘F z)
    both .N-ob x = p .N-ob x , q .N-ob x
    both .N-hom f = ≡-× (p .N-hom f) (q .N-hom f)

  -- Project the two squares back out, retaining the same future.
  project : Functor X B → Accounts
  project H = (Fst U.B L.B ∘F w) , (Snd U.B L.B ∘F w) , z , p , q
    where
    w = fst (V.cone H)
    z = fst (snd (V.cone H))
    both = snd (snd (V.cone H))
    p : NatTrans (U.concreteLeg ∘F (Fst U.B L.B ∘F w)) z
    p .N-ob x = fst (both .N-ob x)
    p .N-hom f = cong fst (both .N-hom f)
    q : NatTrans (L.abstractLeg ∘F (Snd U.B L.B ∘F w)) z
    q .N-ob x = snd (both .N-ob x)
    q .N-hom f = cong snd (both .N-hom f)

  -- The functor laws and the naturality proofs may be written
  -- differently after projection, but their components agree.
  universal : Iso (Functor X B) Accounts
  universal = iso project assemble recover (λ H → Functor≡ (λ _ → refl) (λ _ → refl))
    where
    recover : (a : Accounts) → project (assemble a) ≡ a
    recover a@(u , l , z , p , q) i =
      let u′ , l′ , z′ , p′ , q′ = project (assemble a)
          up : u′ ≡ u
          up = Functor≡ (λ _ → refl) (λ _ → refl)
          lo : l′ ≡ l
          lo = Functor≡ (λ _ → refl) (λ _ → refl)
          future : z′ ≡ z
          future = Functor≡ (λ _ → refl) (λ _ → refl)
      in up i , lo i , future i ,
         makeNatTransPathP {α = p′} {β = p} (cong (U.concreteLeg ∘F_) up) future refl i ,
         makeNatTransPathP {α = q′} {β = q} (cong (L.abstractLeg ∘F_) lo) future refl i

-- The correspondence is natural in X. We may select runs with H
-- before assembling their accounts or select them in the stack.
module Along {ℓ} {A M C X Y : Computation {ℓ}}
             (U : Bridge A M) (L : Bridge M C) (H : Functor Y X) where
  private
    module Source = Into U L X
    module Target = Into U L Y
    open NatTrans

  restrict : Source.Accounts → Target.Accounts
  restrict (u , l , z , p , q) =
    (u ∘F H) , (l ∘F H) , (z ∘F H) , onUpper , onLower
    where
    onUpper : NatTrans (Bridge.concreteLeg U ∘F (u ∘F H)) (z ∘F H)
    onUpper .N-ob y = p .N-ob (H ⟅ y ⟆)
    onUpper .N-hom f = p .N-hom (H ⟪ f ⟫)
    onLower : NatTrans (Bridge.abstractLeg L ∘F (l ∘F H)) (z ∘F H)
    onLower .N-ob y = q .N-ob (H ⟅ y ⟆)
    onLower .N-hom f = q .N-hom (H ⟪ f ⟫)

  natural : (a : Source.Accounts) →
    Target.assemble (restrict a) ≡ Source.assemble a ∘F H
  natural _ = Functor≡ (λ _ → refl) (λ _ → refl)
