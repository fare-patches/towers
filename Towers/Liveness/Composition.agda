{-
  A guarantee of one intermediate step can suffice for an abstract
  accomplishment that takes many such steps, provided the lower
  layer offers the same guarantee wherever its bridge run ends.

  Both straight and skew implementations use this composition
  theorem. We also show that liveness still accounts for progress
  since departure when the concrete computation has run ahead.
-}
module Towers.Liveness.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (compPathP-diagonal)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (idSpan; composeSpan)
open import Cubical.Categories.Span.Comma using (commaCompose)
open import Towers.Bridge
open import Towers.Test using (Test)
open import Towers.Liveness.Base
open import Towers.Liveness.Progress using (Progress)
open Progress using (isProgress; transˡ)

-- A state of withSlack pairs a bridge state with the concrete
-- advance beyond it. A run accounts for the old advance and fresh
-- concrete work by a bridge run followed by the remaining slack.
withSlack : ∀ {ℓ} {A C : Computation {ℓ}} → Bridge A C → Bridge A C
-- The identity span supplies the actual concrete state at each end.
withSlack {C = C} I = commaCompose I (idSpan C)

module _ {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
         {D : Type ℓ} (depart : D → Bridge.B.ob I)
         (P : Progress A ℓ) (Q : Progress C ℓ) where
  open Bridge I
  open Category C using (_⋆_; ⋆IdL; ⋆IdR; ⋆Assoc)

  -- Liveness from departure still accounts for abstract progress
  -- when the concrete computation has already advanced by d.
  afterAdvance : From.Liveness I depart P Q → (r : D) (c : Category.ob C)
    (d : C [ concreteState (depart r) , c ]) →
    StrongStepLivenessAt (withSlack I) (isProgress P) (isProgress Q) ((depart r , c) , d)
  -- Include d when forming prefixes. Any progress after d also
  -- counts as progress from departure.
  afterAdvance live r c d T root more = finish (live r Whole initial next)
    where
    -- x is the concrete state before the advance d to c.
    x = concreteState (depart r)

    -- The supplied prefixes f start at c. Whole also admits earlier
    -- prefixes k from x, including those ending partway through d.
    Whole : AcceptablePrefixes C x
    Whole {y} k =
      Σ[ z ∈ Category.ob C ] Σ[ f ∈ C [ c , z ] ] Σ[ e ∈ C [ y , z ] ]
        T f × (d ⋆ f ≡ k ⋆ e)

    -- At departure the entire advance d is still outstanding.
    initial : Whole (Category.id C)
    -- Take the empty prefix of T and leave d as the suffix.
    initial = c , Category.id C , d , root , ⋆IdR d ∙ sym (⋆IdL d)

    -- The prefixes of the whole run are productive.
    next : Productive C x (isProgress Q) Whole
    -- Include the outstanding e in the next progressing step.
    next k (z , f , e , tf , eq) with more f tf
    ... | w , h , q , th =
      w , e ⋆ h , transˡ Q e h q , w , f ⋆ h , Category.id C , th ,
      (sym (⋆Assoc d f h) ∙ cong (_⋆ h) eq ∙ ⋆Assoc k e h ∙ sym (⋆IdR _))

    -- An accomplishment on the whole run also accounts for a
    -- supplied prefix after d, with slack at its endpoint.
    finish : Accomplishment I (isProgress P) (depart r) (PrefixOf C x Whole) →
      Accomplishment (withSlack I) (isProgress P) ((depart r , c) , d) T
    -- Concatenate both pieces of slack after the accomplishment.
    finish (y , g , (_ , k , s , (z , f , e , tf , eq) , p) , pg) =
      ((y , z) , s ⋆ e) , ((g , f) ,
        eq ∙ cong (_⋆ e) p ∙ ⋆Assoc (concreteTransition g) s e) , tf , pg

module _ {ℓ} {A M C : Computation {ℓ}} (U : Bridge A M)
         (L : Bridge M C)
         (P : Test A) (Q : Test M) (R : Test C) where
  private
    module VU = Bridge U
    module VL = Bridge L

    -- A transition from the lower interpretation may start at a state
    -- only path-equal to the initial concrete state of the upper layer.
    module At (x : VU.B.ob) where
      -- Keep the upper run and its intermediate transition viewed
      -- from the lower starting state m. The path p relates the two starts.
      Result : ∀ {m} → VU.concreteState x ≡ m → AcceptablePrefixes M m → Type ℓ
      Result {m} p T =
        Σ[ u ∈ VU.B.ob ] Σ[ h ∈ VU.B.Hom[ x , u ] ]
        Σ[ v ∈ M [ m , VU.concreteState u ] ]
          PathP (λ i → M [ p i , VU.concreteState u ]) (VU.concreteTransition h) v ×
          T v × P (VU.abstractTransition h)

      -- An accomplishment already gives a result for identical starts.
      exact : (T : AcceptablePrefixes M (VU.concreteState x)) →
        Accomplishment U P x T → Result refl T
      -- Use the upper run's own concrete image as the intermediate run.
      exact T (u , h , t , ph) = u , h , VU.concreteTransition h , refl , t , ph

      -- The upper guarantee also applies when the lower layer gives
      -- an equal starting state m.
      strong : StrongStepLivenessAt U P Q x → ∀ {m} (p : VU.concreteState x ≡ m)
        (T : AcceptablePrefixes M m) → T (Category.id M) → Productive M _ Q T →
        Result p T
      -- Transport along the equality of starting states.
      strong hi = J (λ m p → (T : AcceptablePrefixes M m) → T (Category.id M) →
        Productive M _ Q T → Result p T)
        (λ T r n → exact T (hi T r n))

    -- From the concrete execution T, collect the intermediate prefixes
    -- the upper layer can use. Each retains the lower run that produced it.
    module IntermediatePrefixes (x : VL.B.ob)
      (T : AcceptablePrefixes C (VL.concreteState x))
      (root : T (Category.id C))
      (next : Productive C _ R T) where
      -- The lower layer's abstract leg projects into the intermediate computation.
      F = VL.abstractLeg

      -- Keep an intermediate run together with its endpoint so that
      -- changing the endpoint also transports the run.
      Arr = Σ[ m ∈ Category.ob M ] M [ F ⟅ x ⟆ , m ]

      -- Project a lower bridge run to the intermediate run seen above.
      image : (y : VL.B.ob) → VL.B.Hom[ x , y ] → Arr
      image y f = F ⟅ y ⟆ , Functor.F-hom F {x} {y} f

      -- An intermediate prefix carries the lower run that produced it.
      S : AcceptablePrefixes M (F ⟅ x ⟆)
      S {m} u = Σ[ y ∈ VL.B.ob ] Σ[ f ∈ VL.B.Hom[ x , y ] ]
        T (VL.concreteTransition f) × (image y f ≡ (m , u))

      -- The empty lower run projects to the empty run on both sides.
      start : S (Category.id M)
      -- Both legs preserve identities, so root certifies the concrete image.
      start = x , Category.id VL.B ,
        subst T (sym (Functor.F-id VL.concreteLeg {x})) root ,
         (λ i → _ , Functor.F-id F {x} i)

      -- After f, admit precisely the continuations that keep the
      -- whole concrete run in T.
      Tail : (y : VL.B.ob) → VL.B.Hom[ x , y ] →
        AcceptablePrefixes C (VL.concreteState y)
      Tail y f g = T (VL.concreteTransition f ⋆⟨ C ⟩ g)

      -- An acceptable run can be continued by the empty transition.
      here : ∀ y f → T (VL.concreteTransition f) → Tail y f (Category.id C)
      -- Appending the identity leaves the accepted transition unchanged.
      here y f = subst T (sym (Category.⋆IdR C (VL.concreteTransition f)))

      -- The continuations of an acceptable prefix remain productive.
      more : ∀ y f → Productive C _ R (Tail y f)
      -- Extend the whole run, then regroup the step with the continuation.
      more y f g t with next (VL.concreteTransition f ⋆⟨ C ⟩ g) t
      ... | z , h , rh , th = z , h , rh ,
        subst T (Category.⋆Assoc C (VL.concreteTransition f) g h) th

      -- The intermediate prefixes are productive whenever each
      -- remaining concrete execution supplies another Q-step.
      step : (∀ y f → T (VL.concreteTransition f) → Accomplishment L Q y (Tail y f)) →
        Productive M _ Q S
      -- Ask at the endpoint of f and append the resulting bridge run.
      step hit u (y , f , tf , eq) with hit y f tf
      ... | z , g , tg , qg = subst Extend eq
        (F ⟅ z ⟆ , Functor.F-hom F {y} {z} g , qg ,
          (z , (f ⋆⟨ VL.B ⟩ g) , subst T (sym (Functor.F-seq VL.concreteLeg f g)) tg ,
            (λ i → _ , Functor.F-seq F {x} {y} {z} f g i)))
        where
        -- An extension consists of a Q-step and the resulting prefix in S.
        Extend : Arr → Type ℓ
        Extend (m , v) = Σ[ n ∈ Category.ob M ] Σ[ w ∈ M [ m , n ] ]
          Q w × S (v ⋆⟨ M ⟩ w)

      -- An upper accomplishment on S gives a composite one on T.
      finish : ∀ u (p : VU.concreteState u ≡ F ⟅ x ⟆) → At.Result u p S →
        Accomplishment (composeSpan U L) P ((u , x) , p) T
      -- Membership in S supplies the matching lower bridge run.
      finish u p (w , h , v , e , (y , g , tg , eq) , ph) =
        ((w , y) , sym (cong fst eq)) ,
        ((h , g) , compPathP-diagonal (λ i j → M [ p i , eq (~ j) .fst ])
          e (λ i → eq (~ i) .snd)) ,
        tg , ph

  -- The composite accomplishes P on every infinite run of R-steps if the
  -- upper layer accomplishes P on Q-steps and the lower layer can
  -- supply another Q-step at every bridge state reachable from x.
  composeAt : (u : VU.B.ob) (x : VL.B.ob) (p : VU.concreteState u ≡ VL.abstractState x) →
    StrongStepLivenessAt U P Q u →
    ((y : VL.B.ob) → VL.B.Hom[ x , y ] → StrongStepLivenessAt L Q R y) →
    StrongStepLivenessAt (composeSpan U L) P R ((u , x) , p)
  -- Use the upper guarantee once. Each request for another lower
  -- step comes with the run from x to its new start y.
  composeAt u x p hi lo T root next =
    finish u p (At.strong u hi p S start
      (step λ y f tf → lo y f (Tail y f) (here y f tf) (more y f)))
    where open IntermediatePrefixes x T root next
