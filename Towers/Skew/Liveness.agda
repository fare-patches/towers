{-
  BoundedLiveness and UniformLiveness compose for skew
  implementations without any additional hypotheses.

  Suppose a hundred intermediate instructions suffice for
  one abstract instruction. If the lower layer eventually
  accomplishes those hundred instructions, the stack eventually
  accomplishes the abstract instruction. If a million concrete
  instructions suffice below, the stack inherits that bound.

  Without an upper bound, stackLiveness uses a stronger lower
  guarantee. The lower layer must supply progress from every
  bridge state reachable from a realization point. The stack
  promises progress from its realization points.
-}
module Towers.Skew.Liveness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Bridge
open import Towers.Liveness
open import Towers.Liveness.Composition using (withSlack; afterAdvance; composeAt)
open import Cubical.Categories.Span.Base using (composeSpan)
open import Cubical.Data.Nat using (ℕ)
open import Towers.Test using (Test)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Categories.Span.Cospan using (module CospanMaps)

open import Towers.Skew.Base using (SkewImplementation)
open import Towers.Skew.Composition using (module Stack)

open Progress using (isProgress; transˡ)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I

  -- Liveness promises one abstract accomplishment per departure.
  -- The resulting bridge state need not be a realization point,
  -- so we may be unable to invoke the same guarantee there.
  open FromPoints bridgeSpan realizeAt public

  -- reached selects the endpoint of a bridge run from a realization
  -- point. This endpoint can serve as a departure for liveness even
  -- when it cannot serve as a realization point.
  reached : (Σ[ r ∈ R.ob ] Σ[ y ∈ B.ob ] B.Hom[ realizeAt r , y ]) → B.ob
  reached (_ , y , _) = y

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M) where
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    open Stack U L up down
    open CospanMaps M using (companion; companionCompanion)

    module K = SkewImplementation stack

    -- The upper bound turns any lower accomplishment of Q into
    -- an accomplishment of P on the very same concrete prefix.
    applyBound : {P : Progress A ℓ} {Q : Progress M ℓ} →
      BoundedLiveness U P Q → (r : K.R.ob)
      (T : AcceptablePrefixes C (K.R.concreteState r)) →
      Accomplishment L.bridgeSpan (isProgress Q) (L.realizeAt (r .fst)) T →
      Accomplishment K.bridgeSpan (isProgress P) (K.realizeAt r) T
    -- Prefixing the intermediate run with the initial slack d preserves
    -- progress. Keep the unused suffix t in the final bridge state.
    applyBound {Q = Q} hi (s , r , d , _) T (v , g , tf , q)
      with hi r (d ⋆⟨ M ⟩ L.abstractTransition g) (transˡ Q d (L.abstractTransition g) q)
    ... | w , h , t , middle , p =
      (((w , v) , L.abstractState v) , companion t .snd) ,
      (((h , g) , cell .fst) , cell .snd) , tf , p
      where
      -- The factorization in M makes the two runs compatible
      -- with the initial slack d and the final slack t.
      cell = Iso.inv (companionCompanion d t (U.concreteTransition h) (L.abstractTransition g)) middle

  -- When concrete work R suffices for intermediate progress Q and
  -- Q suffices for abstract progress P, the stack guarantees P within R.
  stackBoundedLiveness :
    (P : Progress A ℓ) (Q : Progress M ℓ) (R : Progress C ℓ) →
    BoundedLiveness U P Q → BoundedLiveness L Q R →
    BoundedLiveness stack P R
  -- Take T to consist of prefixes of f. The lower layer supplies
  -- one such prefix and applyBound preserves its remaining slack.
  stackBoundedLiveness P Q R hi lo r f rf with lo (r .fst) f rf
  ... | v , g , e , eq , q with applyBound {P} {Q} hi r
    (λ {y} k → Σ[ s ∈ C [ y , _ ] ] f ≡ (k ⋆⟨ C ⟩ s)) (v , g , (e , eq) , q)
  ... | w , h , (s , p) , ph = w , h , s , p , ph

  -- For every requested amount of abstract progress, the stack
  -- supplies a sufficient amount of concrete work.
  stackUniformLiveness :
    (F : ℕ → Progress A ℓ) (G : ℕ → Progress M ℓ) (H : ℕ → Progress C ℓ) →
    UniformLiveness U F G → UniformLiveness L G H →
    UniformLiveness stack F H
  -- Ask the upper layer for the intermediate bound m, then the
  -- lower layer for the concrete bound k that suffices for m.
  stackUniformLiveness F G H hi lo n with hi n
  ... | m , u with lo m
  ... | k , l = k , stackBoundedLiveness (F n) (G m) (H k) u l

  -- If Q suffices for P, the stack eventually accomplishes P whenever
  -- the lower layer eventually accomplishes Q. No concrete bound is needed.
  stackBoundedOverLive :
    (P : Progress A ℓ) (Q : Progress M ℓ) (R : Progress C ℓ) →
    BoundedLiveness U P Q → Liveness L Q R → Liveness stack P R
  -- The one lower accomplishment already meets the upper threshold.
  stackBoundedOverLive P Q R hi lo r T root more =
    applyBound {P} {Q} hi r (PrefixOf C _ T) (lo (r .fst) T root more)

  -- If the lower layer eventually meets each intermediate bound,
  -- the stack is live for each abstract goal separately. The goals
  -- need not all be met by a single bridge run.
  stackUniformOverLive :
    (F : ℕ → Progress A ℓ) (G : ℕ → Progress M ℓ) (R : Progress C ℓ) →
    UniformLiveness U F G → ((m : ℕ) → Liveness L (G m) R) →
    (n : ℕ) → Liveness stack (F n) R
  -- Only the amount m selected for this particular n is needed.
  stackUniformOverLive F G R hi lo n with hi n
  ... | m , bound = stackBoundedOverLive (F n) (G m) R bound (lo m)

  -- With no bound above, liveness at reachable lower bridge states
  -- suffices for liveness from the stack's realization points.
  -- The result can serve as the upper premise of stackLiveness again.
  -- As a lower premise it suffices for stackBoundedOverLive.
  -- Using it below in stackLiveness requires the stronger guarantee.
  stackLiveness :
    (P : Progress A ℓ) (Q : Progress M ℓ) (R : Progress C ℓ) →
    Liveness U P Q → From.Liveness L.bridgeSpan (reached L) Q R →
    Liveness stack P R
  -- Invoke the upper layer once. Each request for more intermediate
  -- progress comes with the lower bridge run g from realization to y.
  stackLiveness P Q R hi lo (rL , rU , d , ok) T root more =
    finish (composeAt (withSlack U.bridgeSpan)
      (withSlack L.bridgeSpan) (isProgress P) (isProgress Q) (isProgress R)
      ((U.realizeAt rU , L.R.abstractState rL) , d) ((L.realizeAt rL , L.R.concreteState rL) , Category.id C)
      refl (afterAdvance U.bridgeSpan U.realizeAt P Q hi rU (L.R.abstractState rL) d)
      (λ { ((y , c) , e) ((g , _) , _) →
        afterAdvance L.bridgeSpan (reached L) Q R lo (rL , y , g) c e }) T root more)
    where
    -- An accomplishment on the two bridges with slack gives a run
    -- of the skew stack accounting for a prefix of the concrete work.
    finish : Accomplishment (composeSpan (withSlack U.bridgeSpan) (withSlack L.bridgeSpan)) (isProgress P)
      ((((U.realizeAt rU , L.R.abstractState rL) , d) ,
        ((L.realizeAt rL , L.R.concreteState rL) , Category.id C)) , refl) T →
      Accomplishment (SkewImplementation.bridgeSpan stack) (isProgress P)
        (SkewImplementation.realizeAt stack (rL , rU , d , ok)) (PrefixOf C _ T)
    finish (((((w , m) , e) , ((z , b) , s)) , path) ,
        ((((h , u) , upper) , ((g , f) , low)) , match) , tf , ph) =
      -- Transport the remaining intermediate work to the endpoint
      -- reached by the lower layer. That endpoint is our common future.
      let t , square = subst (λ a → Σ[ t ∈ M [ U.concreteState w , a .fst ] ]
            (d ⋆⟨ M ⟩ a .snd) ≡ (U.concreteTransition h ⋆⟨ M ⟩ t))
            (λ i → path i , match i) (e , upper)
          -- The square justifies pairing h and g in the stacked bridge.
          cell = Iso.inv (companionCompanion d t (U.concreteTransition h)
            (L.abstractTransition g)) square
      in (((w , z) , L.abstractState z) , companion t .snd) ,
         (((h , g) , cell .fst) , cell .snd) , (b , f , s , tf , sym (Category.⋆IdL C f) ∙ low) , ph
