{-
  Staggered observations compose by passing the actual middle effect
  to the upper layer. Its threshold can be inherited from higher layers.
-}
module Towers.Liveness.Staggered.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Bounds.Base using (module Bounds)
open import Towers.Runs.Base using (module Tree; module Runs)
open import Towers.Runs.Properties using (module Tower)
open import Towers.Liveness.Staggered.Base

module _ {ℓ} {A C : System {ℓ}} (I : Implementation A C) where
  open View I

  -- The old diagram is the special case with no initial lag.
  startAligned : (P : Test A) (Q : Test C) →
    StaggeredBoundedLiveness I P Q → Bounds.BoundedLiveness I P Q
  startAligned P Q live x f q with live x (Category.id C) f q
  ... | y , g , e , eq , pg = y , g , e , sym eq ∙ Category.⋆IdL C f , pg

  -- For ordinary length thresholds prepending the lag preserves the
  -- bound. No such closure is required to compose staggered witnesses.
  allowLag : (P : Test A) (Q : Test C) →
    (∀ {a b c} (d : C [ a , b ]) (f : C [ b , c ]) →
      Q f → Q (d ⋆⟨ C ⟩ f)) →
    Bounds.BoundedLiveness I P Q → StaggeredBoundedLiveness I P Q
  allowLag P Q extend live x d f q
    with live x (d ⋆⟨ C ⟩ f) (extend d f q)
  ... | y , g , e , eq , pg = y , g , e , sym eq , pg

  -- Enough new input eventually accumulates from any current state.
  staggeredBounded→live : (P : Test A) (Q S : Test C) →
    StaggeredBoundedLiveness I P Q →
    (∀ c (T : Tree.Nodes C c) → T (Category.id C) →
      Tree.Productive C c S T →
      Σ[ z ∈ Category.ob C ] Σ[ f ∈ C [ c , z ] ] T f × Q f) →
    StaggeredLiveness I P S
  staggeredBounded→live P Q S live enough ((x , c) , d) T root more
    with enough c T root more
  ... | z , f , tf , q with live x d f q
  ... | y , g , e , eq , pg = ((y , z) , e) , ((g , f) , eq) , tf , pg

  staggeredStep→live : (P : Test A) (Q : Test C) →
    StaggeredBoundedLiveness I P Q → StaggeredLiveness I P Q
  staggeredStep→live P Q live =
    staggeredBounded→live P Q Q live enough
    where
    enough : ∀ c (T : Tree.Nodes C c) → T (Category.id C) →
      Tree.Productive C c Q T →
      Σ[ z ∈ Category.ob C ] Σ[ f ∈ C [ c , z ] ] T f × Q f
    enough c T root more with more (Category.id C) root
    ... | z , f , q , t = z , f , subst T (Category.⋆IdL C f) t , q

  -- When starting aligned, prefix closure recovers the observation
  -- inside the returned position, even if its residual is nontrivial.
  startAlignedLive : (P : Test A) (Q : Test C) →
    StaggeredLiveness I P Q → Runs.Liveness I P Q
  startAlignedLive P Q live x T root more cut
    with live ((x , concrete x) , Category.id C) T root more
  ... | ((y , z) , e) , ((g , f) , eq) , tf , pg =
    y , g , cut (effect g) e
      (subst T (sym (Category.⋆IdL C f) ∙ eq) tf) , pg

module _ {ℓ} (C : System {ℓ}) (Q : Test C)
  (extend : ∀ {a b c} (d : C [ a , b ]) (f : C [ b , c ]) →
    Q f → Q (d ⋆⟨ C ⟩ f)) where

  staggeredBoundedId : StaggeredBoundedLiveness (idImpl C) Q Q
  staggeredBoundedId x d f q = _ , (d ⋆⟨ C ⟩ f) , Category.id C ,
    sym (Category.⋆IdR C _) , extend d f q

  staggeredLiveId : StaggeredLiveness (idImpl C) Q Q
  staggeredLiveId = staggeredStep→live (idImpl C) Q Q staggeredBoundedId

module _ {ℓ} {A M C : System {ℓ}}
         (U : Implementation A M) (L : Implementation M C)
         (P : Test A) (Q : Test M) (R : Test C) where
  private
    module VU = View U
    module VL = View L

  staggeredBoundedCompose :
    StaggeredBoundedLiveness U P Q → StaggeredBoundedLiveness L Q R →
    StaggeredBoundedLiveness (staggered U L) P R
  staggeredBoundedCompose hi lo ((x , y) , d) r f rf with lo y r f rf
  ... | z , g , s , eq , q with hi x d (Functor.F-hom VL.φ g) q
  ... | w , h , e , square , p =
    ((w , z) , e) , ((h , g) , square) , s , eq , p

  -- The run proof for exact boundaries applies to states that already
  -- include the lag. Reattach the middle residual at the matched target.
  staggeredLiveCompose :
    StaggeredLiveness U P Q → StaggeredLiveness L Q R →
    StaggeredLiveness (staggered U L) P R
  staggeredLiveCompose hi lo ((((x , y) , d) , c) , r) T root more
    with Tower.stronglyLiveCompose (staggered U (idImpl M))
      (staggered L (idImpl C)) P Q R hi lo
      ((((x , VL.φ ⟅ y ⟆) , d) , ((y , c) , r)) , refl) T root more
  ... | ((((w , m) , e) , ((z , b) , s)) , path) ,
        ((((h , u) , up) , ((g , f) , low)) , match) , tf , ph =
    let end = subst (λ a → Σ[ t ∈ M [ VU.concrete w , a .fst ] ]
                    (d ⋆⟨ M ⟩ a .snd) ≡ (VU.effect h ⋆⟨ M ⟩ t))
                    (λ i → path i , match i) (e , up)
    in ((((w , z) , end .fst) , b) , s)
       , ((((h , g) , end .snd) , f) , low) , tf , ph
