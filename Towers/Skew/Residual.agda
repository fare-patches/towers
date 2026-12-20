{-
  What if the concrete computation has already advanced before we
  ask it to take a particular transition? We can still honor the
  request if we can continue from here and obtain the same composite transition
  as the request followed by an allowed extra transition.

  Suppose we asked to copy ten bytes and three have already been
  copied. Copying the remaining seven suffices. If the first three
  went to the wrong output stream, there may be no way to catch up.

  The remaining work is a residual. We require a commuting square
  for this particular request. Given one, we can append the recovery
  needed for observation to both sides without undoing any work.
-}
module Towers.Skew.Residual where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Trips

open SkewImplementation

module _ {ℓ} (C : Computation {ℓ}) where
  private module C = Category C

  -- From a we have taken p to x, but the request f leads to b.
  -- Choose a common destination y, the work g still needed from x,
  -- and the allowed overshoot q from b. Q tests q. The equality checks
  -- the effects as well as the common endpoint.
  Residual : Test C → ∀ {a x b} → C [ a , x ] → C [ a , b ] → Type ℓ
  Residual Q {a} {x} {b} p f =
    Σ[ y ∈ C.ob ] Σ[ g ∈ C [ x , y ] ] Σ[ q ∈ C [ b , y ] ]
      Q q × (p C.⋆ g ≡ f C.⋆ q)

  residualId : (Q : Test C) → (∀ {b} → Q (C.id {b})) →
    ∀ {a b} (f : C [ a , b ]) → Residual Q C.id f
  residualId Q ids f = _ , f , C.id , ids , C.⋆IdL f ∙ sym (C.⋆IdR f)

-- For an abstract transition use the same square with the spans exchanged.
module _ {ℓ} {Home Away : Computation {ℓ}} (I : SkewImplementation Home Away) where
  private
    open SkewView I
    module Away = Category Away

  -- r is available where p ended. Translate g from there, appending k.
  -- The answer covers g ⋆ k. From the requested endpoint the
  -- extra work is q ⋆ k, so join must combine the Q and S budgets.
  continueAfterLag : {rel : TransitionCorrespondence I} {Q S T : Test Away} →
    ComposableTests {C = Away} Q S T → Returnability I rel S →
    (r : Going.ob) {a b : Away.ob} (p : Away [ a , Going.awayState r ]) (f : Away [ a , b ]) →
    Residual Away Q p f →
    Σ[ o ∈ Coming.ob ] Σ[ g ∈ Away [ Going.awayState r , Coming.awayState o ] ]
    Σ[ q ∈ Away [ b , Coming.awayState o ] ] T q × (p Away.⋆ g ≡ f Away.⋆ q) ×
    (Σ[ h ∈ Home [ Going.homeState r , Coming.homeState o ] ] rel r o h g)
  continueAfterLag join report r p f (_ , g , q , sq , e) with report r g
  ... | o , k , sk , h , match =
    o , g Away.⋆ k , q Away.⋆ k , join q k sq sk ,
    (sym (Away.⋆Assoc p g k) ∙ cong (Away._⋆ k) e ∙ Away.⋆Assoc f q k) , h , match
