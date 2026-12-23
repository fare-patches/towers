{-
  Grouping consecutive instructions into a single transition can
  hide a safe point. We can recover the intervening boundaries
  when each progressing transition comes with a decomposition
  into a finite, nonempty sequence of atomic steps.

  Atomicity is relative to a chosen test. An instruction at one
  level may take several steps at the next level.
-}
module Towers.Liveness.Atomic where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; zero; suc; iter)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl; ≤-trans; ≤-sucℕ)
open import Cubical.Categories.Category
open import Towers.Bridge
open import Towers.Test using (Test)
open import Towers.Liveness.Progress using (Progress)
open import Towers.Liveness.Base
open import Towers.Liveness.Trace using (Trace)

open Progress using (isProgress; transˡ)

-- A progressing transition may group several atomic steps together.
-- A Block exposes the first step so Refine can emit it immediately.
-- It must be nonempty so that every old transition advances the index
-- in the refined trace. Count.Segment in Liveness.Measure builds a
-- prefix from the other end, starting with the empty execution.
module _ {ℓ} (C : Computation {ℓ}) (step : Test C) where
  data Block : ∀ {x y} → C [ x , y ] → Type ℓ where
    single : ∀ {x y} (f : C [ x , y ]) → step f → Block f
    first : ∀ {x y z} (f : C [ x , y ]) → step f → {g : C [ y , z ]} →
      Block g → Block (f ⋆⟨ C ⟩ g)

  Decomposes : Progress C ℓ → Type ℓ
  Decomposes Q = ∀ {x y} (f : C [ x , y ]) → isProgress Q f → Block f

  splitBlock : ∀ {x z} {f : C [ x , z ]} → Block f →
      Σ[ y ∈ Category.ob C ] Σ[ g ∈ C [ x , y ] ] Σ[ e ∈ C [ y , z ] ]
        step g × (f ≡ g ⋆⟨ C ⟩ e)
  splitBlock (single f p) = _ , f , Category.id C , p , sym (Category.⋆IdR C f)
  splitBlock (first f p {g} _) = _ , f , g , p , refl

module AtomicFrom {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
         {D : Type ℓ} (depart : D → Bridge.B.ob I) where
  open Bridge I
  open From I depart

  -- To expose the next atomic boundary, append fresh progress to
  -- the outstanding work. Split off one step and retain the suffix.
  -- An abstract accomplishment at that boundary is also an answer
  -- for the original run, with the suffix as concrete slack.
  strong→live : (P : Progress A ℓ) (Q : Progress C ℓ) (step : Test C) →
    Decomposes C step Q → StrongLiveness P step → Liveness P Q
  strong→live P Q step decompose strong ((r , c) , d) T root more =
    finish (strong r Prefix initial next)
    where
    x = depart r
    Prefix : AcceptablePrefixes C (concreteState x)
    Prefix {y} g =
      Σ[ z ∈ Category.ob C ] Σ[ f ∈ C [ c , z ] ] Σ[ e ∈ C [ y , z ] ]
        T f × ((d ⋆⟨ C ⟩ f) ≡ (g ⋆⟨ C ⟩ e))

    initial : Prefix (Category.id C)
    initial = c , Category.id C , d , root ,
      Category.⋆IdR C d ∙ sym (Category.⋆IdL C d)

    next : Productive C (concreteState x) step Prefix
    next g (z , f , e , tf , p) with more f tf
    ... | w , h , q , th
      with splitBlock C step (decompose (e ⋆⟨ C ⟩ h) (transˡ Q e h q))
    ... | v , k , s , pk , eq =
      v , k , pk , w , (f ⋆⟨ C ⟩ h) , s , th ,
      (sym (Category.⋆Assoc C d f h) ∙ cong (λ u → u ⋆⟨ C ⟩ h) p ∙
       Category.⋆Assoc C g e h ∙ cong (λ u → g ⋆⟨ C ⟩ u) eq ∙ sym (Category.⋆Assoc C g k s))

    finish : Accomplishment I (isProgress P) x Prefix →
      Accomplishment withSlack (isProgress P) ((x , c) , d) T
    finish (y , g , (z , f , e , tf , p) , pg) =
      ((y , z) , e) , ((g , f) , p) , tf , pg

-- Follow the chosen decomposition of each transition to its end
-- before starting the next. Every old prefix occurs at a strictly
-- increasing index in the refined trace, with its full effect intact.
module Refine {ℓ} {C : Computation {ℓ}} {x : Category.ob C}
              (Q : Progress C ℓ) (step : Test C) (decompose : Decomposes C step Q)
              (t : Trace C x (isProgress Q)) where
  private
    module T = Trace t
    open Category C using (ob; _⋆_; ⋆Assoc)

    -- At block n we still have to execute f to reach the next old boundary.
    Cursor = Σ[ n ∈ ℕ ] Σ[ y ∈ ob ] Σ[ f ∈ C [ y , T.state (suc n) ] ] Block C step f
    begin : ℕ → Cursor
    begin n = n , T.state n , T.step n , decompose (T.step n) (T.advances n)

    pos : Cursor → ob
    pos c = c .snd .fst

    advance : (c : Cursor) → Σ[ d ∈ Cursor ] Σ[ g ∈ C [ pos c , pos d ] ] step g
    advance (n , _ , _ , single f p) = begin (suc n) , f , p
    advance (n , _ , _ , first f p {g} rest) = (n , _ , g , rest) , f , p

    at : ℕ → Cursor
    at k = iter k (λ c → advance c .fst) (begin zero)

  refined : Trace C x step
  refined .Trace.state k = pos (at k)
  refined .Trace.initial = T.initial
  refined .Trace.step k = advance (at k) .snd .fst
  refined .Trace.advances k = advance (at k) .snd .snd

  private
    Run = Σ[ c ∈ Cursor ] C [ x , pos c ]
    run : ℕ → Run
    run k = at k , Trace.prefix refined k
    tick : Run → Run
    tick (c , h) = advance c .fst , h ⋆ advance c .snd .fst

    -- Running the rest of this block takes at least one more step.
    finish : ∀ {n y} {f : C [ y , T.state (suc n) ]} (b : Block C step f)
      (k : ℕ) (h : C [ x , y ]) → run k ≡ ((n , y , f , b) , h) →
      Σ[ j ∈ ℕ ] (k < j) × (run j ≡ (begin (suc n) , h ⋆ f))
    finish (single f p) k h eq = suc k , ≤-refl , cong tick eq
    finish {n} (first f p {g} rest) k h eq =
      let j , later , done = finish {n} rest (suc k) (h ⋆ f) (cong tick eq)
      in j , ≤-trans ≤-sucℕ later , done ∙ (λ i → begin (suc n) , ⋆Assoc h f g i)

    boundary : (n : ℕ) → Σ[ k ∈ ℕ ] run k ≡ (begin n , T.prefix n)
    boundary zero = zero , refl
    boundary (suc n) =
      let k , eq = boundary n
          j , _ , done = finish {n} (begin n .snd .snd .snd) k (T.prefix n) eq
      in j , done

  index : ℕ → ℕ
  index n = boundary n .fst

  increasing : (n : ℕ) → index n < index (suc n)
  increasing n = finish {n} (begin n .snd .snd .snd) (index n)
    (T.prefix n) (boundary n .snd) .snd .fst

  agrees : (n : ℕ) → Path (Σ[ y ∈ ob ] C [ x , y ])
    (Trace.state refined (index n) , Trace.prefix refined (index n)) (T.state n , T.prefix n)
  agrees n = cong (λ a → pos (a .fst) , a .snd) (boundary n .snd)
