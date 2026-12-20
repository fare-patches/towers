{-
  When can we switch between the concrete and abstract computations
  through several layers? Each layer limits what it accepts, how far
  it may advance to recover, and what it reports. Switching composes
  if the next layer accepts the report together with the lag already
  incurred when we crossed the interface in the other direction.

  Suppose a debugger reports at most ten bytecode steps. Resuming
  on the machine may previously have required two bytecode steps
  after the last source checkpoint. The source debugger must be
  prepared to explain twelve steps. Any further work it needs to
  reach a source checkpoint comes out of its own recovery budget.

  Start with switchCompose for one direction. twoWayCompose applies
  it twice with the layers in opposite orders. The tests may express
  other constraints besides cost. Only the answers actually chosen
  by the switch have to pass the output test.
-}
module Towers.Skew.Switch where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Budget using (module Budgeted)
open import Towers.Skew.Forward
open import Towers.Skew.Discrepancy

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module R = View (realize I)
    module O = View (observe I)

  -- From realization r the caller has taken f to z. Choose recovery k
  -- to observation o. Test k separately, but report an abstract h
  -- accounting for f followed by k. rel says what counts as agreement.
  SwitchAnswer : TransitionCorrespondence I → Test A → Test C →
    (r : R.O.ob) {z : Category.ob C} → C [ R.concrete r , z ] → Type ℓ
  SwitchAnswer rel output recovery r {z} f =
    Σ[ o ∈ O.O.ob ] Σ[ k ∈ C [ z , O.φ ⟅ o ⟆ ] ] recovery k ×
    (Σ[ h ∈ A [ R.φ ⟅ r ⟆ , O.concrete o ] ]
      output h × rel r o h (f ⋆⟨ C ⟩ k))

  -- The input test applies to f alone. Every admitted f needs an answer.
  BoundedSwitch : TransitionCorrespondence I → Test C → Test A → Test C → Type ℓ
  BoundedSwitch rel input output recovery =
    (r : R.O.ob) {z : Category.ob C} (f : C [ R.concrete r , z ]) →
    input f → SwitchAnswer rel output recovery r f

  -- An immediate request to switch back is the case f = identity.
  switchReturn :
    {rel : TransitionCorrespondence I} {P S : Test C} {Q : Test A} →
    (∀ {x} → P (Category.id C {x})) → BoundedSwitch rel P Q S →
    ∀ r → BoundedReturn I rel Q S r
  switchReturn {rel} ids switchAt r with switchAt r (Category.id C) ids
  ... | o , k , sk , h , sh , e =
    o , k , sk , h , sh , subst (rel r o h) (Category.⋆IdL C k) e

  -- One sufficient condition bounds every explanation. Combine the
  -- input and recovery tests before applying that stronger hypothesis.
  switchFromBounds :
    {rel : TransitionCorrespondence I} {P S T : Test C} {Q : Test A} →
    ComposableTests {C = C} P S T → ForwardObservation I rel S →
    BoundsEffects I rel T Q → BoundedSwitch rel P Q S
  switchFromBounds add report bound r f sf with report r f
  ... | o , k , sk , h , e =
    o , k , sk , h , bound r o h _ e (add f k sf sk) , e

module _ {ℓ} (C : Computation {ℓ}) where
  switchId : (P S : Test C) → (∀ {x} → S (Category.id C {x})) →
    BoundedSwitch (aligned (idImpl C)) (alignedEffects (idImpl C)) P P S
  switchId P S ids x {y} f sf =
    y , Category.id C , ids , f , sf , f , refl , sym (Category.⋆IdR C f)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M)
         (hi : TransitionCorrespondence U)
         (lo : TransitionCorrespondence L)
         where
  private module B = Budgeted U L up down

  -- Only the incoming lag is prepended to the middle work. The upper
  -- switch supplies the outgoing lag and accounts for it in its effect.
  -- below explains f followed by k as m. Prepend the stored lag d
  -- before asking upper. It appends u and reports h. The answer keeps
  -- k as concrete recovery and stores u in the composite observation.
  switchCompose : {input recovery : Test C} {work middle : Test M}
    {output : Test A} →
    ComposableTests {C = M} down work middle →
    BoundedSwitch U hi middle output up →
    BoundedSwitch L lo input work recovery →
    BoundedSwitch B.composite (compositeEffects U L up down hi lo)
      input output recovery
  switchCompose add upper below (((r , s) , d) , sd) f sf =
    let v , k , sk , m , sm , q = below s f sf
        o , u , su , h , sh , p = upper r (d ⋆⟨ M ⟩ m) (add d m sd sm)
    in (((v , o) , u) , su) , k , sk , h , sh , m , q , p

-- At each end a switch may take an input and append a recovery.
-- In the other direction this end receives the reported effect.
record SwitchBudget {ℓ} (X : Computation {ℓ}) : Type (ℓ-suc ℓ) where
  no-eta-equality
  constructor budget
  field
    input output recovery : Test X

open SwitchBudget

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C)
         (up : TransitionCorrespondence I)
         (down : TransitionCorrespondence (reverseSkew I))
         (a : SwitchBudget A) (c : SwitchBudget C) where
  -- The two directions may use different correspondences. TwoWay
  -- alone does not say they undo one another.
  TwoWay : Type ℓ
  TwoWay = BoundedSwitch I up (c .input) (a .output) (c .recovery) ×
    BoundedSwitch (reverseSkew I) down (a .input) (c .output) (a .recovery)

  bothReturns : (∀ {x} → a .input (Category.id A {x})) →
    (∀ {x} → c .input (Category.id C {x})) → TwoWay →
    (∀ r → BoundedReturn I up (a .output) (c .recovery) r) ×
    (∀ o → BoundedReturn (reverseSkew I) down (c .output) (a .recovery) o)
  bothReturns idsA idsC (hi , lo) =
    switchReturn I {up} {c .input} {c .recovery} {a .output} idsC hi ,
    switchReturn (reverseSkew I) {down} {a .input} {a .recovery}
      {c .output} idsA lo

-- Each layer sets its own middle budget. Neither test has to be
-- closed under composition. The two directions spend different lags.
module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (u : TransitionCorrespondence U)
         (uʳ : TransitionCorrespondence (reverseSkew U))
         (l : TransitionCorrespondence L)
         (lʳ : TransitionCorrespondence (reverseSkew L))
         (a : SwitchBudget A) (m n : SwitchBudget M) (c : SwitchBudget C)
         where
  private
    up = m .recovery
    down = n .recovery
    module B = Budgeted U L up down

  -- m is the upper layer's contract on M and n the lower layer's.
  -- Going up, n.recovery followed by n.output must fit m.input.
  -- Going down, m.recovery followed by m.output must fit n.input.
  twoWayCompose :
    ComposableTests {C = M} down (n .output) (m .input) →
    ComposableTests {C = M} up (m .output) (n .input) →
    TwoWay U u uʳ a m → TwoWay L l lʳ n c →
    TwoWay B.composite (compositeEffects U L up down u l)
      (compositeEffects (reverseSkew L) (reverseSkew U) down up lʳ uʳ) a c
  twoWayCompose addUp addDown (hi , hiʳ) (lo , loʳ) =
    switchCompose U L up down u l
      {c .input} {c .recovery} {n .output} {m .input} {a .output}
      addUp hi lo ,
    switchCompose (reverseSkew L) (reverseSkew U) down up lʳ uʳ
      {a .input} {a .recovery} {m .output} {n .input} {c .output}
      addDown loʳ hiʳ
