{-
  An excursion through the abstract computation begins with an
  observation and ends with a realization. In between, all the
  changes take place in the abstract computation. What concrete
  transition accounts for the whole excursion?

  Suppose we pause a machine and read its registers and stack to
  reconstruct the state of the source program. We use a source
  interpreter to advance the program through a loop. The machine
  stays paused. Only when we leave the interpreter do we put the
  resulting state back into the machine, ready to resume. We never
  had to decide where to keep the loop counter in the machine
  during any of those iterations.

  An excursion through the concrete computation goes the other way.
  We begin with a realization, let the machine execute the next
  loop, and end with an observation. What source transition accounts
  for that transition? We need no source state at each machine instruction.

  In this example A is the source program and C is the machine.
  Two further computations O and R keep track of how they correspond.
  A state o of O records how we read a source state from a machine
  state. A state r of R records how we represent a source state in
  the machine. We call o and r witnesses. Each relates two states
  at the same instant. Neither advances the program.

  Think of time running to the right, with the source program above
  the machine. Observing goes up and realizing goes down. A diagonal
  advances time and changes level. For example, can we switch to
  the interpreter just before a loop iteration or just after it
  and get the same machine transition?

  A transition in O relates two observations. It records both what
  changed in the source program and what changed in the machine
  between those observations. A transition in R does the same for
  two realizations. An excursion uses one endpoint of each kind.

  Home is where we start and finish. Away is where we perform the
  intervening computation. We call the diagonal from Home to Away
  the going, and the one from Away to Home the coming.

  The law before lets us move the switch on the way out. The law
  after does the same on the way home. The theorem commute combines
  both laws.

    ExcursionThroughAbstract   O to R   abstract transition in, concrete transition out
    ExcursionThroughConcrete   R to O   concrete transition in, abstract transition out
-}
module Towers.Skew.Excursion where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Skew.Base

open SkewImplementation

module _ {ℓ} {Home Away : Computation {ℓ}}
         (out : Implementation Home Away) (back : Implementation Away Home) where
  private
    open Crossings out back
    module Away = Category Away
    module Home = Category Home

  -- In the interpreter example the machine is Home and the source
  -- computation is Away. Read ⋆ from left to right.
  record ExcursionAlong : Type ℓ where
    no-eta-equality
    field
      -- Given a transition h in Away, takeHome returns the transition
      -- at home between the states specified by o and r.
      takeHome : (o : Going.ob) (r : Coming.ob) →
        Away [ Going.awayState o , Coming.awayState r ] →
        Home [ Going.homeState o , Coming.homeState r ]

      -- Going from Home at o to Away at o', we can switch at o
      -- and perform the Away part of f, or perform the Home part
      -- of f and switch at o'. Continuing with h to r must give
      -- the same transition at home either way.
      before : ∀ {o o'} (f : Going [ o , o' ]) r h →
        takeHome o r (Going.awayTransition f Away.⋆ h) ≡
          Going.homeTransition f Home.⋆ takeHome o' r h

      -- Coming from Away at r to Home at r', we can switch at r
      -- and perform the Home part of g, or perform the Away part
      -- of g and switch at r'. After h from o, both choices must
      -- give the same transition at home.
      after : ∀ o {r r'} (g : Coming [ r , r' ]) h →
        takeHome o r' (h Away.⋆ Coming.awayTransition g) ≡
          takeHome o r h Home.⋆ Coming.homeTransition g

    -- Move both boundaries. The transitions h and k in Away go
    -- from o to r and from o' to r', respectively. If taking f
    -- then k agrees with taking h then g in Away, the corresponding
    -- transitions at home agree too.
    commute : ∀ {o o' r r'} (f : Going [ o , o' ]) (g : Coming [ r , r' ])
      (h : Away [ Going.awayState o , Coming.awayState r ])
      (k : Away [ Going.awayState o' , Coming.awayState r' ]) →
      Going.awayTransition f Away.⋆ k ≡ h Away.⋆ Coming.awayTransition g →
      Going.homeTransition f Home.⋆ takeHome o' r' k ≡
        takeHome o r h Home.⋆ Coming.homeTransition g
    commute {o} {o'} {r} {r'} f g h k square =
      sym (before f r' k) ∙
      cong (takeHome o r') square ∙ after o g h

  -- Skew.Composition uses before and after to account for the extra
  -- execution needed to reach the next layer's observation or
  -- realization point. Even a source identity may require work,
  -- e.g. restoring registers before resumption.

-- Translate a transition there and back. What must survive?
-- At fixed crossings, we require the original transition followed
-- by the same prescribed advance for every input. Either computation
-- can be Home. The two translations need only agree on the type of
-- transition handed from one to the other.
--
-- This is an extra condition. before and after allow a translation
-- to erase an event (Experiments.Adjunction.Examples.noSilentReturn).
Roundtrip : ∀ {ℓ} (Home Away : Computation {ℓ})
  {x y z : Category.ob Home} {u v : Category.ob Away} →
  (Home [ x , y ] → Away [ u , v ]) →
  (Away [ u , v ] → Home [ x , z ]) → Home [ y , z ] → Type ℓ
Roundtrip Home Away there back advance =
  ∀ h → back (there h) ≡ h ⋆⟨ Home ⟩ advance

-- Only the two spans matter. Reversing twice supplies exactly
-- the same arguments to ExcursionAlong, even for an unknown I.
module Excursion = ExcursionAlong
Excursion : ∀ {ℓ} {Home Away : Computation {ℓ}} →
  SkewImplementation Home Away → Type ℓ
Excursion I = ExcursionAlong (going I) (coming I)

module _ {ℓ} {A C : Computation {ℓ}} where
  -- From observation to realization, take a source transition home
  -- to the machine. Going is observation. Coming is realization.
  ExcursionThroughAbstract : SkewImplementation A C → Type ℓ
  ExcursionThroughAbstract I = Excursion (reverseSkew I)

  -- From realization to observation, take a concrete transition home
  -- to the abstract computation. Going is realization. Coming is observation.
  ExcursionThroughConcrete : SkewImplementation A C → Type ℓ
  ExcursionThroughConcrete I = Excursion I

module _ {ℓ} (C : Computation {ℓ}) where
  -- With C implementing itself by the identity span, both witnesses
  -- are just states of C. The endpoints are already in the types of
  -- the transitions, so we can ignore the two witness arguments.
  -- Pass the requested h down and the executed f up unchanged.
  -- Both sides of each law then compute to the same composite.
  private identity = aligned (idImpl C)
  open Excursion

  realizationId : ExcursionThroughAbstract identity
  realizationId .takeHome _ _ h = h
  realizationId .before _ _ _ = refl
  realizationId .after _ _ _ = refl

  observationId : ExcursionThroughConcrete identity
  observationId .takeHome _ _ f = f
  observationId .before _ _ _ = refl
  observationId .after _ _ _ = refl

{-
  Categorical description

  Take X and Y to be O and R in either order. For a witness x in X,
  φ_X x is its source state and j_X x its machine state. Applying the
  same projections to y in Y gives two sets of possible transitions.

    AbstractTransitions[X,Y](x,y) = A(φ_X x, φ_Y y)
    ConcreteTransitions[X,Y](x,y) = C(j_X x, j_Y y)

  We extend these transitions at the beginning by precomposing
  with a transition into x, and at the end by postcomposing with
  a transition out of y. This makes each assignment a profunctor
  Xᵒᵖ × Y → Set. The laws before and after say that
  translation commutes with these extensions. In other words, the
  translations are natural transformations.

    takeHome for ExcursionThroughAbstract
      AbstractTransitions[O,R] ⇒ ConcreteTransitions[O,R]
    takeHome for ExcursionThroughConcrete
      ConcreteTransitions[R,O] ⇒ AbstractTransitions[R,O]

  Notice the swapped endpoints. These two translations do not
  compose directly. Experiments.Adjunction.RoundtripRecovery pairs the first with
  an interpretation that keeps O and R in the same order.

  When observation and realization are functors, these two operations
  correspond to the two forward units of Grandis2005, §2.1.
  See Experiments.Adjunction.Functors for the correspondence. Here either excursion
  can be given independently, even for spans with many possible
  observations or realizations of a state.

  For a possible comparison via induced functors on arbitrary spans,
  see the notes on Grandis2005 and Baumann2025 in towers.bib.

  Skew.Excursion.Properties gives the equivalent formulation on the
  comma composite.
-}
