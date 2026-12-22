{-
  When two implementation layers meet at the bytecode level, how far
  apart can their accounts of the computation be?

  To resume execution, we must be able to advance from the bytecode
  state the upper layer supplies to one the lower layer accepts.
  To observe execution, we must go the other way, from the state
  the lower layer reports to one the upper layer understands.
  Each advance must fit the budget for its direction.

  For a run from realization to observation, the upper layer must
  account for the initial advance, the work reported by the lower
  layer and the final advance, in that order.

  Between these points, either layer can be ahead. With parallel
  tasks, each can be ahead on a different task. See Slack below
  for how we could accommodate that case.
-}
module Towers.Skew.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (Span)
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Instances.TotalCategory.Base
import Cubical.Categories.Instances.TotalCategory.Properties as TC
open import Cubical.Categories.Displayed.Instances.Reindex.Base
open import Cubical.Categories.Displayed.Instances.StructureOver.Base
open import Towers.Implementation
open import Towers.Test using (Test; anyTransition)
open import Cubical.Categories.Morphism using (compSq)
open import Towers.Skew.Base using (SkewImplementation; realization; observation)

private
  module Middle {ℓ} (M : Computation {ℓ}) where
    open Category M
    private variable
      a b c x y z : ob

    -- The upper layer names state a and the lower layer names x.
    -- Slack currently requires that one can advance to the other.
    --
    -- Suppose two workers independently compress two blocks of data.
    -- The upper layer records only the first block as finished, the
    -- lower only the second. Neither can reach the other's state
    -- without undoing work. Yet each can finish the remaining block
    -- and reach the same state z with both blocks compressed.
    --
    -- TODO Allow the bridge to record a common future a → z ← x,
    -- including both transitions. This lets us combine the advances
    -- for independent tasks even when they go in opposite directions.
    --
    -- Finishing both blocks gets us to z. It gives us no way to
    -- reach x from a to resume, or a from x to observe. Keep the
    -- directional requirements at the points where we need them.
    -- For realization use a → x ← x, with the right leg an identity.
    -- For observation use a → a ← x, with the left leg an identity.
    -- These are the companion and conjoint cospans of Niefield2012.
    -- See also Cicala2019 in towers.bib.
    data Slack (a x : ob) : Type ℓ where
      down : M [ a , x ] → Slack a x
      up   : M [ x , a ] → Slack a x

    Fits : Slack a x → Slack b y → M [ a , b ] → M [ x , y ] → Type ℓ
    Fits (down d) (down e) p q = d ⋆ q ≡ p ⋆ e
    Fits (up u)   (up v)   p q = u ⋆ p ≡ q ⋆ v
    Fits (down d) (up v)   p q = (d ⋆ q) ⋆ v ≡ p
    Fits (up u)   (down e) p q = (u ⋆ p) ⋆ e ≡ q

    private
      -- Start or finish a mixed transition with a comma square.
      before : (d : M [ a , x ]) (e : M [ b , y ]) (v : M [ z , c ])
        (p : M [ a , b ]) (q : M [ x , y ]) (s : M [ b , c ]) (t : M [ y , z ]) →
        d ⋆ q ≡ p ⋆ e → (e ⋆ t) ⋆ v ≡ s → (d ⋆ (q ⋆ t)) ⋆ v ≡ p ⋆ s
      before d e v p q s t first second =
        cong (_⋆ v) (sym (⋆Assoc d q t) ∙ cong (_⋆ t) first ∙ ⋆Assoc p e t)
        ∙ ⋆Assoc p (e ⋆ t) v ∙ cong (p ⋆_) second

      after : (d : M [ a , x ]) (u : M [ y , b ]) (v : M [ z , c ])
        (p : M [ a , b ]) (q : M [ x , y ]) (s : M [ b , c ]) (t : M [ y , z ]) →
        (d ⋆ q) ⋆ u ≡ p → u ⋆ s ≡ t ⋆ v → (d ⋆ (q ⋆ t)) ⋆ v ≡ p ⋆ s
      after d u v p q s t first second =
        cong (_⋆ v) (sym (⋆Assoc d q t)) ∙ ⋆Assoc (d ⋆ q) t v
        ∙ cong ((d ⋆ q) ⋆_) (sym second) ∙ sym (⋆Assoc (d ⋆ q) u s)
        ∙ cong (_⋆ s) first

      -- R → O → R. Both accounts contain u at the same place.
      -- Exchanging p with q and s with t also gives O → R → O.
      roundtrip : (d : M [ a , x ]) (u : M [ y , b ]) (e : M [ c , z ])
        (p : M [ a , b ]) (q : M [ x , y ]) (s : M [ b , c ]) (t : M [ y , z ]) →
        (d ⋆ q) ⋆ u ≡ p → (u ⋆ s) ⋆ e ≡ t → d ⋆ (q ⋆ t) ≡ (p ⋆ s) ⋆ e
      roundtrip d u e p q s t first second =
        sym (⋆Assoc d q t) ∙ cong ((d ⋆ q) ⋆_) (sym second)
        ∙ sym (⋆Assoc (d ⋆ q) (u ⋆ s) e)
        ∙ cong (_⋆ e) (sym (⋆Assoc (d ⋆ q) u s) ∙ cong (_⋆ s) first)

    stitch : (i : Slack a x) (j : Slack b y) (k : Slack c z)
      (p : M [ a , b ]) (q : M [ x , y ]) (s : M [ b , c ]) (t : M [ y , z ]) →
      Fits i j p q → Fits j k s t → Fits i k (p ⋆ s) (q ⋆ t)
    stitch (down d) (down e) (down f) p q s t = compSq M {f = d} {q} {p} {e} {t} {s} {f}
    stitch (up d)   (up e)   (up f)   p q s t = compSq M {f = d} {p} {q} {e} {s} {t} {f}
    stitch (down d) (down e) (up f)   p q s t = before d e f p q s t
    stitch (up d)   (up e)   (down f) p q s t = before d e f q p t s
    stitch (down d) (up e)   (up f)   p q s t = after d e f p q s t
    stitch (up d)   (down e) (down f) p q s t = after d e f q p t s
    stitch (down d) (up e)   (down f) p q s t = roundtrip d e f p q s t
    stitch (up d)   (down e) (up f)   p q s t = roundtrip d e f q p t s

    -- Only the equality of accounts is proof-irrelevant. We retain
    -- the transitions themselves. StructureOver supplies the category
    -- laws from those of the underlying pair of computations.
    open StructureOver
    comparisons : StructureOver (M ×C M) ℓ ℓ
    comparisons .ob[_] (a , x) = Slack a x
    comparisons .Hom[_][_,_] (p , q) i j = Fits i j p q
    comparisons .idᴰ {p = down d} = ⋆IdR d ∙ sym (⋆IdL d)
    comparisons .idᴰ {p = up u} = ⋆IdR u ∙ sym (⋆IdL u)
    comparisons ._⋆ᴰ_ {f = p , q} {s , t} {i} {j} {k} = stitch i j k p q s t
    comparisons .isPropHomᴰ {xᴰ = down _} {down _} = isSetHom _ _
    comparisons .isPropHomᴰ {xᴰ = down _} {up _} = isSetHom _ _
    comparisons .isPropHomᴰ {xᴰ = up _} {down _} = isSetHom _ _
    comparisons .isPropHomᴰ {xᴰ = up _} {up _} = isSetHom _ _

module Stack {ℓ} {A M C : Computation {ℓ}}
             (U : SkewImplementation A M) (L : SkewImplementation M C)
             (toObservation toRealization : Test M) where
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    open Middle M
    -- Project each pair of transitions into M before testing Fits.
    matching = reindex (StructureOver→Catᴰ comparisons)
      (U.concreteLeg ×F L.abstractLeg)
    layers = TC.Fst {Cᴰ = matching}

  open SkewImplementation
  open Span
  stack : SkewImplementation A C
  stack .history .apex = ∫C matching
  stack .history .left = U.abstractLeg ∘F (Fst U.B L.B ∘F layers)
  stack .history .right = L.concreteLeg ∘F (Snd U.B L.B ∘F layers)

  -- In both directions the machine identifies the lower point first.
  -- Resume from the upper point and advance to the lower one.
  stack .Point realization =
    Σ[ s ∈ L.Point realization ] Σ[ r ∈ U.Point realization ]
    Σ[ d ∈ M [ U.concreteState (U.atPoint realization r) ,
                L.abstractState (L.atPoint realization s) ] ] toRealization d
  -- Observe from the lower point and advance to the upper one.
  stack .Point observation =
    Σ[ v ∈ L.Point observation ] Σ[ o ∈ U.Point observation ]
    Σ[ u ∈ M [ L.abstractState (L.atPoint observation v) ,
                U.concreteState (U.atPoint observation o) ] ] toObservation u
  stack .atPoint realization (s , r , d , _) =
    (U.atPoint realization r , L.atPoint realization s) , down d
  stack .atPoint observation (v , o , u , _) =
    (U.atPoint observation o , L.atPoint observation v) , up u

-- Allow any middle transition when no slack policy is specified.
composeSkew : ∀ {ℓ} {A M C : Computation {ℓ}} →
  SkewImplementation A M → SkewImplementation M C → SkewImplementation A C
composeSkew {M = M} U L = Stack.stack U L (anyTransition M) (anyTransition M)
