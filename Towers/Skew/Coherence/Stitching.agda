{-
  Two layers tell us what happened in the middle computation M.
  We compare their accounts p (upper) and q (lower) by including
  the slack at each end. Stitching two such comparisons eliminates
  the intermediate slack, whichever way it points.

  For example, observe, resume and observe again. The lower layer
  accounts for the first interval by including the work of resuming.
  The upper layer includes exactly that work at the start of the
  second interval. In the whole interval it occurs just once.

  The four cases of Fits give the two ordinary comma squares and
  the two mixed transitions. The eight ways of stitching reduce to
  four by exchanging layers. Only associativity and identities in M
  are used. In particular, no slack is cancelled or run backwards.
-}
module Towers.Skew.Coherence.Stitching where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Morphism using (compSq)
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Displayed.Instances.StructureOver.Base
open import Towers.Implementation

module Middle {ℓ} (M : Computation {ℓ}) where
  open Category M
  private variable
    a b c x y z : ob

  -- At each safe point the upper layer names a state a and the
  -- lower layer names x. The kind of point orients the slack.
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
