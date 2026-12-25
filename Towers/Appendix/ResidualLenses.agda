{-
  The caller asks for f after we have already advanced by p.
  We must choose a bridge run h and admissible new slack q with

      p ⋆ abstractTransition h ≡ f ⋆ q.

  A residual in A alone need not tell us how to do the work.
  Here we keep h itself. The choice is coherent when doing nothing
  keeps p and batching requests keeps the whole bridge run, the final
  slack and its evidence. Only the stored advances must pass the test.
  The budget need not be closed under composition.

  Such a policy gives a delta lens on withSlack. Conversely, when
  abstract states form a set, a lens there gives such a policy.
  For repeated realizations use the realization span of a skew
  implementation. Returning to observe is a separate operation.

  These policies compose on a skew stack. The lower policy handles
  the slack stored between layers. The upper policy handles the
  caller’s slack. See Examples.BranchChoice.PrematureChoice for
  what can go wrong with two ordinary lenses.
-}
module Towers.Appendix.ResidualLenses where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΣ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Towers.Bridge
open import Towers.Test using (Test)
open import Towers.Appendix.SlackSpan using (withSlack)
open import Towers.Appendix.DeltaLens
open import Towers.Appendix.LensLaws

module Residuals {ℓ} {A C : Computation {ℓ}} (I : Bridge A C) (S : Test A) where
  open Bridge I
  private module A = Category A
  W = withSlack I S
  module W = Bridge W

  -- The first component of x records where the caller thinks we are.
  -- The other endpoint of p is the state where we can actually resume.
  Reply : (x : W.B.ob) {b : A.ob} → A [ W.abstractState x , b ] → Type ℓ
  Reply (((a , w) , p) , _) {b} f =
    Σ[ y ∈ B.ob ] Σ[ q ∈ A [ b , abstractState y ] ] S q ×
      (Σ[ h ∈ B [ w , y ] ] p A.⋆ abstractTransition h ≡ f A.⋆ q)

  -- Store the remaining slack for the next call.
  pack : (x : W.B.ob) {b : A.ob} (f : A [ W.abstractState x , b ]) →
    Reply x f → Run W.B x
  pack x {b} f (y , q , sq , h , e) = (((b , y) , q) , sq) , ((f , h) , e)

  -- Read the two advances and the actual bridge run from the square.
  unpack : (x : W.B.ob) (t : Run W.B x) → Reply x (t .snd .fst .fst)
  unpack x ((((b , y) , q) , sq) , ((f , h) , e)) = y , q , sq , h , e

  -- Compare the batch with the two replies pasted along the new slack.
  paste : (x : W.B.ob) {b c : A.ob} (f : A [ W.abstractState x , b ])
    (g : A [ b , c ]) (r : Reply x f) → Reply (pack x f r .fst) g → Reply x (f A.⋆ g)
  paste x f g r s =
    let y , h = pack x f r
        z , k = pack y g s
    in unpack x (z , W.B._⋆_ {x} {y} {z} h k)

  record Coherent : Type ℓ where
    field
      respond : (x : W.B.ob) {b : A.ob} (f : A [ W.abstractState x , b ]) → Reply x f
      idle : (x : W.B.ob) → respond x A.id ≡ unpack x (x , W.B.id {x})
      batch : (x : W.B.ob) {b c : A.ob} (f : A [ W.abstractState x , b ]) (g : A [ b , c ]) →
        respond x (f A.⋆ g) ≡ paste x f g (respond x f) (respond (pack x f (respond x f) .fst) g)

  -- The square supplies exact realization on the enriched bridge.
  toLens : Coherent → DeltaLens W
  toLens policy .DeltaLens.realize x f _ =
    let y , h = pack x f (Coherent.respond policy x f)
    in y , h , tt* , refl , refl
  toLens policy .DeltaLens.identity x = cong (pack x A.id) (Coherent.idle policy x)
  toLens policy .DeltaLens.composition x {a} {b} f g =
    cong (pack x (f A.⋆ g)) (Coherent.batch policy x f g) ∙
    (λ i → let y , h = pack x f (Coherent.respond policy x f)
               t = transportRefl g (~ i)
               z , k = pack y t (Coherent.respond policy y t)
           in z , W.B._⋆_ {x} {y} {z} h k)

  module _ (setA : isSet A.ob) (lens : DeltaLens W) where
    private
      module D = Laws.Selected W lens

      -- Align the returned endpoints with the actual request. Keep
      -- the evidence that this run is the lens's chosen one.
      choose : (x : W.B.ob) (t : Run A (W.abstractState x)) →
        Σ[ r ∈ Reply x (t .snd) ] D.Picks {x} (pack x (t .snd) r)
      choose x t = subst
        (λ u → Σ[ r ∈ Reply x (u .snd) ] D.Picks {x} (pack x (u .snd) r))
        (D.correct x t) (unpack x (D.answer x t) , D.picks x t)

      -- Two chosen answers to the same request agree even when S
      -- has several proofs. Equality of the requests is immaterial.
      agree : (x : W.B.ob) {b : A.ob} (f : A [ W.abstractState x , b ]) (s : Reply x f) →
        D.Picks {x} (pack x f s) → choose x (b , f) .fst ≡ s
      agree x {b} f s picked =
        let r , pr = choose x (b , f)
            e = sym pr ∙ picked
            t = λ i → Laws.request W {x} (e i)
            fixed = isSetΣ setA (λ _ → A.isSetHom) (b , f) (b , f) t refl
        in subst (λ loop → PathP (λ i → Reply x (loop i .snd)) r s)
             fixed (λ i → unpack x (e i))

    -- A lens selects a continuation for every admissible advance.
    fromLens : Coherent
    fromLens .Coherent.respond x {b} f = choose x (b , f) .fst
    fromLens .Coherent.idle x = agree x A.id _ (D.picksId x)
    fromLens .Coherent.batch x {b} {c} f g =
      let r , pr = choose x (b , f)
          y , h = pack x f r
          s , ps = choose y (c , g)
          z , k = pack y g s
      in agree x (f A.⋆ g) (paste x f g r s) (D.closed setA h k pr ps)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropRetract)
open import Cubical.Categories.Functor.Base using (Functor)
open import Cubical.Categories.Span.Cospan using (module CospanMaps)
open import Towers.Skew.Base using (SkewImplementation)
open import Towers.Skew.Composition using (module Stack)

-- At a composite realization point the intermediate advance is
-- already stored. The lower policy must handle precisely that budget.
-- The outer budget belongs to the upper policy. No addition of the
-- two budgets, or closure of either under sequencing, is needed.
module Compose {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M)
  (L : SkewImplementation M C) (toObservation toRealization : Test M) (S : Test A) where
  open Stack U L toObservation toRealization using (stack)
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    module K = SkewImplementation stack
    module H = Residuals U.realize S
    module D = Residuals L.realize toRealization
    module R = Residuals K.realize S
    module M = Category M
    open CospanMaps M
    open Functor

    upper : R.W.B.ob → H.W.B.ob
    upper (((a , (_ , u , _)) , p) , sp) = (((a , u) , p) , sp)

    lowerPoint : R.W.B.ob → D.W.B.ob
    lowerPoint (((_ , (l , u , ul , ok)) , _) , _) =
      (((U.R.concreteState u , l) , ul) , ok)

    -- The upper bridge run determines the entire intermediate request.
    middle : (x : R.W.B.ob) {b : Category.ob A} (f : A [ R.W.abstractState x , b ])
      (r : H.Reply (upper x) f) → M [ D.W.abstractState (lowerPoint x) , U.R.concreteState (r .fst) ]
    middle x f r = U.R.concreteTransition (r .snd .snd .snd .fst)

    -- The lower residual square is exactly the cell required between
    -- two realizations. The path e lets us use the functor laws below.
    join : (x : R.W.B.ob) {b : Category.ob A} (f : A [ R.W.abstractState x , b ])
      (r : H.Reply (upper x) f) {m : M [ D.W.abstractState (lowerPoint x) , U.R.concreteState (r .fst) ]} →
      middle x f r ≡ m → D.Reply (lowerPoint x) m → R.Reply x f
    join (((a , (l , u , ul , ok)) , p) , sp) f (v , q , sq , h , eq) e
      (w , vw , ok′ , k , square) =
      let cell = Iso.inv (companionCompanion ul vw (U.R.concreteTransition h)
                   (L.R.abstractTransition k)) (square ∙ cong (M._⋆ vw) (sym e))
      in (w , v , vw , ok′) , q , sq , (((h , k) , cell .fst) , cell .snd) , eq

    -- At realization points a cell is determined by its outer runs.
    cellProp : ∀ {a b c d} (ul : M [ a , b ]) (vw : M [ c , d ])
      (h : M [ a , c ]) (k : M [ b , d ]) →
      isProp (Cell (companion ul) (companion vw) h k)
    cellProp ul vw h k =
      let i = companionCompanion ul vw h k
      in isPropRetract (Iso.fun i) (Iso.inv i) (Iso.ret i) (M.isSetHom _ _)

    -- The two runs and the final stored state determine the reply.
    -- Only the cell and the proof of the outer equation remain.
    Data : R.W.B.ob → Category.ob A → Type ℓ
    Data (((_ , (l , u , _)) , _) , _) b =
      Σ[ y ∈ K.R.ob ] Σ[ q ∈ A [ b , U.R.abstractState (y .snd .fst) ] ]
        S q × (U.R.B [ u , y .snd .fst ] × L.R.B [ l , y .fst ])

    outer : (x : R.W.B.ob) {b : Category.ob A} (f : A [ R.W.abstractState x , b ]) →
      R.Reply x f → Data x b
    outer x f (y , q , sq , (((h , k) , _) , _) , _) = y , q , sq , h , k

    same : (x : R.W.B.ob) {b : Category.ob A} (f : A [ R.W.abstractState x , b ])
      (r s : R.Reply x f) → outer x f r ≡ outer x f s → r ≡ s
    same (((a , (l , u , ul , ok)) , p) , sp) f
      (_ , _ , _ , ((_ , m) , e) , t) (_ , _ , _ , ((_ , n) , d) , v) path i =
      let (w , z , uz , _) , q , sq , h , k = path i
          cells = isProp→PathP (λ j →
            let (_ , _ , vw , _) , _ , _ , g , b = path j
            in cellProp ul vw (U.R.concreteTransition g) (L.R.abstractTransition b))
            (m , e) (n , d)
          eqs = isProp→PathP (λ j →
            let _ , q′ , _ , g , _ = path j
            in Category.isSetHom A (p ⋆⟨ A ⟩ U.R.abstractTransition g) (f ⋆⟨ A ⟩ q′)) t v
      in path i .fst , q , sq , (((h , k) , cells i .fst) , cells i .snd) , eqs i

  module _ (hi : H.Coherent) (lo : D.Coherent) where
    private
      module Hi = H.Coherent hi
      module Lo = D.Coherent lo

      feed : (x : R.W.B.ob) {b : Category.ob A} (f : A [ R.W.abstractState x , b ]) →
        H.Reply (upper x) f → R.Reply x f
      feed x f r = join x f r refl (Lo.respond (lowerPoint x) (middle x f r))

      -- Replace the intermediate request by an equal one and use
      -- the lower policy's law for that request.
      adjust : (x : R.W.B.ob) {b : Category.ob A} (f : A [ R.W.abstractState x , b ])
        (r : H.Reply (upper x) f) {m : M [ D.W.abstractState (lowerPoint x) , U.R.concreteState (r .fst) ]}
        (e : middle x f r ≡ m) {s : D.Reply (lowerPoint x) m} →
        Lo.respond (lowerPoint x) m ≡ s → feed x f r ≡ join x f r e s
      adjust x f r e p =
        (λ i → join x f r (λ j → e (i ∧ j)) (Lo.respond (lowerPoint x) (e i))) ∙
        cong (join x f r e) p

    -- Both layers make their usual choices. The stack keeps both
    -- endpoints and both advances, including the simplicity evidence.
    coherentCompose : R.Coherent
    coherentCompose .R.Coherent.respond x f = feed x f (Hi.respond (upper x) f)
    coherentCompose .R.Coherent.idle x =
      let f = Category.id A
          u = upper x
          r = H.unpack u (u , H.W.B.id {u})
      in same x f (feed x f (Hi.respond u f)) (R.unpack x (x , R.W.B.id {x}))
           (cong (outer x f) (cong (feed x f) (Hi.idle u) ∙
             adjust x f r (U.R.concreteLeg .F-id {x = u .fst .fst .snd}) (Lo.idle (lowerPoint x))))
    coherentCompose .R.Coherent.batch x f g =
      let u = upper x
          r = Hi.respond u f
          s = Hi.respond (H.pack u f r .fst) g
          h = r .snd .snd .snd .fst
          k = s .snd .snd .snd .fst
          t = feed x f r
          y = R.pack x f t .fst
          fg = f ⋆⟨ A ⟩ g
      in same x fg (feed x fg (Hi.respond u fg)) (R.paste x f g t (feed y g s))
           (cong (outer x fg) (cong (feed x fg) (Hi.batch u f g) ∙
             adjust x fg (H.paste u f g r s)
               (U.R.concreteLeg .F-seq {u .fst .fst .snd} {r .fst} {s .fst} h k)
               (Lo.batch (lowerPoint x) (U.R.concreteTransition h) (U.R.concreteTransition k))))

  -- Lenses on the two enriched realization spans give a lens on
  -- the enriched realization span of the actual skew composite.
  deltaLensCompose : isSet (Category.ob A) → isSet M.ob →
    DeltaLens H.W → DeltaLens D.W → DeltaLens R.W
  deltaLensCompose setA setM hi lo =
    R.toLens (coherentCompose (H.fromLens setA hi) (D.fromLens setM lo))
