-- One state, two effects. The second effect is idempotent.
module Towers.Ambiguity where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; true≢false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt; isSetUnit)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Towers.Structural

_∙ₑ_ : Bool → Bool → Bool
true ∙ₑ b = b
false ∙ₑ b = false

Effects : Category ℓ-zero ℓ-zero
Effects .Category.ob = Unit
Effects .Category.Hom[_,_] _ _ = Bool
Effects .Category.id = true
Effects .Category._⋆_ = _∙ₑ_
Effects .Category.⋆IdL _ = refl
Effects .Category.⋆IdR true = refl
Effects .Category.⋆IdR false = refl
Effects .Category.⋆Assoc true _ _ = refl
Effects .Category.⋆Assoc false _ _ = refl
Effects .Category.isSetHom = isSetBool

Silent : Category ℓ-zero ℓ-zero
Silent .Category.ob = Unit
Silent .Category.Hom[_,_] _ _ = Unit
Silent .Category.id = tt
Silent .Category._⋆_ _ _ = tt
Silent .Category.⋆IdL _ = refl
Silent .Category.⋆IdR _ = refl
Silent .Category.⋆Assoc _ _ _ = refl
Silent .Category.isSetHom = isSetUnit

erase : Functor Effects Silent
erase .Functor.F-ob x = x
erase .Functor.F-hom _ = tt
erase .Functor.F-id = refl
erase .Functor.F-seq _ _ = refl

-- The concrete leg even has chosen lifts, but φ distinguishes them.
ambiguous = S.span Effects 𝟙⟨ Effects ⟩ erase

full : IsFull ambiguous
full = forget-choice ambiguous (λ _ _ _ → true , refl)

ambiguous-meaning : Meaning.IsLocallyInjective ambiguous → ⊥
ambiguous-meaning d = true≢false (d true false refl)

-- Same concrete leg, now φ agrees on its fibers without j being faithful.
agreed = S.span Effects erase erase

nonfaithful : Functor.isFaithful erase → ⊥
nonfaithful faithful = true≢false (faithful tt tt true false refl)

locallyInjective : Meaning.IsLocallyInjective agreed
locallyInjective _ _ _ = refl

-- Fullness and agreement still allow distinct lifts.
notFullyFaithful : IsFullyFaithful agreed → ⊥
notFullyFaithful h = nonfaithful (fullyFaithful→faithful agreed h)

interpretation = Meaning.Descent.meaning agreed full locallyInjective

-- Conversely, the identity-only subcategory misses an effect.
include-id : Functor Silent Effects
include-id .Functor.F-ob x = x
include-id .Functor.F-hom _ = true
include-id .Functor.F-id = refl
include-id .Functor.F-seq _ _ = refl

open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Sigma using (snd)

missing : IsFull (S.span Silent 𝟙⟨ Silent ⟩ include-id) → ⊥
missing all = PT.rec isProp⊥ (λ w → true≢false (w .snd)) (all tt tt false)
