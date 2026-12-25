{-
  Each concurrent execution prefix may have a legal sequential
  explanation. Strong linearizability asks us to choose one that
  we can extend however the execution continues (Golab2011).
  See Examples.OverlappingWrites for a choice a later read can refute.

  On the bridge of all legal pairs, such a choice gives a functorial
  section of the concrete leg, and conversely. We give translations
  in both directions without proving that they are inverse.
-}
module Towers.Appendix.Linearizability where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (span)
open import Towers.Bridge

-- C orders concrete prefixes by extension, including internal steps
-- if the observer sees them. A orders sequential histories by extension.
-- Legal must check the sequential specification,
-- process histories, pending calls and real-time order (Herlihy1990).
-- Here legality is a parameter. We isolate the extra prefix law.
--
-- The bridge contains *all* legal pairs, with every simultaneous
-- extension between them. Omitting even one such extension could
-- prevent a strong linearization from giving a section.
module Linearization (A C : Computation {ℓ-zero})
                     (thin : ∀ a b → isProp (A [ a , b ]))
                     (Legal : Category.ob C → Category.ob A → Type₀) where
  open import Cubical.Categories.Instances.BinProduct using (_×C_; Fst; Snd)
  open import Cubical.Categories.Span.Map using (module InducedSpan)
  open Functor

  Pointwise = (c : Category.ob C) → Σ[ a ∈ Category.ob A ] Legal c a
  Strong = Σ[ choose ∈ Pointwise ] (∀ {c d} → C [ c , d ] →
    A [ choose c .fst , choose d .fst ])

  Pair = Σ[ c ∈ Category.ob C ] Σ[ a ∈ Category.ob A ] Legal c a
  private
    allPairs : Bridge A C
    allPairs = span (A ×C C) (Fst A C) (Snd A C)
    module P = InducedSpan allPairs (λ (p : Pair) → p .snd .fst , p .fst)

  bridge : Bridge A C
  bridge = P.inducedSpan
  open Bridge bridge

  Section = Σ[ s ∈ Functor C B ] concreteLeg ∘F s ≡ 𝟙⟨ C ⟩

  section : Strong → Section
  section (choose , mono) = s , Functor≡ (λ _ → refl) (λ _ → refl)
    where
    s : Functor C B
    s .F-ob c = c , choose c
    s .F-hom h = mono h , h
    s .F-id = ΣPathP (thin _ _ _ _ , refl)
    s .F-seq _ _ = ΣPathP (thin _ _ _ _ , refl)

  strong : Section → Strong
  strong (s , law) = choose , λ h → (s .F-hom h) .fst
    where
    choose : Pointwise
    choose c = (s .F-ob c) .snd .fst ,
      subst (λ d → Legal d ((s .F-ob c) .snd .fst)) (λ i → law i .F-ob c) ((s .F-ob c) .snd .snd)
