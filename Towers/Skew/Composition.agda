{-
  Match independently chosen safe points by forward middle transitions.
  Observation goes up, realization goes down. The lower execution receives
  the upper execution with both middle transitions attached.

  The round trip inserts the lower round trip at the beginning of the
  upper delay. This choice avoids splitting or reversing any effect.
-}
module Towers.Skew.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Liveness.Staggered using (staggered)
open import Towers.Skew.Base
open import Towers.Skew.RoundTrip

open SkewImplementation
open RoundTrip
open RequestExecution
open Triangles

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  private
    module M = Category M
    module RU = View (realize U)
    module OU = View (observe U)
    module RL = View (realize L)
    module OL = View (observe L)

  composeSkew : SkewImplementation A C
  composeSkew .realize = staggered (realize U) (realize L)
  composeSkew .observe = staggered (observe L) (observe U)

  roundTripCompose : ∀ {a} (t : RoundTrip U a) →
    RoundTrip L (RU.concrete (t .start)) → RoundTrip composeSkew a
  roundTripCompose t b .start = (t .start , b .start) , b .prefix
  roundTripCompose t b .finish =
    (b .finish , t .finish) , b .suffix M.⋆ t .delay
  roundTripCompose t b .prefix = t .prefix
  roundTripCompose t b .suffix = t .suffix
  roundTripCompose t b .delay = b .delay

  module _ (E : RequestExecution U) (D : RequestExecution L) where
    executionCompose : RequestExecution composeSkew
    executionCompose .run ((v , o) , s) ((r , w) , t) h =
      D .run v w ((s M.⋆ E .run o r h) M.⋆ t)
    executionCompose .before {((v , o) , s)} {((v' , o') , s')}
      ((g , f) , square) ((r , w) , t) h =
      let k = E .run o' r h
          u = Functor.F-hom OU.φ f
          p = OL.effect g
      in cong (D .run v w) (
           cong (λ z → (s M.⋆ z) M.⋆ t) (E .before f r h) ∙
           cong (M._⋆ t) (sym (M.⋆Assoc s u k) ∙
             cong (M._⋆ k) square ∙ M.⋆Assoc p s' k) ∙
           M.⋆Assoc p (s' M.⋆ k) t) ∙
         D .before g w ((s' M.⋆ k) M.⋆ t)
    executionCompose .after ((v , o) , s) {((r , w) , t)} {((r' , w') , t')}
      ((f , g) , square) h =
      let k = E .run o r h
          u = RU.effect f
          p = Functor.F-hom RL.φ g
      in cong (D .run v w') (
           cong (λ z → (s M.⋆ z) M.⋆ t') (E .after o f h) ∙
           cong (M._⋆ t') (sym (M.⋆Assoc s k u)) ∙
           M.⋆Assoc (s M.⋆ k) u t' ∙
           cong ((s M.⋆ k) M.⋆_) (sym square) ∙
           sym (M.⋆Assoc (s M.⋆ k) t p)) ∙
         D .after v g ((s M.⋆ k) M.⋆ t)

    trianglesCompose : ∀ {a} {t : RoundTrip U a}
      {b : RoundTrip L (RU.concrete (t .start))} →
      Triangles U E t → Triangles L D b →
      Triangles composeSkew executionCompose (roundTripCompose t b)
    trianglesCompose {t = t} {b} hi lo .realization ((r , w) , d) h =
      let k = E .run (t .finish) r (t .suffix ⋆⟨ A ⟩ h)
          u , abstractPath , upperPath = hi .realization r h
          v , middlePath , concretePath =
            lo .realization w ((t .delay M.⋆ k) M.⋆ d)
          square = middlePath ∙ cong (M._⋆ d) (sym upperPath)
          reassoc = sym (M.⋆Assoc (b .suffix) (t .delay M.⋆ k) d) ∙
            cong (M._⋆ d) (sym (M.⋆Assoc (b .suffix) (t .delay) k))
      in ((u , v) , square) , abstractPath ,
         concretePath ∙
         cong (λ z → b .delay ⋆⟨ C ⟩ D .run (b .finish) w z) reassoc
    trianglesCompose {t = t} {b} hi lo .observation ((v , o) , d) h =
      let k = E .run o (t .start) (h ⋆⟨ A ⟩ t .prefix)
          u , abstractPath , upperPath = hi .observation o h
          f , middlePath , concretePath = lo .observation v (d M.⋆ k)
          square = cong (d M.⋆_) upperPath ∙ sym (M.⋆Assoc d k (t .delay)) ∙
            cong (M._⋆ t .delay) (sym middlePath) ∙
            M.⋆Assoc (OL.effect f) (b .suffix) (t .delay)
      in ((f , u) , square) , abstractPath , concretePath

  open RoundTripStructure

  composeRoundTrips : RoundTripStructure U → RoundTripStructure L →
    RoundTripStructure composeSkew
  composeRoundTrips hi lo .unit a =
    let t = hi .unit a
    in roundTripCompose t (lo .unit (RU.concrete (t .start)))
  composeRoundTrips hi lo .counit = executionCompose (hi .counit) (lo .counit)
  composeRoundTrips hi lo .triangles a =
    let t = hi .unit a
        m = RU.concrete (t .start)
    in trianglesCompose (hi .counit) (lo .counit) {a} {t} {lo .unit m}
         (hi .triangles a) (lo .triangles m)
