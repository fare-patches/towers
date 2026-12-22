-- Give X the arrows of C between the objects named by p. Two names
-- can denote the same object. Keeping X itself as the object type
-- lets us use existing names without pairing each with its image.
module Towers.Category.Induced where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base

module Induced {ℓ ℓ' ℓX} (C : Category ℓ ℓ') {X : Type ℓX} (p : X → Category.ob C) where
  private module C = Category C
  open Category
  open Functor

  induced : Category ℓX ℓ'
  induced .ob = X
  induced .Hom[_,_] x y = C [ p x , p y ]
  induced .id = C.id
  induced ._⋆_ = C._⋆_
  induced .⋆IdL = C.⋆IdL
  induced .⋆IdR = C.⋆IdR
  induced .⋆Assoc = C.⋆Assoc
  induced .isSetHom = C.isSetHom

  include : Functor induced C
  include .F-ob = p
  include .F-hom f = f
  include .F-id = refl
  include .F-seq _ _ = refl

  includeFullyFaithful : isFullyFaithful include
  includeFullyFaithful _ _ = idEquiv _ .snd
