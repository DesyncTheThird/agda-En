module En.GroupAction.Op where

open import En.Prelude hiding ( _·_ ; Rel )
open import En.Prelude.Group
open import Cubical.Algebra.Group
open import En.GroupAction.Right.Base
open import En.GroupAction.Left.Base

-- right actions are left actions of the opposite group

module _ {G : Group ℓ} {Y : Type ℓ'} (φ : Y ↶ G) where

  open LeftAction using ( _▹_ )
  private
    module φ = RightAction φ

  opRightAction : G ᵒᵖ ↷ Y
  opRightAction ._▹_ g y = y φ.◂ g
  opRightAction .▹Assoc g h y = φ.◂Assoc y h g
  opRightAction .▹Id = φ.◂Id

-- and dually

module _ {G : Group ℓ} {Y : Type ℓ'} (ϑ : G ↷ Y) where

  open RightAction using ( _◂_ )
  private
    module ϑ = LeftAction ϑ

  opLeftAction : Y ↶ G ᵒᵖ
  opLeftAction ._◂_ y g = g ϑ.▹ y
  opLeftAction .◂Assoc y g h = ϑ.▹Assoc h g y
  opLeftAction .◂Id = ϑ.▹Id
