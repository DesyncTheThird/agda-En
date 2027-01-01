module En.GroupAction.Power where

open import En.Prelude hiding ( _·_ ; Rel )
open import En.Prelude.Group
open import Cubical.Algebra.Group
open import En.GroupAction.Right.Base
open import En.GroupAction.Left.Base

-- powers of an action on positions

module _ {G : Group ℓ} {X : Type ℓ'} (A : Type ℓ'') (φ : X ↶ G) where

  open GroupNotation G
  open LeftAction using ( _▹_ )
  open RightAction using ( _◂_ )
  private
    module φ = RightAction φ

  infix 30 _^ˡ_ _^ʳ_

  -- precomposition is a left action
  _^ˡ_ : G ↷ (X → A)
  _^ˡ_ ._▹_ g w x = w (x φ.◂ g)
  _^ˡ_ .▹Assoc g h w = funExt λ x → ap w (φ.◂Assoc x g h)
  _^ˡ_ .▹Id w = funExt λ x → ap w (φ.◂Id x)

  -- and a right action by inverses
  _^ʳ_ : (X → A) ↶ G
  _^ʳ_ ._◂_ v g x = v (x φ.◂ g ⁻¹ᵍ)
  _^ʳ_ .◂Assoc v g h = funExt λ x →
    ap v (ap (x φ.◂_) (invDistr g h) ∙ φ.◂Assoc x (inv h) (inv g))
  _^ʳ_ .◂Id v = funExt λ x →
    ap v (ap (x φ.◂_) inv1g ∙ φ.◂Id x)
