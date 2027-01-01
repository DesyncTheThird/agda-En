module En.GroupAction.Container where

open import En.Prelude
open import Cubical.Algebra.Group
open import En.GroupAction.Right.Base
open import En.GroupAction.Wreath

-- action containers

record ActionContainer (ℓ ℓ' ℓ'' : Level) : Type (ℓ-suc (ℓ-max ℓ (ℓ-max ℓ' ℓ''))) where
  constructor actionContainer
  field
    Sh : Type ℓ
    Pos : Sh → Type ℓ'
    Grp : Sh → Group ℓ''
    action : (s : Sh) → Pos s ↶ Grp s

-- extension

⟦_⟧ : ActionContainer ℓ ℓ' ℓ'' → Type ℓ''' → Type (ℓ-max ℓ (ℓ-max ℓ' (ℓ-max ℓ'' ℓ''')))
⟦ C ⟧ A = Σ[ s ∈ Sh ] A ≀ action s
  where
    open ActionContainer C
