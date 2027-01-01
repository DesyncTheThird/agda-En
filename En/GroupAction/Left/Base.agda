module En.GroupAction.Left.Base where

open import En.Prelude hiding ( _·_ ; Rel )
open import En.Prelude.Group
open import Cubical.HITs.GroupoidQuotients as GQ using ( _//_ )
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms

-- left actions of a group on a type

record LeftAction (G : Group ℓ) (Y : Type ℓ') : Type (ℓ-max ℓ ℓ') where
  constructor leftAction
  open GroupNotation G
  infixr 25 _▹_
  field
    _▹_ : ⟨ G ⟩ → Y → Y
    ▹Assoc : (g h : ⟨ G ⟩) (y : Y) → (g · h) ▹ y ≡ g ▹ h ▹ y
    ▹Id : (y : Y) → 1g ▹ y ≡ y

  ▹InvR : (g : ⟨ G ⟩) (y : Y) → g ▹ g ⁻¹ᵍ ▹ y ≡ y
  ▹InvR g y =
    g ▹ g ⁻¹ᵍ ▹ y
      ≡⟨ sym (▹Assoc g (g ⁻¹ᵍ) y) ⟩∙∙
    (g · g ⁻¹ᵍ) ▹ y
      ≡⟨ ap (_▹ y) (·InvR g) ⟩∙∙
    1g ▹ y
      ≡⟨ ▹Id y ⟩∙∙
    y
      ∎∙∙

  ▹InvL : (g : ⟨ G ⟩) (y : Y) → g ⁻¹ᵍ ▹ g ▹ y ≡ y
  ▹InvL g y =
    g ⁻¹ᵍ ▹ g ▹ y
      ≡⟨ sym (▹Assoc (g ⁻¹ᵍ) g y) ⟩∙∙
    (g ⁻¹ᵍ · g) ▹ y
      ≡⟨ ap (_▹ y) (·InvL g) ⟩∙∙
    1g ▹ y
      ≡⟨ ▹Id y ⟩∙∙
    y
      ∎∙∙

  -- orbit relation

  Rel : Y → Y → Type (ℓ-max ℓ ℓ')
  Rel x y = Σ[ g ∈ ⟨ G ⟩ ] x ≡ g ▹ y

  infixr 30 _∙ˡ_

  _∙ˡ_ : {x y z : Y} → Rel x y → Rel y z → Rel x z
  _∙ˡ_ {z = z} (g , p) (h , q) = g · h , p ∙ ap (g ▹_) q ∙ sym (▹Assoc g h z)

  isTransRel : BinaryRelation.isTrans Rel
  isTransRel _ _ _ = _∙ˡ_

open LeftAction public using ( ▹Assoc ; ▹Id ; ▹InvR ; ▹InvL )

infix 20 _↷_

_↷_ : Group ℓ → Type ℓ' → Type (ℓ-max ℓ ℓ')
G ↷ Y = LeftAction G Y

-- action groupoid

LeftActionGroupoid : {G : Group ℓ} {Y : Type ℓ'} → G ↷ Y → Type (ℓ-max ℓ ℓ')
LeftActionGroupoid {Y = Y} φ = Y // LeftAction.isTransRel φ

-- semidirect product notation
infix 25 _⋉_

_⋉_ : (G : Group ℓ) {Y : Type ℓ'} → G ↷ Y → Type (ℓ-max ℓ ℓ')
G ⋉ φ = LeftActionGroupoid φ

-- restriction along a homomorphism

module _ {G : Group ℓ} {H : Group ℓ''} {Y : Type ℓ'} (φ : H ↷ Y) (f : GroupHom G H) where

  open LeftAction using ( _▹_ )
  private
    module φ = LeftAction φ
    module f = IsGroupHom (f .snd)

  infixl 30 _↾ˡ_

  _↾ˡ_ : G ↷ Y
  _↾ˡ_ ._▹_ g y = f .fst g φ.▹ y
  _↾ˡ_ .▹Assoc g h y = ap (φ._▹ y) (f.pres· g h) ∙ φ.▹Assoc (f .fst g) (f .fst h) y
  _↾ˡ_ .▹Id y = ap (φ._▹ y) f.pres1 ∙ φ.▹Id y
