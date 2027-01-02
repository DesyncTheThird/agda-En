module En.GroupAction.Right.Base where

open import En.Prelude hiding ( _·_ ; Rel )
open import En.Prelude.Group
open import Cubical.HITs.SetTruncation as ST using ( ∥_∥₂ ; ∣_∣₂ ; squash₂ )
open import Cubical.HITs.SetQuotients as SQ using ( _/_ ; [_] )
open import Cubical.HITs.GroupoidQuotients as GQ using ( _//_ ; eq// )
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup
open import Cubical.Algebra.SymmetricGroup
open import En.GroupoidQuotients.Properties using ( //-cong )

-- right actions of a group on a type

record RightAction (G : Group ℓ) (Y : Type ℓ') : Type (ℓ-max ℓ ℓ') where
  constructor rightAction
  open GroupNotation G
  infixl 20 _◂_
  field
    _◂_ : Y → ⟨ G ⟩ → Y
    ◂Assoc : (y : Y) (g h : ⟨ G ⟩) → y ◂ (g · h) ≡ (y ◂ g) ◂ h
    ◂Id : (y : Y) → y ◂ 1g ≡ y

    -- triangle and pentagon coherences, but we don't need them
    -- ◂Assoc y g (h · k) ∙ ◂Assoc (y ◂ g) h k ≡ ap (y ◂_) (·Assoc g h k) ∙ ◂Assoc y (g · h) k ∙ ap (_◂ k) (◂Assoc y g h)
    -- ◂Assoc y 1g g ∙ ap (_◂ g) (◂Id y) ≡ ap (y ◂_) (·IdL g)
    -- ◂Assoc y g 1g ∙ ◂Id (y ◂ g) ≡ ap (y ◂_) (·IdR g)

  ◂InvR : (y : Y) (g : ⟨ G ⟩) → (y ◂ g) ◂ g ⁻¹ᵍ ≡ y
  ◂InvR y g =
    (y ◂ g) ◂ g ⁻¹ᵍ
      ≡⟨ sym (◂Assoc y g (g ⁻¹ᵍ)) ⟩∙∙
    y ◂ (g · g ⁻¹ᵍ)
      ≡⟨ ap (y ◂_) (·InvR g) ⟩∙∙
    y ◂ 1g
      ≡⟨ ◂Id y ⟩∙∙
    y
      ∎∙∙

  ◂InvL : (y : Y) (g : ⟨ G ⟩) → (y ◂ g ⁻¹ᵍ) ◂ g ≡ y
  ◂InvL y g =
    (y ◂ g ⁻¹ᵍ) ◂ g
      ≡⟨ sym (◂Assoc y (g ⁻¹ᵍ) g) ⟩∙∙
    y ◂ (g ⁻¹ᵍ · g)
      ≡⟨ ap (y ◂_) (·InvL g) ⟩∙∙
    y ◂ 1g
      ≡⟨ ◂Id y ⟩∙∙
    y
      ∎∙∙

  -- orbit relation

  Rel : Y → Y → Type (ℓ-max ℓ ℓ')
  Rel x y = Σ[ g ∈ ⟨ G ⟩ ] x ◂ g ≡ y

  infixr 30 _∙ʳ_

  _∙ʳ_ : {x y z : Y} → Rel x y → Rel y z → Rel x z
  _∙ʳ_ {x} {y} {z} (g , p) (h , q) =
    g · h , ◂Assoc x g h ∙ ap (_◂ h) p ∙ q

  isTransRel : BinaryRelation.isTrans Rel
  isTransRel _ _ _ = _∙ʳ_

open RightAction public using ( ◂Assoc ; ◂Id ; ◂InvR ; ◂InvL )

infix 20 _↶_

_↶_ : Type ℓ' → Group ℓ → Type (ℓ-max ℓ ℓ')
Y ↶ G = RightAction G Y

-- canonical action of an automorphism group

module _ (X : hSet ℓ) where

  open RightAction using ( _◂_ )

  infix 40 ↺_

  ↺_ : ⟨ X ⟩ ↶ SymGroup ⟨ X ⟩ (str X)
  ↺_ ._◂_ x e = –> e x
  ↺_ .◂Assoc x e f = refl
  ↺_ .◂Id x = refl

↺Fin : (m : ℕ) → FS.Fin m ↶ FinSymGroup m
↺Fin m = ↺ (FS.Fin m , FS.isSetFin)

-- restriction along a homomorphism

module _ {G : Group ℓ} {H : Group ℓ''} {Y : Type ℓ'} (φ : Y ↶ H) (f : GroupHom G H) where

  open RightAction using ( _◂_ )
  private
    module φ = RightAction φ
    module f = IsGroupHom (f .snd)

  infixl 30 _↾ʳ_

  _↾ʳ_ : Y ↶ G
  _↾ʳ_ ._◂_ y g = y φ.◂ f .fst g
  _↾ʳ_ .◂Assoc y g h = ap (y φ.◂_) (f.pres· g h) ∙ φ.◂Assoc y (f .fst g) (f .fst h)
  _↾ʳ_ .◂Id y = ap (y φ.◂_) f.pres1 ∙ φ.◂Id y

module _ {G : Group ℓ} {Y : Type ℓ'} (φ : Y ↶ G) where

  private
    module φ = RightAction φ

  -- action groupoid

  RightActionGroupoid : Type (ℓ-max ℓ ℓ')
  RightActionGroupoid = Y // φ.isTransRel

  -- set of orbits
  OrbitSet : Type (ℓ-max ℓ ℓ')
  OrbitSet = Y / φ.Rel

  isSetOrbitSet : isSet OrbitSet
  isSetOrbitSet = SQ.squash/

  -- orbits are truncated action groupoid
  ∥RightActionGroupoid∥₂≃OrbitSet : ∥ RightActionGroupoid ∥₂ ≃ OrbitSet
  ∥RightActionGroupoid∥₂≃OrbitSet = isoToEquiv (iso to from to-from from-to)
    where
      to : ∥ RightActionGroupoid ∥₂ → OrbitSet
      to = ST.rec SQ.squash/
        (GQ.rec φ.isTransRel (isSet→isGroupoid SQ.squash/) [_] (SQ.eq/ _ _)
          λ _ _ → isSet→SquareP (λ _ _ → SQ.squash/) _ _ _ _)

      from : OrbitSet → ∥ RightActionGroupoid ∥₂
      from = SQ.rec squash₂ (λ y → ∣ GQ.[ y ] ∣₂) λ _ _ r → ap ∣_∣₂ (eq// r)

      to-from : (x : OrbitSet) → to (from x) ≡ x
      to-from = SQ.elimProp (λ _ → SQ.squash/ _ _) λ _ → refl

      from-to : (x : ∥ RightActionGroupoid ∥₂) → from (to x) ≡ x
      from-to = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
        (GQ.elimProp φ.isTransRel (λ _ → squash₂ _ _) λ _ → refl)

  -- transitive action
  isTransitive : Type (ℓ-max ℓ ℓ')
  isTransitive = (x y : Y) → ∥ φ.Rel x y ∥₁

  -- transversal of the orbit of x₀
  Transversal : Y → Type (ℓ-max ℓ ℓ')
  Transversal x₀ = Σ[ c ∈ (Y → ⟨ G ⟩) ] ((y : Y) → x₀ φ.◂ c y ≡ y)

-- semidirect product notation
infix 25 _⋊_

_⋊_ : (Y : Type ℓ') {G : Group ℓ} → Y ↶ G → Type (ℓ-max ℓ ℓ')
Y ⋊ φ = RightActionGroupoid φ

-- transversals compose with homomorphisms

compTransversal : {G : Group ℓ} {H : Group ℓ''} {Y : Type ℓ'} (f : GroupHom G H) (φ : Y ↶ H) {x₀ : Y}
  → Transversal (φ ↾ʳ f) x₀ → Transversal φ x₀
compTransversal f φ (c , c-path) = f .fst ∘ c , c-path

-- stabilisers

module _ {G : Group ℓ} {X : Type ℓ} (isSetX : isSet X) (φ : X ↶ G) where

  open GroupNotation G
  open RightAction φ using ( _◂_ )
  open isSubgroup
  private
    module φ = RightAction φ

  Stabiliser : X → Subgroup G
  Stabiliser x .fst g = (x ◂ g ≡ x) , isSetX _ _
  Stabiliser x .snd .id-closed = φ.◂Id x
  Stabiliser x .snd .op-closed {g} {h} p q =
    x ◂ (g · h)
      ≡⟨ φ.◂Assoc x g h ⟩
    (x ◂ g) ◂ h
      ≡⟨ ap (_◂ h) p ⟩
    x ◂ h
      ≡⟨ q ⟩
    x
      ∎
  Stabiliser x .snd .inv-closed {g} p = sym (ap (_◂ g ⁻¹ᵍ) p) ∙ φ.◂InvR x g
