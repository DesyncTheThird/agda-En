module En.GroupAction.Base where

open import En.Prelude hiding ( _·_ ; Rel )
open import En.Prelude.Group
open import Cubical.HITs.SetTruncation as ST using ( ∥_∥₂ ; ∣_∣₂ ; squash₂ )
open import Cubical.HITs.SetQuotients as SQ using ( _/_ ; [_] )
open import Cubical.HITs.GroupoidQuotients as GQ using ( _//_ ; eq// )
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup
open import Cubical.Algebra.SymmetricGroup

-- right actions of a group on a type

record Action (G : Group ℓ) (Y : Type ℓ') : Type (ℓ-max ℓ ℓ') where
  constructor action
  open GroupNotation G
  infixl 20 _◂_
  field
    _◂_ : Y → ⟨ G ⟩ → Y
    ◂Assoc : (y : Y) (g h : ⟨ G ⟩) → y ◂ (g · h) ≡ (y ◂ g) ◂ h
    ◂IdR : (y : Y) → y ◂ 1g ≡ y

  ◂InvR : (y : Y) (g : ⟨ G ⟩) → (y ◂ g) ◂ g ⁻¹ᵍ ≡ y
  ◂InvR y g =
    (y ◂ g) ◂ g ⁻¹ᵍ
      ≡⟨ sym (◂Assoc y g (g ⁻¹ᵍ)) ⟩∙∙
    y ◂ (g · g ⁻¹ᵍ)
      ≡⟨ ap (y ◂_) (·InvR g) ⟩∙∙
    y ◂ 1g
      ≡⟨ ◂IdR y ⟩∙∙
    y
      ∎∙∙

  -- orbit relation

  Rel : Y → Y → Type (ℓ-max ℓ ℓ')
  Rel x y = Σ[ g ∈ ⟨ G ⟩ ] x ◂ g ≡ y

  infixr 30 _∙ᵃ_

  _∙ᵃ_ : {x y z : Y} → Rel x y → Rel y z → Rel x z
  _∙ᵃ_ {x} {y} {z} (g , p) (h , q) =
    g · h ,
      (x ◂ (g · h)
        ≡⟨ ◂Assoc x g h ⟩
      (x ◂ g) ◂ h
        ≡⟨ ap (_◂ h) p ⟩
      y ◂ h
        ≡⟨ q ⟩
      z
        ∎)

  isTransRel : BinaryRelation.isTrans Rel
  isTransRel _ _ _ = _∙ᵃ_

open Action public using ( ◂Assoc ; ◂IdR ; ◂InvR )

infix 20 _↶_

_↶_ : Type ℓ' → Group ℓ → Type (ℓ-max ℓ ℓ')
Y ↶ G = Action G Y

-- canonical action of an automorphism group

module _ (X : hSet ℓ) where

  open Action using ( _◂_ )

  infix 40 ↺_

  ↺_ : ⟨ X ⟩ ↶ SymGroup ⟨ X ⟩ (str X)
  ↺_ ._◂_ x e = –> e x
  ↺_ .◂Assoc x e f = refl
  ↺_ .◂IdR x = refl

↺Fin : (m : ℕ) → FS.Fin m ↶ FinSymGroup m
↺Fin m = ↺ (FS.Fin m , FS.isSetFin)

-- restriction along a homomorphism

module _ {G : Group ℓ} {H : Group ℓ''} {Y : Type ℓ'} (φ : Y ↶ H) (f : GroupHom G H) where

  open Action using ( _◂_ )
  private
    module φ = Action φ
    module f = IsGroupHom (f .snd)

  infixl 30 _↾_

  _↾_ : Y ↶ G
  _↾_ ._◂_ y g = y φ.◂ f .fst g
  _↾_ .◂Assoc y g h = ap (y φ.◂_) (f.pres· g h) ∙ φ.◂Assoc y _ _
  _↾_ .◂IdR y = ap (y φ.◂_) f.pres1 ∙ φ.◂IdR y

-- lift actions to functions

module _ {G : Group ℓ} {X : Type ℓ'} (A : Type ℓ'') (φ : X ↶ G) where

  open GroupNotation G
  open Action using ( _◂_ )
  private
    module φ = Action φ

  infix 30 _^_

  _^_ : (X → A) ↶ G
  _^_ ._◂_ v g x = v (x φ.◂ g ⁻¹ᵍ)
  _^_ .◂Assoc v g h = funExt λ x →
    ap (λ g → v (x φ.◂ g)) (invDistr g h) ∙ ap v (φ.◂Assoc x (inv h) (inv g))
  _^_ .◂IdR v = funExt λ x →
    (ap (λ g → v (x φ.◂ g)) inv1g) ∙ ap v (φ.◂IdR x)

module _ {G : Group ℓ} {Y : Type ℓ'} (φ : Y ↶ G) where

  private
    module φ = Action φ

  -- action groupoid

  ActionGroupoid : Type (ℓ-max ℓ ℓ')
  ActionGroupoid = Y // φ.isTransRel

  -- set of orbits
  OrbitSet : Type (ℓ-max ℓ ℓ')
  OrbitSet = Y / φ.Rel

  isSetOrbitSet : isSet OrbitSet
  isSetOrbitSet = SQ.squash/

  -- orbits are truncated action groupoid
  ∥ActionGroupoid∥₂≃OrbitSet : ∥ ActionGroupoid ∥₂ ≃ OrbitSet
  ∥ActionGroupoid∥₂≃OrbitSet = isoToEquiv (iso to from to-from from-to)
    where
      to : ∥ ActionGroupoid ∥₂ → OrbitSet
      to = ST.rec SQ.squash/
        (GQ.rec φ.isTransRel (isSet→isGroupoid SQ.squash/) [_] (SQ.eq/ _ _)
          λ _ _ → isSet→SquareP (λ _ _ → SQ.squash/) _ _ _ _)

      from : OrbitSet → ∥ ActionGroupoid ∥₂
      from = SQ.rec squash₂ (λ y → ∣ GQ.[ y ] ∣₂) λ _ _ r → ap ∣_∣₂ (eq// r)

      to-from : (x : OrbitSet) → to (from x) ≡ x
      to-from = SQ.elimProp (λ _ → SQ.squash/ _ _) λ _ → refl

      from-to : (x : ∥ ActionGroupoid ∥₂) → from (to x) ≡ x
      from-to = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
        (GQ.elimProp φ.isTransRel (λ _ → squash₂ _ _) λ _ → refl)

  -- transitive action
  isTransitive : Type (ℓ-max ℓ ℓ')
  isTransitive = (x y : Y) → ∥ φ.Rel x y ∥₁

  -- transversal of the orbit of x₀
  Transversal : Y → Type (ℓ-max ℓ ℓ')
  Transversal x₀ = Σ[ c ∈ (Y → ⟨ G ⟩) ] ((y : Y) → x₀ φ.◂ c y ≡ y)

-- transversals compose with homomorphisms

compTransversal : {G : Group ℓ} {H : Group ℓ''} {Y : Type ℓ'} (f : GroupHom G H) (φ : Y ↶ H) {x₀ : Y}
  → Transversal (φ ↾ f) x₀ → Transversal φ x₀
compTransversal f φ (c , c-path) = f .fst ∘ c , c-path

-- stabilisers

module _ {G : Group ℓ} {X : Type ℓ} (isSetX : isSet X) (φ : X ↶ G) where

  open GroupNotation G
  open Action φ using ( _◂_ )
  open isSubgroup
  private
    module φ = Action φ

  Stabiliser : X → Subgroup G
  Stabiliser x .fst g = (x ◂ g ≡ x) , isSetX _ _
  Stabiliser x .snd .id-closed = φ.◂IdR x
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

-- wreath product groupoids

module _ {G : Group ℓ} {X : Type ℓ'} (φ : X ↶ G) (A : Type ℓ'') where

  WreathRel : (X → A) → (X → A) → Type (ℓ-max ℓ (ℓ-max ℓ' ℓ''))
  WreathRel = Action.Rel (A ^ φ)

  WreathGroupoid : Type (ℓ-max ℓ (ℓ-max ℓ' ℓ''))
  WreathGroupoid = ActionGroupoid (A ^ φ)

infix 25 _≀_

_≀_ : {G : Group ℓ} {X : Type ℓ'} (A : Type ℓ'') → X ↶ G → Type (ℓ-max ℓ (ℓ-max ℓ' ℓ''))
A ≀ φ = WreathGroupoid φ A
