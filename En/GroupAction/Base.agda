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
open import En.GroupoidQuotients.Properties using ( //-cong )

-- right actions of a group on a type

record Action (G : Group ℓ) (Y : Type ℓ') : Type (ℓ-max ℓ ℓ') where
  constructor action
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

  infixr 30 _∙ᵃ_

  _∙ᵃ_ : {x y z : Y} → Rel x y → Rel y z → Rel x z
  _∙ᵃ_ {x} {y} {z} (g , p) (h , q) =
    g · h , ◂Assoc x g h ∙ ap (_◂ h) p ∙ q

  isTransRel : BinaryRelation.isTrans Rel
  isTransRel _ _ _ = _∙ᵃ_

open Action public using ( ◂Assoc ; ◂Id ; ◂InvR ; ◂InvL )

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
  ↺_ .◂Id x = refl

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
  _↾_ .◂Assoc y g h = ap (y φ.◂_) (f.pres· g h) ∙ φ.◂Assoc y (f .fst g) (f .fst h)
  _↾_ .◂Id y = ap (y φ.◂_) f.pres1 ∙ φ.◂Id y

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
    ap v (ap (x φ.◂_) (invDistr g h) ∙ φ.◂Assoc x (inv h) (inv g))
  _^_ .◂Id v = funExt λ x →
    ap v (ap (x φ.◂_) inv1g ∙ φ.◂Id x)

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

-- wreath product groupoids

module _ {G : Group ℓ} {X : Type ℓ'} (φ : X ↶ G) (A : Type ℓ'') where

  open GroupNotation G
  private
    module φ = Action φ

  -- Action.Rel (A ^ φ) but inverted to simplify coherence
  WreathRel : (X → A) → (X → A) → Type (ℓ-max ℓ (ℓ-max ℓ' ℓ''))
  WreathRel v w = Σ[ g ∈ ⟨ G ⟩ ] ((x : X) → v x ≡ w (x φ.◂ g))

  isTransWreathRel : BinaryRelation.isTrans WreathRel
  isTransWreathRel u v w (g , p) (h , q) =
    g · h , λ x → p x ∙ q (x φ.◂ g) ∙ ap w (sym (φ.◂Assoc x g h))

  WreathGroupoid : Type (ℓ-max ℓ (ℓ-max ℓ' ℓ''))
  WreathGroupoid = (X → A) // isTransWreathRel

  -- equivalent to ActionGroupoid (A ^ φ) assuming X is a set
  module _ (isSetX : isSet X) where

    private
      module A^φ = Action (A ^ φ)

    WreathRel≃ : {v w : X → A} → WreathRel v w ≃ A^φ.Rel v w
    WreathRel≃ {v} {w} = Σ-cong-equiv-snd λ g → isoToEquiv (iso (to g) (from g) (to-from g) (from-to g))
      where
        to : (g : ⟨ G ⟩) → ((x : X) → v x ≡ w (x φ.◂ g)) → (λ x → v (x φ.◂ g ⁻¹ᵍ)) ≡ w
        to g p = funExt λ x → p (x φ.◂ g ⁻¹ᵍ) ∙ ap w (φ.◂InvL x g)

        from : (g : ⟨ G ⟩) → (λ x → v (x φ.◂ g ⁻¹ᵍ)) ≡ w → (x : X) → v x ≡ w (x φ.◂ g)
        from g q x = ap v (sym (φ.◂InvR x g)) ∙ funExt⁻ q (x φ.◂ g)

        to-from : (g : ⟨ G ⟩) (q : (λ x → v (x φ.◂ g ⁻¹ᵍ)) ≡ w) → to g (from g q) ≡ q
        to-from g q = ap funExt (funExt λ x →
          (λ i → (ap v (S x i) ∙ funExt⁻ q (φ.◂InvL x g i)) ∙ ap w (λ j → φ.◂InvL x g (i ∨ j)))
          ∙ sym (rUnit _) ∙ sym (lUnit _))
          where
            S : (x : X) → PathP (λ i → x φ.◂ g ⁻¹ᵍ ≡ φ.◂InvL x g i φ.◂ g ⁻¹ᵍ) (sym (φ.◂InvR (x φ.◂ g ⁻¹ᵍ) g)) refl
            S x = isProp→PathP (λ i → isSetX _ _) _ _

        from-to : (g : ⟨ G ⟩) (p : (x : X) → v x ≡ w (x φ.◂ g)) → from g (to g p) ≡ p
        from-to g p = funExt λ x →
          (λ i → ap v (λ j → φ.◂InvR x g (i ∨ ~ j)) ∙ p (φ.◂InvR x g i) ∙ ap w (S x i))
          ∙ sym (lUnit _) ∙ sym (rUnit _)
          where
            S : (x : X) → PathP (λ i → φ.◂InvR x g i φ.◂ g ≡ x φ.◂ g) (φ.◂InvL (x φ.◂ g) g) refl
            S x = isProp→PathP (λ i → isSetX _ _) _ _

    WreathRel≃-∙ : {u v w : X → A} (r : WreathRel u v) (s : WreathRel v w)
      → –> (WreathRel≃ {u} {w}) (isTransWreathRel u v w r s)
      ≡ A^φ.isTransRel u v w (–> (WreathRel≃ {u} {v}) r) (–> (WreathRel≃ {v} {w}) s)
    WreathRel≃-∙ {u} {v} {w} (g , p) (h , q) = ΣPathP (refl , ap funExt (funExt λ x → sym (Triangle₀₂₂₁→compPath (T x))))
      where
        module _ (x : X) where
          y = x φ.◂ (g · h) ⁻¹ᵍ
          z = x φ.◂ h ⁻¹ᵍ
          α : y ≡ z φ.◂ g ⁻¹ᵍ
          α = ap (x φ.◂_) (invDistr g h) ∙ φ.◂Assoc x (h ⁻¹ᵍ) (g ⁻¹ᵍ)
          a = sym (φ.◂Assoc y g h)
          b = φ.◂InvL x (g · h)
          S₁ : Square (ap (φ._◂ g) α ∙ φ.◂InvL z g) (φ.◂InvL z g) (ap (φ._◂ g) α) refl
          S₁ = isProp→PathP (λ i → isSetX _ _) _ _
          S₂ : Square a (φ.◂InvL x h) (λ i → S₁ i i φ.◂ h) b
          S₂ = isProp→PathP (λ i → isSetX _ _) _ _
          T : Triangle₀₂₂₁
                (ap u α)
                ((p (z φ.◂ g ⁻¹ᵍ) ∙ ap v (φ.◂InvL z g)) ∙ q z ∙ ap w (φ.◂InvL x h))
                ((p y ∙ q (y φ.◂ g) ∙ ap w a) ∙ ap w b)
          T = (λ i → (compPath-filler (p (α i)) (ap v (S₁ i)) i ∙ q (S₁ i i) ∙ ap w (S₂ i)) ∙ ap w (⬭refl₀₁₁₁ b i))
            ▷ sym (rUnit _)

    WreathGroupoid≃ActionGroupoid[A^φ] : WreathGroupoid ≃ ActionGroupoid (A ^ φ)
    WreathGroupoid≃ActionGroupoid[A^φ] =
      //-cong isTransWreathRel A^φ.isTransRel
        (λ {v} {w} → WreathRel≃ {v} {w})
        (λ {u} {v} {w} → WreathRel≃-∙ {u} {v} {w})

infix 25 _≀_

_≀_ : {G : Group ℓ} {X : Type ℓ'} (A : Type ℓ'') → X ↶ G → Type (ℓ-max ℓ (ℓ-max ℓ' ℓ''))
A ≀ φ = WreathGroupoid φ A
