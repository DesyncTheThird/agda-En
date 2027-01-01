module En.GroupAction.Wreath where

open import En.Prelude hiding ( _·_ ; Rel )
open import En.Prelude.Group
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import En.GroupoidQuotients.Properties using ( //-cong )
open import En.GroupAction.Right.Base
open import En.GroupAction.Left.Base hiding ( ▹Assoc ; ▹Id ; ▹InvR ; ▹InvL )
open import En.GroupAction.Power

-- wreath product groupoids

module _ {G : Group ℓ} {X : Type ℓ'} (φ : X ↶ G) (A : Type ℓ'') where

  open GroupNotation G
  private
    module φ = RightAction φ
    module A^ˡφ = LeftAction (A ^ˡ φ)

  -- orbits of the left power
  WreathRel : (X → A) → (X → A) → Type (ℓ-max ℓ (ℓ-max ℓ' ℓ''))
  WreathRel = A^ˡφ.Rel

  isTransWreathRel : BinaryRelation.isTrans WreathRel
  isTransWreathRel = A^ˡφ.isTransRel

  WreathGroupoid : Type (ℓ-max ℓ (ℓ-max ℓ' ℓ''))
  WreathGroupoid = G ⋉ (A ^ˡ φ)

infix 25 _≀_

_≀_ : {G : Group ℓ} {X : Type ℓ'} (A : Type ℓ'') → X ↶ G → Type (ℓ-max ℓ (ℓ-max ℓ' ℓ''))
A ≀ φ = WreathGroupoid φ A

-- change of group

module _ {G H : Group ℓ} {X : Type ℓ'} (f : GroupEquiv G H) (φ : X ↶ H) (A : Type ℓ'') where

  private
    module f = IsGroupHom (f .snd)
    module φ = RightAction φ
    module A^ˡφ = LeftAction (A ^ˡ φ)

  ≀-↾≃ : A ≀ φ ↾ʳ homᵍ f ≃ A ≀ φ
  ≀-↾≃ =
    //-cong (isTransWreathRel (φ ↾ʳ homᵍ f) A) (isTransWreathRel φ A)
      (Σ-cong-equiv-fst (GroupEquiv→Equiv f))
      λ { {c = w} (g , p) (h , q) →
          ΣPathP (f.pres· g h ,
            ⬭refl₀₁₁₀ p □∙₁□
              (⬭refl₀₁₁₀ (ap (–>ᵍ f g A^ˡφ.▹_) q) □∙₁□
                □-funExt λ x →
                  □-ap w (∙-fill₂₀₁₂ (ap (x φ.◂_) (f.pres· g h)) (φ.◂Assoc x (–>ᵍ f g) (–>ᵍ f h))))) }

-- relations act on positions

module Positions {G : Group ℓ} {X : Type ℓ'} (φ : X ↶ G) {A : Type ℓ''} where

  open GroupNotation G
  open RightAction φ using ( _◂_ )
  open LeftAction (A ^ˡ φ)
  private
    module φ = RightAction φ

  infixr 30 _∙ᵛ[_]_

  -- w can't be inferred so it's explicit
  _∙ᵛ[_]_ : {u v : X → A} → Rel u v → (w : X → A) → Rel v w → Rel u w
  _∙ᵛ[_]_ {u} {v} r w s = isTransRel u v w r s

  Pos : (X → A) → A → Type (ℓ-max ℓ' ℓ'')
  Pos w a = Σ[ z ∈ X ] a ≡ w z

  move : (w : X → A) {a : A} {y z : X} (p : a ≡ w y) (e : y ≡ z)
    → Path (Pos w a) (y , p) (z , p ∙ ap w e)
  move w p e = ΣPathP (e , ∙-fill₀₁₂₀ p (ap w e))

  at : {v : X → A} (w : X → A) → Rel v w → (y : X) → Pos w (v y)
  at w (g , H) y = y ◂ g , funExt⁻ H y

  infixr 25 _◃_

  _◃_ : {w : X → A} {a b : A} → a ≡ b → Pos w b → Pos w a
  p ◃ (z , q) = z , p ∙ q

  act : {v : X → A} (w : X → A) → Rel v w → {a : A} → Pos v a → Pos w a
  act w r (z , p) = p ◃ at w r z

  at-∙ : (u v w : X → A) (r : Rel u v) (s : Rel v w) (y : X)
    → at w (r ∙ᵛ[ w ] s) y ≡ act w s (at v r y)
  at-∙ u v w (g , H) (h , H') y =
    at w ((g , H) ∙ᵛ[ w ] (h , H')) y
      ≡⟨ ΣPathP (refl , assoc (funExt⁻ H y) (funExt⁻ H' (y ◂ g)) (ap w (sym (φ.◂Assoc y g h)))) ⟩
    (y ◂ (g · h) , (funExt⁻ H y ∙ funExt⁻ H' (y ◂ g)) ∙ ap w (sym (φ.◂Assoc y g h)))
      ≡⟨ sym (move w (funExt⁻ H y ∙ funExt⁻ H' (y ◂ g)) (sym (φ.◂Assoc y g h))) ⟩
    act w (h , H') (at v (g , H) y)
      ∎

  -- we need X to be a set
  at-ext : isSet X → {v : X → A} (w : X → A) (r s : Rel v w)
    → r .fst ≡ s .fst → ((y : X) → at w r y ≡ at w s y) → r ≡ s
  at-ext isSetX w r s ϕ h = ΣPathP (ϕ , □-funExt S)
    where
      S : (y : X) → Triangle₀₁₂₀ (funExt⁻ (r .snd) y) (ap w (ap (y ◂_) ϕ)) (funExt⁻ (s .snd) y)
      S y =
        tpt (λ e → Triangle₀₁₂₀ (funExt⁻ (r .snd) y) (ap w e) (funExt⁻ (s .snd) y))
          (isSetX (y ◂ r .fst) (y ◂ s .fst) (PathPΣ (h y) .fst) (ap (y ◂_) ϕ))
          (PathPΣ (h y) .snd)
