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

  -- composition of relations, w can't be inferred so it's explicit
  _∙ᵛ[_]_ : {u v : X → A} → Rel u v → (w : X → A) → Rel v w → Rel u w
  _∙ᵛ[_]_ {u} {v} r w s = isTransRel u v w r s

  infix 4 _∋_

  -- positions of w labelled a
  _∋_ : (X → A) → A → Type (ℓ-max ℓ' ℓ'')
  w ∋ a = Σ[ z ∈ X ] a ≡ w z

  -- moving a position along a path
  move : (w : X → A) {a : A} {y z : X} (p : a ≡ w y) (e : y ≡ z)
    → Path (w ∋ a) (y , p) (z , p ∙ ap w e)
  move w p e = ΣPathP (e , ∙-fill₀₁₂₀ p (ap w e))

  infixl 20 _◂[_]_ _◂ᵛ[_]_

  -- a relation into w acts on a position
  _◂[_]_ : {v : X → A} (y : X) (w : X → A) → Rel v w → w ∋ v y
  y ◂[ w ] (g , H) = y ◂ g , funExt⁻ H y

  infixr 25 _◃_

  -- relabelling a position
  _◃_ : {w : X → A} {a b : A} → a ≡ b → w ∋ b → w ∋ a
  p ◃ (z , q) = z , p ∙ q

  -- a relation into w acts on a labelled position
  _◂ᵛ[_]_ : {v : X → A} {a : A} → v ∋ a → (w : X → A) → Rel v w → w ∋ a
  (z , p) ◂ᵛ[ w ] r = p ◃ (z ◂[ w ] r)

  ◂[]-∙ : (u v w : X → A) (r : Rel u v) (s : Rel v w) (y : X)
    → y ◂[ w ] (r ∙ᵛ[ w ] s) ≡ (y ◂[ v ] r) ◂ᵛ[ w ] s
  ◂[]-∙ u v w (g , H) (h , H') y =
    y ◂[ w ] ((g , H) ∙ᵛ[ w ] (h , H'))
      ≡⟨ ΣPathP (refl , assoc (funExt⁻ H y) (funExt⁻ H' (y ◂ g)) (ap w (sym (φ.◂Assoc y g h)))) ⟩
    (y ◂ (g · h) , (funExt⁻ H y ∙ funExt⁻ H' (y ◂ g)) ∙ ap w (sym (φ.◂Assoc y g h)))
      ≡⟨ sym (move w (funExt⁻ H y ∙ funExt⁻ H' (y ◂ g)) (sym (φ.◂Assoc y g h))) ⟩
    (y ◂[ v ] (g , H)) ◂ᵛ[ w ] (h , H')
      ∎

  ◃-◂ᵛ[] : {v : X → A} (w : X → A) (r : Rel v w) {a b : A} (p : a ≡ b) (t : v ∋ b)
    → (p ◃ t) ◂ᵛ[ w ] r ≡ p ◃ (t ◂ᵛ[ w ] r)
  ◃-◂ᵛ[] w r p (z , q) = ΣPathP (refl , sym (assoc p q (funExt⁻ (r .snd) z)))

  ◂ᵛ[]-pt : {v : X → A} (w : X → A) (r : Rel v w) (y : X)
    → (y , refl) ◂ᵛ[ w ] r ≡ y ◂[ w ] r
  ◂ᵛ[]-pt w r y = ΣPathP (refl , sym (lUnit (funExt⁻ (r .snd) y)))

  ◂ᵛ[]-∙ : (u v w : X → A) (r : Rel u v) (s : Rel v w) {a : A} (t : u ∋ a)
    → t ◂ᵛ[ w ] (r ∙ᵛ[ w ] s) ≡ (t ◂ᵛ[ v ] r) ◂ᵛ[ w ] s
  ◂ᵛ[]-∙ u v w r s (z , p) =
    p ◃ (z ◂[ w ] (r ∙ᵛ[ w ] s))
      ≡⟨ ap (p ◃_) (◂[]-∙ u v w r s z) ⟩
    p ◃ ((z ◂[ v ] r) ◂ᵛ[ w ] s)
      ≡⟨ sym (◃-◂ᵛ[] w s p (z ◂[ v ] r)) ⟩
    (p ◃ (z ◂[ v ] r)) ◂ᵛ[ w ] s
      ∎

  -- some notation: t walks along r to t'
  record Walk {u : X → A} (w : X → A) {a : A} (t : u ∋ a) (r : Rel u w) (t' : w ∋ a) : Type (ℓ-max ℓ' ℓ'') where
    constructor walk
    field
      path : t ◂ᵛ[ w ] r ≡ t'

  open Walk public

  infix 0 _⋈_
  infix 1 walk[_]_
  infixr 2 walk-step walk-end

  walk[_]_ : {u : X → A} (w : X → A) {a : A} {t : u ∋ a} {r : Rel u w} {t' : w ∋ a}
    → Walk w t r t' → Walk w t r t'
  walk[ w ] W = W

  walk-end : {u w : X → A} {a : A} (t : u ∋ a) (r : Rel u w) (t' : w ∋ a)
    → t ◂ᵛ[ w ] r ≡ t' → Walk w t r t'
  walk-end t r t' e = walk e

  walk-step : {u v w : X → A} {a : A} (t : u ∋ a) (r : Rel u v) {s : Rel v w} {t' : v ∋ a} {t'' : w ∋ a}
    → Walk w t' s t'' → t ◂ᵛ[ v ] r ≡ t' → Walk w t (r ∙ᵛ[ w ] s) t''
  walk-step {u} {v} {w} t r {s} W e .path = ◂ᵛ[]-∙ u v w r s t ∙ ap (_◂ᵛ[ w ] s) e ∙ W .path

  syntax walk-end t r t' e = t ◂⟨ r ∣ e ⟩∎ t'
  syntax walk-step t r W e = t ◂⟨ r ∣ e ⟩ W

  -- two walks to the same position
  _⋈_ : {u w : X → A} {a : A} {t : u ∋ a} {r s : Rel u w} {t' : w ∋ a}
    → Walk w t r t' → Walk w t s t' → t ◂ᵛ[ w ] r ≡ t ◂ᵛ[ w ] s
  W ⋈ W' = W .path ∙ sym (W' .path)

  -- we need X to be a set
  ◂[]-ext : isSet X → {v : X → A} (w : X → A) (r s : Rel v w)
    → r .fst ≡ s .fst → ((y : X) → y ◂[ w ] r ≡ y ◂[ w ] s) → r ≡ s
  ◂[]-ext isSetX w r s ϕ h = ΣPathP (ϕ , □-funExt S)
    where
      S : (y : X) → Triangle₀₁₂₀ (funExt⁻ (r .snd) y) (ap w (ap (y ◂_) ϕ)) (funExt⁻ (s .snd) y)
      S y =
        apd snd (h y) □∙₁⬭
          ap (ap w) (isSetX (y ◂ r .fst) (y ◂ s .fst) (ap fst (h y)) (ap (y ◂_) ϕ))

  ◂ᵛ[]-ext : isSet X → {v : X → A} (w : X → A) (r s : Rel v w)
    → r .fst ≡ s .fst → ((y : X) → (y , refl) ◂ᵛ[ w ] r ≡ (y , refl) ◂ᵛ[ w ] s) → r ≡ s
  ◂ᵛ[]-ext isSetX w r s ϕ h =
    ◂[]-ext isSetX w r s ϕ λ y →
      y ◂[ w ] r
        ≡⟨ sym (◂ᵛ[]-pt w r y) ⟩
      (y , refl) ◂ᵛ[ w ] r
        ≡⟨ h y ⟩
      (y , refl) ◂ᵛ[ w ] s
        ≡⟨ ◂ᵛ[]-pt w s y ⟩
      y ◂[ w ] s
        ∎
