module En.YB.Free where

open import En.Prelude
open import Cubical.Data.Sum
open import Cubical.Data.Unit renaming (Unit to 𝟙)
open import En.SList.Base
open import En.SList.0Cells
open import En.YB.Base hiding ( _▸*_ ; YBActHom )
import En.YB.Base as Base
open import En.YB.Properties using ( -▸*∷ ; -▸*-swap ; -▸* )
open import En.YB.Swap using ( module Swap )
open import En.YB.Braid using ( module Braid )

module Free {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} (C* : YBAct A C) where

  open YBAct C*
  open YBAct▸* C*
  open Swap C*
  open Braid C*

  private
    module SL where
      open Swap (SListYBAct {A = A}) public
      open Braid (SListYBAct {A = A}) public using ( σ▸*-cons-fill )

      YBActHom : (SList A → C) → Type _
      YBActHom = Base.YBActHom SListYBAct C*

  module _ (w : C) where

    ▸*-hom : SL.YBActHom (_▸* w)
    ▸*-hom .-▸ x xs = refl
    ▸*-hom .-σ x y xs = ⬡refl (σ x y (xs ▸* w))

  _♯ : C → Σ (SList A → C) SL.YBActHom
  w ♯ = _▸* w , ▸*-hom w

  _♭ : Σ (SList A → C) SL.YBActHom → C
  g ♭ = g .fst nil

  ♭♯ : (w : C) → (w ♯) ♭ ≡ w
  ♭♯ w = refl

  module _ {f g : SList A → C} (hf : SL.YBActHom f) (hg : SL.YBActHom g) where

    hom≡ : (H : (xs : SList A) → f xs ≡ g xs)
      → ((x : A) (xs : SList A) → Square (hf .-▸ x xs) (hg .-▸ x xs) (H (x :: xs)) (ap (x ▸_) (H xs)))
      → Path (Σ (SList A → C) SL.YBActHom) (f , hf) (g , hg)
    hom≡ H N i .fst xs = H xs i
    hom≡ H N i .snd .-▸ x xs = N x xs i
    hom≡ H N i .snd .-σ =
      isProp→PathP
        {B = λ i → (x y : A) (v : SList A)
          → Hexagon (N x (y :: v) i) (ap (x ▸_) (N y v i)) (σ x y (H v i))
                    (ap (y ▸_) (N x v i)) (N y (x :: v) i) (ap (λ xs → H xs i) (swap x y v))}
        (λ i → isPropΠ3 λ _ _ _ → isGroupoid→isPropHexagon isGpd)
        (hf .-σ) (hg .-σ) i

  ♯♭ : (g : Σ (SList A → C) SL.YBActHom) → (g ♭) ♯ ≡ g
  ♯♭ (g , hg) = sym (hom≡ hg (▸*-hom (g nil)) H (λ x xs → △∙→△₀₁₂₂ refl))
    where
      H : (xs : SList A) → g xs ≡ xs ▸* g nil
      H = SListRecPaths.rec g (_▸* g nil) refl (λ x → -▸*∷ hg x) (λ x y → -▸*-swap hg x y) isGpd

  univ : isEquiv _♭
  univ = isoToIsEquiv (iso _♭ _♯ ♭♯ ♯♭)

  opaque
    --                  b₁ ──σ▸* x ys (v ▸* w)──→ c₂
    --                  ↑                         ↑
    -- x ▸ ▸*-++ ys v w │            □            │ ▸*-++ ys (x :: v) w
    --                  │                         │
    --                  a₀ ───σ▸* x ys v ▸* w───→ d₃
    --
    ▸*-++-σ▸* : (x : A) (ys v : SList A) (w : C)
      → Square (ap (x ▸_) (▸*-++ ys v w)) (▸*-++ ys (x :: v) w)
               (ap (_▸* w) (SL.σ▸* x ys v)) (σ▸* x ys (v ▸* w))
    ▸*-++-σ▸* x ys v w =
      SListRecSquares.rec (λ ys → ap (x ▸_) (▸*-++ ys v w)) (λ ys → ▸*-++ ys (x :: v) w)
        (λ ys → ap (_▸* w) (SL.σ▸* x ys v)) (λ ys → σ▸* x ys (v ▸* w))
        (□≡ refl (sym (σ▸*-nil x (v ▸* w))) refl (sym (ap (ap (_▸* w)) (SL.σ▸*-nil x v))) refl)
        (λ z {ys} S →
          --                      b₁' ────────σ▸* x (z :: ys) (v ▸* w)─────────→ c₂'
          --                      ↑  ^                                          /↑
          --                      │   (σ x z (ys ▸* v ▸* w))⁻¹                 / │
          --                      │    \                  □                   /  │
          --                      │     \                                    /   │
          --                      │      \                                  /    │
          --                      │       \                                /     │
          --                      │        b₁ ──z ▸ σ▸* x ys (v ▸* w)──→ c₂      │
          --                      │        ↑                             ↑       │
          --                      │        │ z ▸ x ▸ ▸*-++ ys v w        │       │
          -- x ▸ z ▸ ▸*-++ ys v w │   □    │              □              │   □   │ z ▸ ▸*-++ ys (x :: v) w
          --                      │        │     z ▸ ▸*-++ ys (x :: v) w │       │
          --                      │        │                             │       │
          --                      │        a₀ ───z ▸ σ▸* x ys v ▸* w───→ d₃      │
          --                      │       /                                \     │
          --                      │      /                                  \    │
          --                      │     /                 □                  \   │
          --                      │    /                                      \  │
          --                      │   (σ x z ((ys ++ v) ▸* w))⁻¹               \ │
          --                      │  v                                          \│
          --                      a₀' ─────────σ▸* x (z :: ys) v ▸* w──────────→ d₃'
          --
          □-slide (□worm (□-symⱼ (homotopyNaturalSq' (σ x z) (▸*-++ ys v w)))
                         (σ▸*-cons-fill x z ys (v ▸* w))
                         (⬭refl₀₀₁₁ (ap (z ▸_) (▸*-++ ys (x :: v) w)))
                         (□-ap (_▸* w) (SL.σ▸*-cons-fill x z ys v)))
                  (□-ap (z ▸_) S))
        isGpd ys

open Free public

record SListAlg {ℓ ℓ'} (A : Type ℓ) (C : Type ℓ') : Type (ℓ-max ℓ ℓ') where
  infixr 5 _▸_
  field
    ε : C
    _▸_ : A → C → C
    σ : (x y : A) (w : C) → x ▸ y ▸ w ≡ y ▸ x ▸ w
    σ² : (x y : A) (w : C) → σ x y w ≡ sym (σ y x w)
    yb : (x y z : A) (w : C)
      → Hexagon (σ x y (z ▸ w)) (ap (y ▸_) (σ x z w)) (σ y z (x ▸ w))
          (ap (z ▸_) (σ x y w)) (σ x z (y ▸ w)) (ap (x ▸_) (σ y z w))
    isGpd : isGroupoid C

SListAlg≃×YBAct : ∀ {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} → SListAlg A C ≃ C × YBAct A C
SListAlg≃×YBAct {A = A} {C = C} = isoToEquiv i
  where
    open Iso
    open SListAlg
    open YBAct
    i : Iso (SListAlg A C) (C × YBAct A C)
    i .fun alg = alg.ε , C*
      where
        module alg = SListAlg alg
        C* : YBAct A C
        C* ._▸_ = alg._▸_
        C* .σ = alg.σ
        C* .σ² = alg.σ²
        C* .yb = alg.yb
        C* .isGpd = alg.isGpd
    i .inv (w , C*) = alg
      where
        module C = YBAct C*
        alg : SListAlg A C
        alg .ε = w
        alg ._▸_ = C._▸_
        alg .σ = C.σ
        alg .σ² = C.σ²
        alg .yb = C.yb
        alg .isGpd = C.isGpd
    i .sec _ = refl
    i .ret _ = refl


module _ {ℓ ℓ' : Level} {A : Type ℓ} where
  SWriter : Type ℓ' → Type (ℓ-max ℓ ℓ')
  SWriter X = SList A × X

  open YBAct
  module _ (X : Type ℓ') (is-groupoid* : isGroupoid X) where
    SWriterAct : YBAct A (SWriter X)
    SWriterAct ._▸_ a (as , x) = a :: as , x
    SWriterAct .σ a b (as , x) i = (swap a b as i , x)
    SWriterAct .σ² a b (as , x) i j = (swap² a b as i j) , x
    SWriterAct .yb a b c (as , x) .Hexagon.⬡₌ i = (⬡₌ a b c as i , x)
    SWriterAct .yb a b c (as , x) .Hexagon.⬡₁ i j = (⬡₁ a b c as i j , x)
    SWriterAct .yb a b c (as , x) .Hexagon.⬡₂ i j = (⬡₂ a b c as i j , x)
    SWriterAct .isGpd = isOfHLevel× 3 is-groupoid is-groupoid*

    η : X → SWriter X
    η x = (nil , x)

    open Base
    module _ {ℓ'' : Level} {Y : Type ℓ''} (Y* : YBAct A Y) where
      module Y = YBAct▸* Y*
      ♭ : Σ (SWriter X → Y) (YBActHom SWriterAct Y*) → X → Y
      ♭ (f , _) x = f (η x)

      ♯-fun : (X → Y) → SWriter X → Y
      ♯-fun f (as , x) = as Y.▸* (f x)

      ♯-hom : (f : X → Y) → YBActHom SWriterAct Y* (♯-fun f)
      ♯-hom f .-▸ _ _ = refl
      ♯-hom f .-σ a b (as , x) = ⬡refl (σ Y* a b (as Y.▸* f x))

      ♯ : (X → Y) → Σ (SWriter X → Y) (YBActHom SWriterAct Y*)
      ♯ f = ♯-fun f , ♯-hom f

module _ {ℓ'' : Level} {A : Type ℓ} {C : Type ℓ'} (is-groupoid* : isGroupoid C) where
  YBAct-lift : (YBAct A C) → YBAct (SList A) C
  YBAct-lift 𝔞 = sorry -- TODO: YBAct-lift via ♯ C
