module En.YB.Free where

open import En.Prelude
open import Cubical.Data.Unit renaming (Unit to 𝟙)
open import En.SList.Base
open import En.SList.0Cells
open import En.YB.Base hiding ( _▸*_ )
open import En.YB.Properties
open import En.Free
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

      Hom : (SList A → C) → Type _
      Hom = YBActHom SListYBAct C*

  module _ (w : C) where

    ▸*-hom : SL.Hom (_▸* w)
    ▸*-hom .-▸ x xs = refl
    ▸*-hom .-σ x y xs = ⬡refl (σ x y (xs ▸* w))

  private
    _♯' : C → Σ (SList A → C) SL.Hom
    w ♯' = _▸* w , ▸*-hom w

    ♯'♭ : (g : Σ (SList A → C) SL.Hom) → (g .fst nil) ♯' ≡ g
    ♯'♭ (g , hg) = sym λ i → (λ xs → H xs i) ,
      YBActHomSq→PathP {h = hg} {k = ▸*-hom (g nil)} {θ = H} (λ x xs → flipSquare (△∙→△₀₁₂₂ refl)) i
      where
        H : (xs : SList A) → g xs ≡ xs ▸* g nil
        H = SListRecPaths.rec g (_▸* g nil) refl (λ x → -▸*∷ hg x) (λ x y → -▸*-swap hg x y) isGpd

  univ : isEquiv (λ (g : Σ (SList A → C) SL.Hom) → g .fst ∘ (λ (_ : 𝟙) → nil))
  univ = isoToIsEquiv (iso _ (λ w → w tt ♯') (λ _ → refl) ♯'♭)

  open Universal SL.Hom (λ _ → nil) univ public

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


module _ {ℓA ℓB ℓC} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
  {B* : YBAct A B} {C* : YBAct A C} {f g : B → C} where

  private
    module B = YBAct▸* B*
    module C where
      open YBAct C* public
      open YBAct▸* C* public
    module FB = Free B*
    module FC = Free C*

  -▸*-sq : (h : YBActHom B* C* f) (k : YBActHom B* C* g) (θ : (w : B) → f w ≡ g w)
    → YBActHomSq h k θ → (xs : SList A) (w : B)
    → Square (θ (xs B.▸* w)) (ap (xs C.▸*_) (θ w)) (-▸* h xs w) (-▸* k xs w)
  -▸*-sq h k θ H xs w = flipSquare (FC.2-Hom-□ YBActHomSq YBActHomSq→PathP
    {h₀ = compYBActHom (FB.▸*-hom w) h} {FC.▸*-hom (f w)} {compYBActHom (FB.▸*-hom w) k} {FC.▸*-hom (g w)}
    (-▸*-cell h) (-▸*-cell k) θ-cell ▸*-cell
    (λ _ → □≡ (sym (-▸*-nil h w)) refl (sym (-▸*-nil k w)) refl (λ i j → θ w i)) xs)
    where
      -▸*-cell : {φ : B → C} (h : YBActHom B* C* φ)
        → YBActHomSq (compYBActHom (FB.▸*-hom w) h) (FC.▸*-hom (φ w)) (λ xs → -▸* h xs w)
      -▸*-cell h x xs = flipSquare (□≡ (lUnit _) refl refl (sym (-▸*-cons h x xs w)) (△∙→△₀₁₂₂ refl))
      θ-cell : YBActHomSq (compYBActHom (FB.▸*-hom w) h) (compYBActHom (FB.▸*-hom w) k) (λ xs → θ (xs B.▸* w))
      θ-cell x xs = flipSquare (□≡ (lUnit _) refl (lUnit _) refl (flipSquare (H x (xs B.▸* w))))
      ▸*-cell : YBActHomSq (FC.▸*-hom (f w)) (FC.▸*-hom (g w)) (λ xs → ap (xs C.▸*_) (θ w))
      ▸*-cell x xs i j = x C.▸ xs C.▸* θ w j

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

  module _ (X : Type ℓ') (is-groupoid* : isGroupoid X) where

    SWriterAct : YBAct A (SWriter X)
    SWriterAct = ⊗YBAct X is-groupoid* SListYBAct

    η : X → SWriter X
    η x = (nil , x)

    module FreeSWriter {ℓ'' : Level} {Y : Type ℓ''} (Y* : YBAct A Y) where

      private
        module FY = Free Y*
        module CP = Copower X is-groupoid* SListYBAct Y*

      univ : isEquiv (λ (g : Σ (SWriter X → Y) (YBActHom SWriterAct Y*)) → g .fst ∘ η)
      univ = isoToIsEquiv (iso _ (λ f → (λ x → FY._♯ (λ _ → f x)) CP.♯) (λ _ → refl)
        λ g → ap CP._♯ (funExt λ x → FY.♯♭ ((g CP.♭) x)))

      open Universal (YBActHom SWriterAct Y*) η univ public

    isFreeSWriter : isFree (YBActStructure A (ℓ-max ℓ ℓ')) SWriterAct η
    isFreeSWriter Y* = FreeSWriter.univ Y*

open Free public
