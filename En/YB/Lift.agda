module En.YB.Lift where

open import En.Prelude
open import En.SList.Base
open import En.YB.Base hiding ( _▸*_ )
open import En.YB.Properties
open import En.YB.Swap using ( module Swap )
open import En.YB.Braid using ( module Braid )
open import En.YB.Free

module _ {ℓA ℓC ℓD} {A : Type ℓA} {C : Type ℓC} {D : Type ℓD}
  {C* : YBAct A C} {D* : YBAct A D} {f : C → D} (h : YBActHom C* D* f) where

  private
    module C where
      open YBAct C* public
      open YBAct▸* C* public
      open Swap C* public
      open Braid C* public
    module D where
      open YBAct D* public
      open YBAct▸* D* public
      open Swap D* public
      open Braid D* public

  -▸*-comm : {φ : C → C} {ψ : D → D} (e : YBActHom C* C* φ) (e' : YBActHom D* D* ψ)
    (θ : (w : C) → f (φ w) ≡ ψ (f w)) → YBActHomSq (compYBActHom e h) (compYBActHom h e') θ
    → (xs : SList A) (w : C)
    → Square (θ (xs C.▸* w)) (ap (xs D.▸*_) (θ w))
             (ap f (-▸* e xs w) ∙ -▸* h xs (φ w)) (ap ψ (-▸* h xs w) ∙ -▸* e' xs (f w))
  -▸*-comm e e' θ Θ xs w =
    □≡ refl (-▸*-compYBActHom h e' xs w) refl (-▸*-compYBActHom e h xs w)
      (-▸*-sq (compYBActHom e h) (compYBActHom h e') θ Θ xs w)

  --                   x ▸ f (ys ▸* w) ──ap (x D.▸_) (-▸* h ys w)──→ x ▸ ys ▸* f w
  --                  ^                                                           \
  --                 h .-▸ x (ys C.▸* w)                                           D.σ▸* x ys (f w)
  --                /                                                               v
  -- f (x ▸ ys ▸* w)                         ⬡                                       ys ▸* x ▸ f w
  --                \                                                               ^
  --                 ap f (C.σ▸* x ys w)                                           ap (ys D.▸*_) (h .-▸ x w)
  --                  v                                                           /
  --                   f (ys ▸* x ▸ w) ────-▸* h ys (x C.▸ w)────→ ys ▸* f (x ▸ w)
  --
  -▸*-σ▸* : (x : A) (ys : SList A) (w : C)
    → Hexagon (h .-▸ x (ys C.▸* w)) (ap (x D.▸_) (-▸* h ys w)) (D.σ▸* x ys (f w))
              (ap (ys D.▸*_) (h .-▸ x w)) (-▸* h ys (x C.▸ w)) (ap f (C.σ▸* x ys w))
  -▸*-σ▸* x ys w = ⬡₀₁₃₄→⬡ (□≡ refl (ap (ap (x D.▸_) (-▸* h ys w) ∙_) (D.-▸*-▸-hom x ys (f w))) refl
    (ap (λ p → ap f p ∙ -▸* h ys (x C.▸ w)) (C.-▸*-▸-hom x ys w))
    (-▸*-comm (C.▸-hom x) (D.▸-hom x) (h .-▸ x) (λ y v → ⬡→⬡₀₁₃₄ (h .-σ x y v)) ys w))

  --                     xs ▸* f (ys ▸* w) ──ap (xs D.▸*_) (-▸* h ys w)──→ xs ▸* ys ▸* f w
  --                    ^                                                                 \
  --                   -▸* h xs (ys C.▸* w)                                                D.β▸* xs ys (f w)
  --                  /                                                                     v
  -- f (xs ▸* ys ▸* w)                           ⬡                                           ys ▸* xs ▸* f w
  --                  \                                                                     ^
  --                   ap f (C.β▸* xs ys w)                                                ap (ys D.▸*_) (-▸* h xs w)
  --                    v                                                                 /
  --                     f (ys ▸* xs ▸* w) ────-▸* h ys (xs C.▸* w)────→ ys ▸* f (xs ▸* w)
  --
  -▸*-β▸* : (xs ys : SList A) (w : C)
    → Hexagon (-▸* h xs (ys C.▸* w)) (ap (xs D.▸*_) (-▸* h ys w)) (D.β▸* xs ys (f w))
              (ap (ys D.▸*_) (-▸* h xs w)) (-▸* h ys (xs C.▸* w)) (ap f (C.β▸* xs ys w))
  -▸*-β▸* xs ys w = ⬡₅₄₂₁→⬡ (□≡ refl (ap (ap (ys D.▸*_) (-▸* h xs w) ∙_) (D.-▸*-σ▸*-hom xs ys (f w))) refl
    (ap (λ p → ap f p ∙ -▸* h xs (ys C.▸* w)) (C.-▸*-σ▸*-hom xs ys w))
    (-▸*-comm (C.σ▸*-hom ys) (D.σ▸*-hom ys) (-▸* h ys) (λ x v → ⬡→⬡₅₄₂₁ (-▸*-σ▸* x ys v)) xs w))

module _ {ℓA ℓC} {A : Type ℓA} {C : Type ℓC} (C* : YBAct A C) where

  open YBAct C*
  open YBAct▸* C*
  open Braid C*

  opaque
    yb▸*▸* : (xs ys zs : SList A) (w : C)
      → Hexagon (β▸* xs ys (zs ▸* w)) (ap (ys ▸*_) (β▸* xs zs w)) (β▸* ys zs (xs ▸* w))
                (ap (zs ▸*_) (β▸* xs ys w)) (β▸* xs zs (ys ▸* w)) (ap (xs ▸*_) (β▸* ys zs w))
    yb▸*▸* xs ys zs w =
      ⬡→⬡₂₃₄₅₀₁ (⬡≡ (-▸*-σ▸*-hom xs zs (ys ▸* w)) (ap (ap (xs ▸*_)) (-▸*-σ▸*-hom ys zs w)) refl
                    (ap (ap (ys ▸*_)) (-▸*-σ▸*-hom xs zs w)) (-▸*-σ▸*-hom ys zs (xs ▸* w)) refl
                    (-▸*-β▸* (σ▸*-hom zs) xs ys w))

  ▸*YBAct : YBAct (SList A) C
  ▸*YBAct .YBAct._▸_ = _▸*_
  ▸*YBAct .YBAct.σ = β▸*
  ▸*YBAct .YBAct.σ² = β▸*²
  ▸*YBAct .YBAct.yb = yb▸*▸*
  ▸*YBAct .YBAct.isGpd = isGpd

module _ {ℓA ℓC ℓD} {A : Type ℓA} {C : Type ℓC} {D : Type ℓD}
  {C* : YBAct A C} {D* : YBAct A D} {f : C → D} where

  ▸*YBActHom : YBActHom C* D* f → YBActHom (▸*YBAct C*) (▸*YBAct D*) f
  ▸*YBActHom h .-▸ = -▸* h
  ▸*YBActHom h .-σ = -▸*-β▸* h

module _ {ℓA ℓC} {A : Type ℓA} {C : Type ℓC} (C* : YBAct A C) where

  ▸*YBActHom-idYBActHom : ▸*YBActHom (idYBActHom C*) ≡ idYBActHom (▸*YBAct C*)
  ▸*YBActHom-idYBActHom = YBActHom≡ (-▸*-idYBActHom C*)

module _ {ℓA ℓC ℓD ℓE} {A : Type ℓA} {C : Type ℓC} {D : Type ℓD} {E : Type ℓE}
  {C* : YBAct A C} {D* : YBAct A D} {E* : YBAct A E} {f : C → D} {g : D → E} where

  ▸*YBActHom-compYBActHom : (h : YBActHom C* D* f) (k : YBActHom D* E* g)
    → ▸*YBActHom (compYBActHom h k) ≡ compYBActHom (▸*YBActHom h) (▸*YBActHom k)
  ▸*YBActHom-compYBActHom h k = YBActHom≡ (-▸*-compYBActHom h k)
