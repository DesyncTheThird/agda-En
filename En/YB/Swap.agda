module En.YB.Swap where

open import En.Prelude
open import En.SList.Base
open import En.YB.Base hiding ( _▸*_ )
open import En.YB.Properties
open import En.YB.Free using ( -▸*-comm )

module Swap {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} (C* : YBAct A C) where

  open YBAct C*
  open YBAct▸* C*

  σ▸*∷ : (x y : A) {v u : C} → x ▸ v ≡ u → x ▸ y ▸ v ≡ y ▸ u
  σ▸*∷ x y {v} p = σ x y v ∙ ap (y ▸_) p

  ▸-hom : (x : A) → YBActHom C* C* (x ▸_)
  ▸-hom x .-▸ = σ x
  ▸-hom x .-σ = yb x

  σ▸* : (x : A) (ys : SList A) (w : C) → x ▸ ys ▸* w ≡ ys ▸* (x ▸ w)
  σ▸* x = -▸* (▸-hom x)

  σ▸*-nil : (x : A) (w : C) → σ▸* x nil w ≡ refl
  σ▸*-nil x = -▸*-nil (▸-hom x)

  σ▸*-cons : (x z : A) (zs : SList A) (w : C)
    → σ▸* x (z :: zs) w ≡ σ▸*∷ x z (σ▸* x zs w)
  σ▸*-cons x = -▸*-cons (▸-hom x)

  σ▸*-[-] : (x y : A) (w : C) → σ▸* x (y :: nil) w ≡ σ x y w
  σ▸*-[-] x y w = σ▸*-cons x y nil w ∙ ap (σ▸*∷ x y) (σ▸*-nil x w) ∙ sym (rUnit (σ x y w))

  opaque
    unfolding -▸*

    σ▸*-cons-fill : (x z : A) (zs : SList A) (v : C)
      → Triangle₀₁₂₂ (sym (σ x z (zs ▸* v))) (σ▸* x (z :: zs) v) (ap (z ▸_) (σ▸* x zs v))
    σ▸*-cons-fill x z zs v = ∙-fill₀₁₂₂ (σ x z (zs ▸* v)) (ap (z ▸_) (σ▸* x zs v))

  σ▸*-nat : (x : A) (ys : SList A) {w w' : C} (p : w ≡ w')
    → Square (σ▸* x ys w) (σ▸* x ys w')
             (ap (λ v → x ▸ ys ▸* v) p) (ap (λ v → ys ▸* (x ▸ v)) p)
  σ▸*-nat x ys p i j = σ▸* x ys (p i) j

  yb▸* : (x y : A) (ys : SList A) (w : C)
    → Hexagon (ap (x ▸_) (σ▸* y ys w)) (σ▸* x ys (y ▸ w)) (ap (ys ▸*_) (σ x y w))
        (σ▸* y ys (x ▸ w)) (ap (y ▸_) (σ▸* x ys w)) (σ x y (ys ▸* w))
  yb▸* x y ys w = ⬡→⬡₀₅₄₃₂₁ (⬡₀₁₃₄→⬡
    (-▸*-comm (▸-hom x) (▸-hom y) (▸-hom y) (σ x y) (λ z v → ⬡→⬡₀₁₃₄ (yb x y z v)) ys w))

open Swap public
