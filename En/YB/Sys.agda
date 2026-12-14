module En.YB.Sys where

open import En.Prelude
open import En.YB.Base

record WZX {ℓ ℓ' ℓ'' : Level} (A : Type ℓ) (B : Type ℓ') (C : Type ℓ'') : Type (ℓ-max (ℓ-max ℓ'' ℓ) ℓ') where
  field
    ActW : YBAct A C
    ActZ : YBAct B C
  private
    module ActW = YBAct ActW
    module ActZ = YBAct ActZ

  infixr 5 _▸_
  infixr 5 _⊳_

  W = ActW.σ
  _▸_ = ActW._▸_
  WWW = ActW.yb

  Z = ActZ.σ
  ZZZ = ActZ.yb
  _⊳_ = ActZ._▸_

  field
    X : (a : A) (b : B) (c : C) → a ▸ b ⊳ c ≡ b ⊳ a ▸ c
    WXX : {a a' : A} {b : B} {c : C}
      → Hexagon∙ (W a a' (b ⊳ c)) (ap (a' ▸_) (X a b c)) (X a' b (a ▸ c)) (ap (b ⊳_) (W a a' c)) (X a b (a' ▸ c)) (ap (a ▸_) (X a' b c))
