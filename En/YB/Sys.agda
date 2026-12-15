module En.YB.Sys where

open import En.Prelude
open import En.YB.Base

-- involutive wxz-systems (brzeziński–nichita)

record WXZ {ℓ ℓ' ℓ'' : Level} (A : Type ℓ) (B : Type ℓ') (C : Type ℓ'') : Type (ℓ-max (ℓ-max ℓ'' ℓ) ℓ') where
  field
    ActW : YBAct A C
    ActZ : YBAct B C

  module W = YBAct ActW
  module Z = YBAct ActZ

  W = W.σ
  WWW = W.yb

  Z = Z.σ
  ZZZ = Z.yb

  field
    X : (a : A) (b : B) (c : C) → a W.▸ b Z.▸ c ≡ b Z.▸ a W.▸ c
    WXX : {a a' : A} {b : B} {c : C}
      → Hexagon (W a a' (b Z.▸ c)) (ap (a' W.▸_) (X a b c)) (X a' b (a W.▸ c))
                (ap (b Z.▸_) (W a a' c)) (X a b (a' W.▸ c)) (ap (a W.▸_) (X a' b c))
    XXZ : {a : A} {b b' : B} {c : C}
      → Hexagon (X a b (b' Z.▸ c)) (ap (b Z.▸_) (X a b' c)) (Z b b' (a W.▸ c))
                (ap (b' Z.▸_) (X a b c)) (X a b' (b Z.▸ c)) (ap (a W.▸_) (Z b b' c))
