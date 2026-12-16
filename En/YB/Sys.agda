module En.YB.Sys where

open import En.Prelude
open import En.YB.Base

-- involutive wxz-systems (brzeziński–nichita)

record WXZ {ℓ ℓ' ℓ'' : Level} (A : Type ℓ) (B : Type ℓ') (C : Type ℓ'') : Type (ℓ-max (ℓ-max ℓ'' ℓ) ℓ') where
  field
    W* : YBAct A C
    Z* : YBAct B C

  module W = YBAct W*
  module Z = YBAct Z*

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

module _ {ℓA ℓC} {A : Type ℓA} {C : Type ℓC} where

  ΔWXZ : YBAct A C → WXZ A A C
  ΔWXZ C* = S
    where
      open WXZ
      module C = YBAct C*
      S : WXZ A A C
      S .W* = C*
      S .Z* = C*
      S .X = C.σ
      S .WXX {a} {a'} {b} {c} = C.yb a a' b c
      S .XXZ {a} {b} {b'} {c} = C.yb a b b' c

module _ {ℓA ℓB ℓC} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC} where

  swapWXZ : WXZ A B C → WXZ B A C
  swapWXZ S = S'
    where
      open WXZ
      module S = WXZ S
      S' : WXZ B A C
      S' .W* = S.Z*
      S' .Z* = S.W*
      S' .X b a c = sym (S.X a b c)
      S' .WXX {b} {b'} {a} {c} = ⬡→⬡₂₃₄₅₀₁ (S.XXZ {a} {b} {b'} {c})
      S' .XXZ {b} {a} {a'} {c} = ⬡→⬡₄₅₀₁₂₃ (S.WXX {a} {a'} {b} {c})

module _ {ℓA ℓA' ℓB ℓB' ℓC} {A : Type ℓA} {A' : Type ℓA'} {B : Type ℓB} {B' : Type ℓB'} {C : Type ℓC}
  (f : A' → A) (g : B' → B) where

  restrictWXZ : WXZ A B C → WXZ A' B' C
  restrictWXZ S = S'
    where
      open WXZ
      module S = WXZ S
      S' : WXZ A' B' C
      S' .W* = restrictYBAct f S.W*
      S' .Z* = restrictYBAct g S.Z*
      S' .X a b = S.X (f a) (g b)
      S' .WXX {a} {a'} {b} {c} = S.WXX {f a} {f a'} {g b} {c}
      S' .XXZ {a} {b} {b'} {c} = S.XXZ {f a} {g b} {g b'} {c}
