module En.YB.Sys where

open import En.Prelude
open import En.SList.Base
open import En.YB.Base hiding ( _▸*_ )
open import En.YB.Properties

-- involutive wxz-systems (brzeziński–nichita)

record WXZ {ℓ ℓ' ℓ'' : Level} (A : Type ℓ) (B : Type ℓ') (C : Type ℓ'') : Type (ℓ-max (ℓ-max ℓ'' ℓ) ℓ') where
  field
    W* : YBAct A C
    Z* : YBAct B C

  module W = YBAct W*
  module Z = YBAct Z*

  W = W.σ
  WW = W.σ²
  WWW = W.yb

  Z = Z.σ
  ZZ = Z.σ²
  ZZZ = Z.yb

  field
    X : (a : A) (b : B) (c : C) → a W.▸ b Z.▸ c ≡ b Z.▸ a W.▸ c
    WXX : {a a' : A} {b : B} {c : C}
      → Hexagon (W a a' (b Z.▸ c)) (ap (a' W.▸_) (X a b c)) (X a' b (a W.▸ c))
          (ap (b Z.▸_) (W a a' c)) (X a b (a' W.▸ c)) (ap (a W.▸_) (X a' b c))
    XXZ : {a : A} {b b' : B} {c : C}
      → Hexagon (X a b (b' Z.▸ c)) (ap (b Z.▸_) (X a b' c)) (Z b b' (a W.▸ c))
          (ap (b' Z.▸_) (X a b c)) (X a b' (b Z.▸ c)) (ap (a W.▸_) (Z b b' c))

  X⁻ : (a : A) (b : B) (c : C) → b Z.▸ a W.▸ c ≡ a W.▸ b Z.▸ c
  X⁻ a b c = sym (X a b c)

  XWX⁻ : {a : A} {b : B} {a' : A} {c : C}
    → Hexagon (X a b (a' W.▸ c)) (ap (b Z.▸_) (W a a' c)) (X⁻ a' b (a W.▸ c))
        (ap (a' W.▸_) (X a b c)) (W a a' (b Z.▸ c)) (ap (a W.▸_) (X⁻ a' b c))
  XWX⁻ = ⬡→⬡₁₂₃₄₅₀ (⬡→⬡₀₅₄₃₂₁ WXX)

  X⁻X⁻W : {b : B} {a a' : A} {c : C}
    → Hexagon (X⁻ a b (a' W.▸ c)) (ap (a W.▸_) (X⁻ a' b c)) (W a a' (b Z.▸ c))
        (ap (a' W.▸_) (X⁻ a b c)) (X⁻ a' b (a W.▸ c)) (ap (b Z.▸_) (W a a' c))
  X⁻X⁻W = ⬡→⬡₄₅₀₁₂₃ WXX

  X⁻ZX : {b : B} {a : A} {b' : B} {c : C}
    → Hexagon (X⁻ a b (b' Z.▸ c)) (ap (a W.▸_) (Z b b' c)) (X a b' (b Z.▸ c))
        (ap (b' Z.▸_) (X⁻ a b c)) (Z b b' (a W.▸ c)) (ap (b Z.▸_) (X a b' c))
  X⁻ZX = ⬡→⬡₅₀₁₂₃₄ (⬡→⬡₀₅₄₃₂₁ XXZ)

  ZX⁻X⁻ : {b b' : B} {a : A} {c : C}
    → Hexagon (Z b b' (a W.▸ c)) (ap (b' Z.▸_) (X⁻ a b c)) (X⁻ a b' (b Z.▸ c))
        (ap (a W.▸_) (Z b b' c)) (X⁻ a b (b' Z.▸ c)) (ap (b Z.▸_) (X⁻ a b' c))
  ZX⁻X⁻ = ⬡→⬡₂₃₄₅₀₁ XXZ

  open YBAct▸* W* renaming ( _▸*_ to infixr 5 _W▸*_ )
  open YBAct▸* Z* renaming ( _▸*_ to infixr 5 _Z▸*_ )

  -- A acts by homs of the B-action
  W▸-hom : (a : A) → YBActHom Z* Z* (a W.▸_)
  W▸-hom a .-▸ = X a
  W▸-hom a .-σ b b' c = XXZ {a} {b} {b'} {c}

  -- B acts by homs of the A-action
  Z▸-hom : (b : B) → YBActHom W* W* (b Z.▸_)
  Z▸-hom b .-▸ a c = X⁻ a b c
  Z▸-hom b .-σ a a' c = ⬡→⬡₄₅₀₁₂₃ (WXX {a} {a'} {b} {c})

  X▸* : (a : A) (bs : SList B) (c : C) → a W.▸ (bs Z▸* c) ≡ bs Z▸* (a W.▸ c)
  X▸* a = -▸* (W▸-hom a)

  X◂* : (b : B) (as : SList A) (c : C) → b Z.▸ (as W▸* c) ≡ as W▸* (b Z.▸ c)
  X◂* b = -▸* (Z▸-hom b)

  WXX-sq : (a a' : A) → YBActHomSq (compYBActHom (W▸-hom a') (W▸-hom a)) (compYBActHom (W▸-hom a) (W▸-hom a')) (W a a')
  WXX-sq a a' b c = ⬡→⬡₀₁₃₄ (WXX {a} {a'} {b} {c})

  -- opaque
  --   unfolding
  WXX▸* : (a a' : A) (bs : SList B) (c : C)
    → Hexagon (W a a' (bs Z▸* c)) (ap (a' W.▸_) (X▸* a bs c)) (X▸* a' bs (a W.▸ c))
        (ap (bs Z▸*_) (W a a' c)) (X▸* a bs (a' W.▸ c)) (ap (a W.▸_) (X▸* a' bs c))
  WXX▸* a a' bs c = sorry
  -- WXX▸* a a' bs c .Hexagon.⬡₌ = {!!}
  -- WXX▸* a a' bs c .Hexagon.⬡₁ = {!SListELimProp.elim!}
  -- WXX▸* a a' bs c .Hexagon.⬡₂ = {!!}
  -- ⬡∙∙→⬡ (
  --   SListRec2Paths.rec
  --     (λ bs → a W.▸ a' W.▸ bs Z▸* c)
  --     (λ bs → bs Z▸* a' W.▸ a W.▸ c)
  --     (λ bs → (W a a' (bs Z▸* c)) ∙∙ (ap (a' W.▸_) (X▸* a bs c)) ∙∙ (X▸* a' bs (a W.▸ c)))
  --     (λ bs → (ap (a W.▸_) (X▸* a' bs c)) ∙∙ (X▸* a bs (a' W.▸ c)) ∙∙ (ap (bs Z▸*_) (W a a' c)))
  --     (⬡∙→⬡∙∙ (⬡∙≡ {!!} {!!} {!!} {!!} {!!} {!!} {!⬡∙→⬡ ⬡refl' (W a a' c)!}))
  --     (λ b bs → {!!})
  --     {!!}
  --     {!!}
  --   )

-- private variable
--   A B C : Type ℓ

-- module _ (P* : WXZ A B C) where
  -- private module P = WXZ P*
  -- open WXZ
  -- open YBAct
  -- open import En.YB.Swap
  -- open YBAct▸* P.Z*
  -- WXZ-lift : WXZ A (SList B) C
  -- WXZ-lift .W* = P.W*
  -- WXZ-lift .Z* .YBAct._▸_ = _▸*_
  -- WXZ-lift .Z* .YBAct.σ x y w = sorry
  -- WXZ-lift .Z* .YBAct.σ² = sorry
  -- WXZ-lift .Z* .YBAct.yb = sorry
  -- WXZ-lift .Z* .YBAct.isGpd = sorry
  -- WXZ-lift .X = P.X▸*
  -- WXZ-lift .WXX {a} {a'} {b} {c} = P.WXX▸* a a' b c
  -- WXZ-lift .XXZ = sorry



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
      S' .X b a c = S.X⁻ a b c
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

module _ {ℓA ℓB ℓC ℓD} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC} {D : Type ℓD} where

  ×WXZ : YBAct A C → YBAct B D → WXZ A B (C × D)
  ×WXZ C* D* = S
    where
      open WXZ
      module C = YBAct C*
      module D = YBAct D*
      S : WXZ A B (C × D)
      S .W* .YBAct._▸_ a (c , d) = a C.▸ c , d
      S .W* .YBAct.σ a a' (c , d) i = C.σ a a' c i , d
      S .W* .YBAct.σ² a a' (c , d) i j = C.σ² a a' c i j , d
      S .W* .YBAct.yb a a' a'' (c , d) = ⬡-ap (_, d) (C.yb a a' a'' c)
      S .W* .YBAct.isGpd = isGroupoid× C.isGpd D.isGpd
      S .Z* .YBAct._▸_ b (c , d) = c , b D.▸ d
      S .Z* .YBAct.σ b b' (c , d) i = c , D.σ b b' d i
      S .Z* .YBAct.σ² b b' (c , d) i j = c , D.σ² b b' d i j
      S .Z* .YBAct.yb b b' b'' (c , d) = ⬡-ap (c ,_) (D.yb b b' b'' d)
      S .Z* .YBAct.isGpd = isGroupoid× C.isGpd D.isGpd
      S .X a b c = refl
      S .WXX {a} {a'} {b} {c , d} = ⬡refl' (λ i → C.σ a a' c i , b D.▸ d)
      S .XXZ {a} {b} {b'} {c , d} = ⬡refl (λ i → a C.▸ c , D.σ b b' d i)
