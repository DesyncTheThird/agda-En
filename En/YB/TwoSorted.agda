module En.YB.TwoSorted where

open import En.Prelude
open import En.SList.Base
open import En.YB.Base
open import Cubical.Data.Sum
open import Cubical.Data.Prod using (map)
open import En.YB.Sys
open import En.YB.Properties


private variable
  A B C : Type ℓ


module _ (𝔞 : WXZ A B C) where
  open YBAct
  open WXZ 𝔞
  ⊎YBAct : YBAct (A ⊎ B) C
  ⊎YBAct ▸ inl a = a W.▸_
  ⊎YBAct ▸ inr b = b Z.▸_
  ⊎YBAct .σ (inl a) (inl a') c = W a a' c
  ⊎YBAct .σ (inl a) (inr b) c = X a b c
  ⊎YBAct .σ (inr b) (inl a) c = sym (X a b c)
  ⊎YBAct .σ (inr b) (inr b') c = Z b b' c
  ⊎YBAct .σ² (inl a) (inl a') c = WW a a' c
  ⊎YBAct .σ² (inl a) (inr b) c = refl
  ⊎YBAct .σ² (inr b) (inl a) c = refl
  ⊎YBAct .σ² (inr b) (inr b') c = ZZ b b' c
  ⊎YBAct .yb (inl a) (inl a') (inl a'') c = W.yb a a' a'' c
  ⊎YBAct .yb (inl a) (inl a') (inr b) c = WXX
  ⊎YBAct .yb (inl a) (inr b) (inl a') c = XWX⁻
  ⊎YBAct .yb (inl a) (inr b) (inr b') c = XXZ
  ⊎YBAct .yb (inr b) (inl a) (inl a') c = X⁻X⁻W
  ⊎YBAct .yb (inr b) (inl a) (inr b') c = X⁻ZX
  ⊎YBAct .yb (inr b) (inr b') (inl a) c = ZX⁻X⁻
  ⊎YBAct .yb (inr b) (inr b') (inr b'') c = Z.yb b b' b'' c
  ⊎YBAct .isGpd = W.isGpd

module _ (C* : YBAct (A ⊎ B) C) where
  open YBAct C*
  open WXZ
  ⊎WXZ : WXZ A B C
  ⊎WXZ .W* .YBAct._▸_ = _▸_ ∘ inl
  ⊎WXZ .W* .YBAct.σ a a' = σ (inl a) (inl a')
  ⊎WXZ .W* .YBAct.σ² a a' = σ² (inl a) (inl a')
  ⊎WXZ .W* .YBAct.yb a a' a'' = yb (inl a) (inl a') (inl a'')
  ⊎WXZ .W* .YBAct.isGpd = isGpd
  ⊎WXZ .Z* .YBAct._▸_ = _▸_ ∘ inr
  ⊎WXZ .Z* .YBAct.σ b b' = σ (inr b) (inr b')
  ⊎WXZ .Z* .YBAct.σ² b b' = σ² (inr b) (inr b')
  ⊎WXZ .Z* .YBAct.yb b b' b'' = yb (inr b) (inr b') (inr b'')
  ⊎WXZ .Z* .YBAct.isGpd = isGpd
  ⊎WXZ .X a b c = σ (inl a) (inr b) c
  ⊎WXZ .WXX = yb (inl _) (inl _) (inr _) _
  ⊎WXZ .XXZ = yb (inl _) (inr _) (inr _) _
