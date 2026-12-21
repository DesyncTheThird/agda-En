module En.YB.TwoSorted where

open import En.Prelude
open import En.SList.Base
import En.SList.Monoidal as M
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
  to : YBAct (A ⊎ B) C
  to ▸ inl a = a W.▸_
  to ▸ inr b = b Z.▸_
  to .σ (inl a) (inl a') c = W a a' c
  to .σ (inl a) (inr b) c = X a b c
  to .σ (inr b) (inl a) c = sym (X a b c)
  to .σ (inr b) (inr b') c = Z b b' c
  to .σ² (inl a) (inl a') c = WW a a' c
  to .σ² (inl a) (inr b) c = refl
  to .σ² (inr b) (inl a) c = refl
  to .σ² (inr b) (inr b') c = ZZ b b' c
  to .yb (inl a) (inl a') (inl a'') c = W.yb a a' a'' c
  to .yb (inl a) (inl a') (inr b) c = WXX
  to .yb (inl a) (inr b) (inl a') c = ⬡→⬡₅₀₁₂₃₄ sorry -- TODO: two-sorted yb for a b a' from WXX
  to .yb (inl a) (inr b) (inr b') c = XXZ
  to .yb (inr b) (inl a) (inl a') c = ⬡→⬡₅₀₁₂₃₄ sorry -- TODO: two-sorted yb for b a a' from WXX
  to .yb (inr b) (inl a) (inr b') c = ⬡→⬡₅₀₁₂₃₄ sorry -- TODO: two-sorted yb for b a b' from WXX
  to .yb (inr b) (inr b') (inl a) c = ⬡→⬡₅₀₁₂₃₄ sorry -- TODO: two-sorted yb for b b' a from WXX
  to .yb (inr b) (inr b') (inr b'') c = Z.yb b b' b'' c
  to .isGpd = W.isGpd

module _ (C* : YBAct (A ⊎ B) C) where
  open YBAct C*
  open WXZ
  from : WXZ A B C
  from .W* .YBAct._▸_ = _▸_ ∘ inl
  from .W* .YBAct.σ a a' = σ (inl a) (inl a')
  from .W* .YBAct.σ² a a' = σ² (inl a) (inl a')
  from .W* .YBAct.yb a a' a'' = yb (inl a) (inl a') (inl a'')
  from .W* .YBAct.isGpd = isGpd
  from .Z* .YBAct._▸_ = _▸_ ∘ inr
  from .Z* .YBAct.σ b b' = σ (inr b) (inr b')
  from .Z* .YBAct.σ² b b' = σ² (inr b) (inr b')
  from .Z* .YBAct.yb b b' b'' = yb (inr b) (inr b') (inr b'')
  from .Z* .YBAct.isGpd = isGpd
  from .X a b c = σ (inl a) (inr b) c
  from .WXX = yb (inl _) (inl _) (inr _) _
  from .XXZ = yb (inl _) (inr _) (inr _) _

module _ (P* : WXZ A B C) where
  WXZ-lift : WXZ A (SList B) C
  WXZ-lift = sorry -- TODO: WXZ-lift via M.from (_▸*_ (to P*) , ?)
