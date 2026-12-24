module En.SList.Monoidal where

open import En.Prelude
open import En.SList.Base
open import Cubical.Data.Sum
open import En.YB.Base
open import En.YB.Properties
open import En.YB.Free using ( module Free )
open import En.YB.Sys
open import En.YB.TwoSorted

private
  module SL {ℓ} {A : Type ℓ} = YBAct▸* (SListYBAct {A = A})

  ▸*-nil : {A : Type ℓ} (as : SList A) → as SL.▸* nil ≡ as
  ▸*-nil as i = Free.♯♭ SListYBAct (idfun _ , idYBActHom SListYBAct) i .fst as

module _ {ℓA ℓB} {A : Type ℓA} {B : Type ℓB} where

  private
    P* : YBAct (A ⊎ B) (SList A × SList B)
    P* = ⊎YBAct (×WXZ SListYBAct SListYBAct)

    module PW = YBAct▸* (restrictYBAct inl P*)
    module PZ = YBAct▸* (restrictYBAct inr P*)

    S : WXZ A B (SList (A ⊎ B))
    S = restrictWXZ inl inr (ΔWXZ SListYBAct)

    module S = WXZ S
    module SW = YBAct▸* S.W*
    module SZ = YBAct▸* S.Z*

    module F⊎ = Free (SListYBAct {A = A ⊎ B})
    module FP = Free P*

  from : SList (A ⊎ B) → SList A × SList B
  from = ((λ _ → nil , nil) FP.♯) .fst

  from-hom : YBActHom SListYBAct P* from
  from-hom = ((λ _ → nil , nil) FP.♯) .snd

  to : SList A × SList B → SList (A ⊎ B)
  to (as , bs) = as SW.▸* (bs SZ.▸* nil)

  to-hom : YBActHom P* SListYBAct to
  to-hom .-▸ (inl a) (as , bs) = refl
  to-hom .-▸ (inr b) (as , bs) = sym (S.X◂* b as (bs SZ.▸* nil))
  to-hom .-σ (inl a) (inl a') (as , bs) = ⬡refl (swap (inl a) (inl a') (to (as , bs)))
  to-hom .-σ (inl a) (inr b) (as , bs) =
    ⬡∙∙→⬡ (sym (sym-∙ (sym sw) (ap (inl a ::_) Xb))
          ∙ rUnit _
          ∙ ap (λ e → sym e ∙ refl) (sym (-▸*-cons (S.Z▸-hom b) a as c)))
    where
      c = bs SZ.▸* nil
      sw = swap (inl a) (inr b) (as SW.▸* c)
      Xb = S.X◂* b as c
  to-hom .-σ (inr b) (inl a) (as , bs) =
    ⬡∙∙→⬡ (doubleCompPath-elim _ refl _
          ∙ ap (_∙ swap (inr b) (inl a) (as SW.▸* c)) (sym (rUnit _))
          ∙ ap₂ _∙_ T (swap² (inr b) (inl a) (as SW.▸* c))
          ∙ sym (assoc _ sw (sym sw))
          ∙ ap (sym (ap (inl a ::_) Xb) ∙_) (rCancel sw)
          ∙ sym (rUnit _)
          ∙ lUnit _)
    where
      c = bs SZ.▸* nil
      sw = swap (inl a) (inr b) (as SW.▸* c)
      Xb = S.X◂* b as c
      T : sym (S.X◂* b (a :: as) c) ≡ sym (ap (inl a ::_) Xb) ∙ sw
      T = ap sym (-▸*-cons (S.Z▸-hom b) a as c) ∙ sym-∙ (sym sw) (ap (inl a ::_) Xb)
  to-hom .-σ (inr b) (inr b') (as , bs) = ⬡→⬡₄₅₀₁₂₃ (WXZ.WXX▸* (swapWXZ S) b b' as (bs SZ.▸* nil))

  to-from : (cs : SList (A ⊎ B)) → to (from cs) ≡ cs
  to-from cs i = E i .fst cs
    where
      E : Path (Σ (SList (A ⊎ B) → SList (A ⊎ B)) (YBActHom SListYBAct SListYBAct))
            (to ∘ from , compYBActHom from-hom to-hom) (idfun _ , idYBActHom SListYBAct)
      E = sym (F⊎.♯♭ (to ∘ from , compYBActHom from-hom to-hom)) ∙ F⊎.♯♭ (idfun _ , idYBActHom SListYBAct)

  private
    inl-hom : (bs : SList B) → YBActHom SListYBAct (restrictYBAct inl P*) (_, bs)
    inl-hom bs .-▸ a as = refl
    inl-hom bs .-σ a a' as = ⬡refl (λ i → swap a a' as i , bs)

    inr-hom : (as : SList A) → YBActHom SListYBAct (restrictYBAct inr P*) (as ,_)
    inr-hom as .-▸ b bs = refl
    inr-hom as .-σ b b' bs = ⬡refl (λ i → as , swap b b' bs i)

  from-to : (p : SList A × SList B) → from (to p) ≡ p
  from-to (as , bs) =
      -▸* (restrictYBActHom inl from-hom) as (bs SZ.▸* nil)
    ∙ ap (as PW.▸*_) (-▸* (restrictYBActHom inr from-hom) bs nil)
    ∙ ap (as PW.▸*_) (sym (-▸* (inr-hom nil) bs nil))
    ∙ sym (-▸* (inl-hom (bs SL.▸* nil)) as nil)
    ∙ λ i → ▸*-nil as i , ▸*-nil bs i

  SList⊎≃ : SList (A ⊎ B) ≃ SList A × SList B
  SList⊎≃ = isoToEquiv (iso from to from-to to-from)
