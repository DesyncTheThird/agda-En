module En.SMG.Free where

open import En.Prelude
open import En.Free
import En.SMG as S hiding ( SMG* ; SMG*Fun )

-- free symmetric monoidal groupoids

SMGStructure : ∀ ℓ → Structure ℓ ℓ ℓ
SMGStructure ℓ .Structure.Str = S.SMG*Sq
SMGStructure ℓ .Structure.Hom X* Y* = S.SMG*Fun*Sq X* Y*
SMGStructure ℓ .Structure.idHom = S.idSMG*Fun*Sq
SMGStructure ℓ .Structure.compHom = S.compSMG*Fun*Sq

module _ {A : Type ℓ} {F : Type ℓ'} (F* : S.SMG*Sq F) (η : A → F) where

  isFreeSMG : (ℓB : Level) → Type (ℓ-max (ℓ-max ℓ ℓ') (ℓ-suc ℓB))
  isFreeSMG ℓB = {B : Type ℓB} (B* : S.SMG*Sq B) → isEquiv (λ (g : Σ (F → B) (S.SMG*Fun*Sq F* B*)) → g .fst ∘ η)

-- free symmetric monoidal groupoids are unique

module _ {A : Type ℓ} {F G : Type ℓ'}
  {F* : S.SMG*Sq F} {ηF : A → F} (isFreeF : isFreeSMG F* ηF ℓ')
  {G* : S.SMG*Sq G} {ηG : A → G} (isFreeG : isFreeSMG G* ηG ℓ')
  where

  freeSMG≃ : F ≃ G
  freeSMG≃ = free≃ (SMGStructure ℓ') isFreeF isFreeG
