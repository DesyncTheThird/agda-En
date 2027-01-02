module En.SList.Properties where

open import En.Prelude
open import En.SList.Base
open import En.SList.0Cells
open import En.SList.1Cells
open import En.SList.2Cells
import En.SMG as S hiding (SMG* ; SMG*Fun)
import En.MG as M
open import En.SMG.Free
open import En.YB.SMG
open import En.YB.Lift
open import En.YB.Base hiding ( _▸*_ )
open import En.YB.Braid using ( module Braid )
open import En.YB.Properties
open import En.YB.Free using ( module Free ; -▸*-YBActHomSq )
open import Cubical.Data.Unit using ( tt )

private
  variable
    A : Type ℓ

SList* : ∀ {ℓ} (A : Type ℓ) → S.SMG*Sq (SList A)
SList* A .S.𝕀 = nil
SList* A .S._⊗_ = _++_
SList* A .S.α = ++-α
SList* A .S.Λ = ++-Λ
SList* A .S.ρ = ++-ρ
SList* A .S.β = ++-β
SList* A .S.▽ = ++-▽
SList* A .S.⬠₌ = ++-⬠₌
SList* A .S.⬠₁ = ++-⬠₁
SList* A .S.⬠₂ = ++-⬠₂
SList* A .S.⬡₌ = ++-⬡₌
SList* A .S.⬡₁ = ++-⬡₁
SList* A .S.⬡₂ = ++-⬡₂
SList* A .S.β² = ++-β²
SList* A .S.is-groupoid = is-groupoid

SListMG* : ∀ {ℓ} (A : Type ℓ) → M.MG*Sq (SList A)
SListMG* A .M.𝕀 = nil
SListMG* A .M._⊗_ = _++_
SListMG* A .M.α = ++-α
SListMG* A .M.Λ = ++-Λ
SListMG* A .M.ρ = ++-ρ
SListMG* A .M.▽ = ++-▽
SListMG* A .M.⬠₌ = ++-⬠₌
SListMG* A .M.⬠₁ = ++-⬠₁
SListMG* A .M.⬠₂ = ++-⬠₂
SListMG* A .M.is-groupoid = is-groupoid

-- singletons

[_] : A → SList A
[ x ] = x :: nil

-- universal property

module Univ {ℓ₁ ℓ₂} (A : Type ℓ₁) (B : Type ℓ₂) (B* : S.SMG*Sq B) where

  module B = S.SMG*Sq B*

  module _ (f : A → B) where

    private
      module B▸ where
        open YBAct▸* (SMGYBAct B* f) public
        open Braid (SMGYBAct B* f) public

    _♯ : SList A → B
    xs ♯ = xs B▸.▸* B.𝕀

    opaque
      ♯-⊗ : (xs ys : SList A) → (xs ++ ys) ♯ ≡ (xs ♯) B.⊗ (ys ♯)
      ♯-⊗ xs ys =
        B▸.▸*-++ xs ys B.𝕀 ∙ ap (xs B▸.▸*_) (sym (B.Λ (ys ♯))) ∙ sym (-▸* (⊗-hom B* f (ys ♯)) xs B.𝕀)

      ♯-⊗-def : (xs ys : SList A) → ♯-⊗ xs ys
        ≡ B▸.▸*-++ xs ys B.𝕀 ∙ ap (xs B▸.▸*_) (sym (B.Λ (ys ♯))) ∙ sym (-▸* (⊗-hom B* f (ys ♯)) xs B.𝕀)
      ♯-⊗-def xs ys = refl

    opaque
      unfolding ♯-⊗ -▸*
      ♯-Λ : (X : SList A) → ♯-⊗ nil X ≡ sym (B.Λ (X ♯))
      ♯-Λ X = sym (lUnit _) ∙ sym (rUnit _)


    private
      module Aᴹᴳ = M.MG*Sq (S.SMG*Sq→MG*Sq (SList* A))
      module Bᴹᴳ = M.MG*Sq (S.SMG*Sq→MG*Sq B*)

    _♯*ᴹᴳ : M.MG*Fun*Sq (S.SMG*Sq→MG*Sq (SList* A)) (S.SMG*Sq→MG*Sq B*) _♯
    _♯*ᴹᴳ .M.-𝕀 = refl
    _♯*ᴹᴳ .M.-⊗ = ♯-⊗
    _♯*ᴹᴳ .M.-α₌ X Y Z = ((X ++ Y) ♯) Bᴹᴳ.⊗ (Z ♯) ≡⟨ sym (_♯*ᴹᴳ .M.-⊗ (X ++ Y) Z) ⟩∙∙
      (((X ++ Y) ++ Z)) ♯ ≡⟨ ap _♯ (++-α X Y Z) ⟩∙∙
      (X ++ (Y ++ Z)) ♯ ≡⟨ _♯*ᴹᴳ .M.-⊗ X (Y ++ Z) ⟩∙∙
      (X ♯) Bᴹᴳ.⊗ ((Y ++ Z) ♯) ∎∙∙
    _♯*ᴹᴳ .M.-α₁ X Y Z =  ∙∙-fill₅₀₃₄ (sym (_♯*ᴹᴳ .M.-⊗ (X ++ Y) Z)) (ap _♯ (++-α X Y Z)) (sym (_♯*ᴹᴳ .M.-⊗ X (Y ++ Z)))
    _♯*ᴹᴳ .M.-α₂ X Y Z =
        SListElimProp.elim
        (λ X → Square
               (ap (B._⊗ (Z ♯)) (♯-⊗ X Y))
               (ap (B._⊗_ (X ♯)) (♯-⊗ Y Z))
               ((λ i → ♯-⊗ (X ++ Y) Z (~ i)) ∙∙ (λ i → ++-α X Y Z i ♯) ∙∙ ♯-⊗ X (Y ++ Z))
               (B.α (X ♯) (Y ♯) (Z ♯)))
         sorry
         (λ x {xs} P → sorry)
         (λ _ → isGroupoid→isPropSquare B.is-groupoid)
         X
    _♯*ᴹᴳ .M.-Λ X = ♯-Λ X
    _♯*ᴹᴳ .M.-ρ X =
      SListElimProp.elim
        (λ X → Square
               (♯-⊗ X (SList* A .S.𝕀))
               (sym (B.ρ (X ♯)))
               (ap _♯ (SList* A .S.ρ X))
               (ap (B._⊗_ (X ♯)) (λ _ → SList* A .S.𝕀 ♯)))
        sorry
        (λ x {xs} → sorry)
        (λ _ → isGroupoid→isPropSquare B.is-groupoid)
        X


    _♯* : S.SMG*Fun*Sq (SList* A) B* _♯
    _♯* = YBAct+MG→SMG _♯*ᴹᴳ (SMGYBAct B* _♯)

  _♭ : Σ (SList A → B) (S.SMG*Fun*Sq (SList* A) B*) → (A → B)
  _♭ g = g .fst ∘ [_]

  ♭♯ : (f : A → B) → (f ♯ , f ♯*) ♭ ≡ f
  ♭♯ f = funExt (B.ρ ∘ f)

  module _ (g* : Σ (SList A → B) (S.SMG*Fun*Sq (SList* A) B*)) where

    private
      g = g* .fst
      module G = S.SMG*Fun*Sq (g* .snd)
      module F = Free (SMGYBAct B* (g* ♭))
      module B▸ where
        open YBAct▸* (SMGYBAct B* (g* ♭)) public
        open Braid (SMGYBAct B* (g* ♭)) public

    ♭YBActHom : YBActHom SListYBAct (SMGYBAct B* (g* ♭)) g
    ♭YBActHom .-▸ x xs = G.-⊗ [ x ] xs
    ♭YBActHom .-σ = sorry
      -- TODO: symmetric monoidal functors out of SList are YBAct homs

    private
      ♯♭-path : Path F.Hom* ((g* ♭) ♯ , F.▸*-hom B.𝕀) (g , ♭YBActHom)
      ♯♭-path = F.♭-path (λ i _ → G.-𝕀 (~ i))

    ♯♭-nat : (xs : SList A) → ((g* ♭) ♯) xs ≡ g xs
    ♯♭-nat xs i = ♯♭-path i .fst xs

    ♯♭-nat-𝕀 : Triangle₀₂₂₁ (♯♭-nat nil) G.-𝕀 refl
    ♯♭-nat-𝕀 = △∙→△₀₂₂₁
      (ap (_∙ G.-𝕀) (λ k i → F.♭-path-sec {_ , F.▸*-hom B.𝕀} {g , ♭YBActHom} (λ i _ → G.-𝕀 (~ i)) k i tt) ∙ lCancel G.-𝕀)

    private module _ (ys : SList A) where

      ys♯ : B
      ys♯ = ys B▸.▸* B.𝕀

      ++-precomp : F.Hom* → F.Hom*
      ++-precomp (φ , h) .fst xs = φ (xs ++ ys)
      ++-precomp (φ , h) .snd .-▸ x xs = h .-▸ x (xs ++ ys)
      ++-precomp (φ , h) .snd .-σ x y xs = h .-σ x y (xs ++ ys)

      ⊗-postcomp : F.Hom* → B → F.Hom*
      ⊗-postcomp (φ , h) w = (λ xs → φ xs B.⊗ w) , compYBActHom h (⊗-hom B* (g* ♭) w)

      ♯-hom* ♭YBActHom* : F.Hom*
      ♯-hom* = _ , F.▸*-hom B.𝕀
      ♭YBActHom* = g , ♭YBActHom

      ▸*-++-path : ++-precomp ♯-hom* ≡ (_ , F.▸*-hom ys♯)
      ▸*-++-path = YBActHomSq→Path (++-precomp ♯-hom* .snd) (F.▸*-hom ys♯)
        (λ xs → B▸.▸*-++ xs ys B.𝕀) (λ x xs → refl)

      Λ-path : Path F.Hom* (_ , F.▸*-hom ys♯) (_ , F.▸*-hom (B.𝕀 B.⊗ ys♯))
      Λ-path = YBActHomSq→Path (F.▸*-hom ys♯) (F.▸*-hom (B.𝕀 B.⊗ ys♯))
        (λ xs → ap (xs B▸.▸*_) (sym (B.Λ ys♯))) (λ x xs → refl)

      ⊗-hom-path : ⊗-postcomp ♯-hom* ys♯ ≡ (_ , F.▸*-hom (B.𝕀 B.⊗ ys♯))
      ⊗-hom-path = YBActHomSq→Path (⊗-postcomp ♯-hom* ys♯ .snd) (F.▸*-hom (B.𝕀 B.⊗ ys♯))
        (λ xs → -▸* (⊗-hom B* (g* ♭) ys♯) xs B.𝕀) (-▸*-YBActHomSq (⊗-hom B* (g* ♭) ys♯) B.𝕀)

      ♯-⊗-path : ++-precomp ♯-hom* ≡ ⊗-postcomp ♯-hom* ys♯
      ♯-⊗-path = ▸*-++-path ∙ Λ-path ∙ sym ⊗-hom-path

      ♯-⊗-path-fst : (xs : SList A) → ap (λ s → s .fst xs) ♯-⊗-path ≡ ♯-⊗ (g* ♭) xs ys
      ♯-⊗-path-fst xs =
        ap-∙ (λ s → s .fst xs) ▸*-++-path (Λ-path ∙ sym ⊗-hom-path)
        ∙ ap (B▸.▸*-++ xs ys B.𝕀 ∙_) (ap-∙ (λ s → s .fst xs) Λ-path (sym ⊗-hom-path))
        ∙ sym (♯-⊗-def (g* ♭) xs ys)

      -- b₁' ─────────S ∙ a─────────→ c₂'
      -- ↑  ^                        /↑
      -- │   S⁻¹                    / │
      -- │    \         □          /  │
      -- │     \                  /   │
      -- │      \                /    │
      -- │       \              /     │
      -- │        b₁ ───a───→ c₂      │
      -- │        ↑           ↑       │
      -- │        │ P ∙ S     │       │
      -- P   □    │     □     │   □   Q
      -- │        │     R ∙ Q │       │
      -- │        │           │       │
      -- │        a₀ ════════ a₀      │
      -- │       /              \     │
      -- │      /                \    │
      -- │     /        □         \   │
      -- │    /                    \  │
      -- │   /                      R │
      -- │  /                        v│
      -- a₀' ───────────R───────────→ a₀'
      --
      ♭YBActHom-⊗-path : ++-precomp ♭YBActHom* ≡ ⊗-postcomp ♭YBActHom* (g ys)
      ♭YBActHom-⊗-path = YBActHomSq→Path (++-precomp ♭YBActHom* .snd) (⊗-postcomp ♭YBActHom* (g ys) .snd)
        (λ xs → G.-⊗ xs ys) λ x xs →
        let P = G.-⊗ (x :: xs) ys
            Q = ap (g [ x ] B.⊗_) (G.-⊗ xs ys)
            R = G.-⊗ [ x ] (xs ++ ys)
            S = ap (B._⊗ g ys) (G.-⊗ [ x ] xs)
            a = B.α (g [ x ]) (g xs) (g ys)
        in □-slide (□worm (□-symⱼ (∙-fill₀₀₂₁ P S)) (∙-fill₀₁₂₂ S a) (□-symⱼ (∙-fill₀₁₂₂ R Q)) (⬭refl₀₀₁₀ R))
             ((G.-α₁ [ x ] xs ys □∙₃⬭ ap (ap g) (++-α-[-] x xs ys)) □∙₁□ G.-α₂ [ x ] xs ys)

      ♯♭-path-++ : ++-precomp ♯-hom* ≡ ++-precomp ♭YBActHom*
      ♯♭-path-++ = ap ++-precomp ♯♭-path

      ♯♭-path-⊗ : ⊗-postcomp ♯-hom* ys♯ ≡ ⊗-postcomp ♭YBActHom* (g ys)
      ♯♭-path-⊗ = ap₂ ⊗-postcomp {x = ♯-hom*} {♭YBActHom*} {ys♯} {g ys} ♯♭-path (♯♭-nat ys)

      --            b₁' ─────♯♭-nat nil ⊗ ♯♭-nat ys──────→ c₂'
      --            ↑  \                                  ^↑
      --            │   \                  sym G.-𝕀 ⊗ g ys │
      --            │    \              □               /  │
      --            │     \                            /   │
      --            │      \                          /    │
      --            │       \                        /     │
      --            │        b₁ ──𝕀 ⊗ ♯♭-nat ys──→ c₂      │
      --            │        ↑                     ↑       │
      --            │        │ (Λ (ys ♯))⁻¹        │       │
      -- ♯-⊗ nil ys │   □    │          □          │   □   │ G.-⊗ nil ys
      --            │        │        (Λ (g ys))⁻¹ │       │
      --            │        │                     │       │
      --            │        a₀ ────♯♭-nat ys────→ d₃      │
      --            │       /                        \     │
      --            │      /                          \    │
      --            │     /             □              \   │
      --            │    /                              \  │
      --            │   /                                \ │
      --            │  /                                  \│
      --            a₀' ────────────♯♭-nat ys────────────→ d₃'
      --
      ♯♭-nat-⊗-nil : Square (♯-⊗ (g* ♭) nil ys) (G.-⊗ nil ys) (♯♭-nat ys) (ap₂ B._⊗_ (♯♭-nat nil) (♯♭-nat ys))
      ♯♭-nat-⊗-nil =
        □-slide (□worm (⬭→⬭₀₀₁₁ (♯-Λ (g* ♭) ys))
                       (□-ap₂ B._⊗_ (□-symⱼ ♯♭-nat-𝕀) (⬭refl₀₀₁₁ (♯♭-nat ys)))
                       (□-rot₃ (G.-Λ ys))
                       (⬭refl₀₀₁₁ (♯♭-nat ys)))
                (homotopyNaturalSq' (λ b → sym (B.Λ b)) (♯♭-nat ys))

    ♯♭-nat-⊗ : (xs ys : SList A)
      → Square (♯-⊗ (g* ♭) xs ys) (G.-⊗ xs ys) (♯♭-nat (xs ++ ys)) (ap₂ B._⊗_ (♯♭-nat xs) (♯♭-nat ys))
    ♯♭-nat-⊗ xs ys =
      □-ap (λ s → s .fst xs)
        (F.♭-□ {p = ♯-⊗-path ys} {♭YBActHom-⊗-path ys} {♯♭-path-++ ys} {♯♭-path-⊗ ys}
          (λ i j _ → (♯♭-nat-⊗-nil ys □∙₀⬭ sym (♯-⊗-path-fst ys nil)) i j))
      □∙₀⬭ ♯-⊗-path-fst ys xs

  ♯♭ : (g : Σ (SList A → B) (S.SMG*Fun*Sq (SList* A) B*)) → (g ♭ ♯ , g ♭ ♯*) ≡ g
  ♯♭ g = S.SMG*Fun*Sq≡ (g ♭ ♯*) (g .snd) (S.smg*nat*sq (♯♭-nat g) (♯♭-nat-𝕀 g) (♯♭-nat-⊗ g))

  univ : isEquiv _♭
  univ = isoToIsEquiv (iso _♭ (λ f → f ♯ , f ♯*) ♭♯ ♯♭)

isFreeSList : isFreeSMG (SList* A) [_] ℓ'
isFreeSList {A = A} B* = Univ.univ A _ B*
