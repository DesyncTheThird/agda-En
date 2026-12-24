module En.MG where

open import En.Prelude
import En.SMG as S hiding ( SMG* ; SMG*Fun )

record MG*Sq {ℓ} (El : Type ℓ) : Type ℓ where
  no-eta-equality
  field
    𝕀 : El
    _⊗_ : El → El → El
  field
    α : (X Y Z : El) → (X ⊗ Y) ⊗ Z ≡ X ⊗ (Y ⊗ Z)
    Λ : (X : El) → 𝕀 ⊗ X ≡ X
    ρ : (X : El) → X ⊗ 𝕀 ≡ X
  field
    ▽ : (X Y : El) → Triangle₀₂₂₁ (sym (α X 𝕀 Y)) (ap (_⊗ Y) (ρ X)) (ap (X ⊗_) (Λ Y))

    ⬠₌ : (W X Y Z : El)
        → ((W ⊗ X) ⊗ Y) ⊗ Z ≡ W ⊗ (X ⊗ (Y ⊗ Z))
    ⬠₁ : (W X Y Z : El)
        → Triangle₀₁₂₀ (sym (α (W ⊗ X) Y Z)) (⬠₌ W X Y Z) (α W X (Y ⊗ Z))
    ⬠₂ : (W X Y Z : El)
        → Square (ap (_⊗ Z) (α W X Y)) (sym (ap (W ⊗_) (α X Y Z))) (⬠₌ W X Y Z) (α W (X ⊗ Y) Z)

    is-groupoid : isGroupoid El

  ⬠ : (W X Y Z : El)
    → Pentagon (α (W ⊗ X) Y Z) (α W X (Y ⊗ Z)) (ap (W ⊗_) (α X Y Z)) (α W (X ⊗ Y) Z) (ap (_⊗ Z) (α W X Y))
  ⬠ W X Y Z = pentagon (⬠₌ W X Y Z) (⬠₁ W X Y Z) (⬠₂ W X Y Z)

  Λ-α : (Y Z : El) → Triangle₀₁₂₂ (α 𝕀 Y Z) (Λ (Y ⊗ Z)) (ap (_⊗ Z) (Λ Y))
  Λ-α = sorry
    -- TODO: kelly's triangle for Λ and α (Λ-α)

  ρ-α : (X Y : El) → Triangle₀₁₂₂ (α X Y 𝕀) (ap (X ⊗_) (ρ Y)) (ρ (X ⊗ Y))
  ρ-α = sorry
    -- TODO: kelly's triangle for ρ and α (ρ-α)

  Λ𝕀≡ρ𝕀 : Bigon (Λ 𝕀) (ρ 𝕀)
  Λ𝕀≡ρ𝕀 = sorry
    -- TODO: unitors agree on the unit (Λ𝕀≡ρ𝕀)

open MG*Sq public

record MG*Fun*Sq {ℓ₁ ℓ₂}
  {A : Type ℓ₁} (A* : MG*Sq A)
  {B : Type ℓ₂} (B* : MG*Sq B)
  (f : A → B) : Type (ℓ-max ℓ₁ ℓ₂) where
  private
    module A = MG*Sq A*
    module B = MG*Sq B*
  field
    -𝕀 : f A.𝕀 ≡ B.𝕀
    -⊗ : (X Y : A) → f (X A.⊗ Y) ≡ f X B.⊗ f Y
  field
    -α₌ : (X Y Z : A)
        → f (X A.⊗ Y) B.⊗ f Z ≡ f X B.⊗ f (Y A.⊗ Z)
    -α₁ : (X Y Z : A)
        → Square
            (-⊗ (X A.⊗ Y) Z)
            (-⊗ X (Y A.⊗ Z))
            (ap f (A.α X Y Z))
            (-α₌ X Y Z)
    -α₂ : (X Y Z : A)
        → Square
            (ap (B._⊗ f Z) (-⊗ X Y))
            (ap (f X B.⊗_) (-⊗ Y Z))
            (-α₌ X Y Z)
            (B.α (f X) (f Y) (f Z))
    -Λ : (X : A)
        → Square
            (-⊗ A.𝕀 X)
            (sym (B.Λ (f X)))
            (ap f (A.Λ X))
            (ap (B._⊗ f X) -𝕀)
    -ρ : (X : A)
        → Square
            (-⊗ X A.𝕀)
            (sym (B.ρ (f X)))
            (ap f (A.ρ X))
            (ap (f X B.⊗_) -𝕀)

open MG*Fun*Sq public

SMG*Sq→MG*Sq : ∀ {ℓ} {El : Type ℓ} → S.SMG*Sq El → MG*Sq El
SMG*Sq→MG*Sq B* .𝕀 = B* .S.𝕀
SMG*Sq→MG*Sq B* ._⊗_ = B* .S._⊗_
SMG*Sq→MG*Sq B* .α = B* .S.α
SMG*Sq→MG*Sq B* .Λ = B* .S.Λ
SMG*Sq→MG*Sq B* .ρ = B* .S.ρ
SMG*Sq→MG*Sq B* .▽ = B* .S.▽
SMG*Sq→MG*Sq B* .⬠₌ = B* .S.⬠₌
SMG*Sq→MG*Sq B* .⬠₁ = B* .S.⬠₁
SMG*Sq→MG*Sq B* .⬠₂ = B* .S.⬠₂
SMG*Sq→MG*Sq B* .is-groupoid = B* .S.is-groupoid

SMG*Fun*Sq→MG*Fun*Sq : ∀ {ℓ₁ ℓ₂}
  {A : Type ℓ₁} {A* : S.SMG*Sq A} {B : Type ℓ₂} {B* : S.SMG*Sq B} {f : A → B}
  → S.SMG*Fun*Sq A* B* f → MG*Fun*Sq (SMG*Sq→MG*Sq A*) (SMG*Sq→MG*Sq B*) f
SMG*Fun*Sq→MG*Fun*Sq f* .-𝕀 = f* .S.-𝕀
SMG*Fun*Sq→MG*Fun*Sq f* .-⊗ = f* .S.-⊗
SMG*Fun*Sq→MG*Fun*Sq f* .-α₌ = f* .S.-α₌
SMG*Fun*Sq→MG*Fun*Sq f* .-α₁ = f* .S.-α₁
SMG*Fun*Sq→MG*Fun*Sq f* .-α₂ = f* .S.-α₂
SMG*Fun*Sq→MG*Fun*Sq f* .-Λ = f* .S.-Λ
SMG*Fun*Sq→MG*Fun*Sq f* .-ρ = f* .S.-ρ

module _ {ℓ₁ ℓ₂ ℓ₃}
  {A : Type ℓ₁} {A* : MG*Sq A}
  {B : Type ℓ₂} {B* : MG*Sq B}
  {C : Type ℓ₃} {C* : MG*Sq C}
  {f : A → B} {g : B → C}
  (f* : MG*Fun*Sq A* B* f) (g* : MG*Fun*Sq B* C* g) where

  private
    module A = MG*Sq A*
    module C = MG*Sq C*
    module f* = MG*Fun*Sq f*
    module g* = MG*Fun*Sq g*

    gf-⊗ : (X Y : A) → g (f (X A.⊗ Y)) ≡ g (f X) C.⊗ g (f Y)
    gf-⊗ X Y = ap g (f*.-⊗ X Y) ∙ g*.-⊗ (f X) (f Y)

  compMG*Fun*Sq : MG*Fun*Sq A* C* (g ∘ f)
  compMG*Fun*Sq .-𝕀 = ap g f*.-𝕀 ∙ g*.-𝕀
  compMG*Fun*Sq .-⊗ = gf-⊗
  compMG*Fun*Sq .-α₌ X Y Z = sym (gf-⊗ (X A.⊗ Y) Z) ∙∙ ap (g ∘ f) (A.α X Y Z) ∙∙ gf-⊗ X (Y A.⊗ Z)
  compMG*Fun*Sq .-α₁ X Y Z = ∙∙-fill₅₀₃₄ (sym (gf-⊗ (X A.⊗ Y) Z)) (ap (g ∘ f) (A.α X Y Z)) (sym (gf-⊗ X (Y A.⊗ Z)))
  compMG*Fun*Sq .-α₂ = sorry
    -- TODO: composite of MG functors preserves α (compMG*Fun*Sq-α₂)
  compMG*Fun*Sq .-Λ = sorry
    -- TODO: composite of MG functors preserves Λ (compMG*Fun*Sq-Λ)
  compMG*Fun*Sq .-ρ = sorry
    -- TODO: composite of MG functors preserves ρ (compMG*Fun*Sq-ρ)

Endo* : ∀ {ℓ} {X : Type ℓ} → isGroupoid X → MG*Sq (X → X)
Endo* isGroupoidX .𝕀 = idfun _
Endo* isGroupoidX ._⊗_ f g = f ∘ g
Endo* isGroupoidX .α f g h = refl
Endo* isGroupoidX .Λ f = refl
Endo* isGroupoidX .ρ f = refl
Endo* isGroupoidX .▽ f g = refl
Endo* isGroupoidX .⬠₌ f g h k = refl
Endo* isGroupoidX .⬠₁ f g h k = refl
Endo* isGroupoidX .⬠₂ f g h k = refl
Endo* isGroupoidX .is-groupoid = isGroupoidΠ λ _ → isGroupoidX

record MG*Nat*Sq {ℓ ℓ'}
  {A : Type ℓ } {A* : MG*Sq A}
  {B : Type ℓ'} {B* : MG*Sq B}
  {f g : A → B}
  (f* : MG*Fun*Sq A* B* f)
  (g* : MG*Fun*Sq A* B* g)
  : Type (ℓ-max ℓ ℓ') where
  constructor mg*nat*sq
  private
    module A = MG*Sq A*
    module B = MG*Sq B*
    module f* = MG*Fun*Sq f*
    module g* = MG*Fun*Sq g*
  field
    nat : (X : A) → f X ≡ g X
    nat-𝕀 : Triangle₀₂₂₁ (nat A.𝕀) (g* .-𝕀) (f* .-𝕀)
    nat-⊗ : (X Y : A) → Square (f* .-⊗ X Y) (g* .-⊗ X Y) (nat (X A.⊗ Y)) (ap₂ B._⊗_ (nat X) (nat Y))

module _ {ℓ ℓ'}
  {A : Type ℓ } {A* : MG*Sq A}
  {B : Type ℓ'} {B* : MG*Sq B}
  {f g : A → B}
  (f* : MG*Fun*Sq A* B* f)
  (g* : MG*Fun*Sq A* B* g)
  where

  private
    module A = MG*Sq A*
    module B = MG*Sq B*

  open MG*Nat*Sq

  private
    nat-α-worm : (s : MG*Nat*Sq f* g*) (X Y Z : A)
      → □Wormhole (ap f (A.α X Y Z)) (s .nat (X A.⊗ (Y A.⊗ Z))) (ap g (A.α X Y Z)) (s .nat ((X A.⊗ Y) A.⊗ Z))
          (f* .-α₌ X Y Z) (ap₂ B._⊗_ (s .nat X) (s .nat (Y A.⊗ Z))) (g* .-α₌ X Y Z) (ap₂ B._⊗_ (s .nat (X A.⊗ Y)) (s .nat Z))
    nat-α-worm s X Y Z = □worm (f* .-α₁ X Y Z) (s .nat-⊗ X (Y A.⊗ Z))
      (g* .-α₁ X Y Z) (s .nat-⊗ (X A.⊗ Y) Z)

  lemma : (s : MG*Nat*Sq f* g*) → PathP (λ i → MG*Fun*Sq A* B* (λ x → MG*Nat*Sq.nat s x i)) f* g*
  lemma (mg*nat*sq nat nat-𝕀 nat-⊗) i .-𝕀 = nat-𝕀 i
  lemma (mg*nat*sq nat nat-𝕀 nat-⊗) i .-⊗ X Y = nat-⊗ X Y i
  lemma (mg*nat*sq nat nat-𝕀 nat-⊗) i .-α₌ X Y Z j =
    □-slide (nat-α-worm (mg*nat*sq nat nat-𝕀 nat-⊗) X Y Z) (homotopyNaturalSq nat (A.α X Y Z)) i j

  lemma (mg*nat*sq nat nat-𝕀 nat-⊗) k .-α₁ X Y Z i j =
    isGroupoid→Cube
      (λ j k → nat-⊗ (X A.⊗ Y) Z k j)
      (λ j k → nat-⊗ X (Y A.⊗ Z) k j)
      (λ i k → nat (A.α X Y Z i) k)
      (λ i k → □-slide (nat-α-worm (mg*nat*sq nat nat-𝕀 nat-⊗) X Y Z) (homotopyNaturalSq nat (A.α X Y Z)) k i)
      (f* .-α₁ X Y Z) (g* .-α₁ X Y Z) B.is-groupoid i j k

  lemma (mg*nat*sq nat nat-𝕀 nat-⊗) k .-α₂ X Y Z i j =
    isGroupoid→Cube
      (λ j k → nat-⊗ X Y k j B.⊗ nat Z k)
      (λ j k → nat X k B.⊗ nat-⊗ Y Z k j)
      (λ i k → □-slide (nat-α-worm (mg*nat*sq nat nat-𝕀 nat-⊗) X Y Z) (homotopyNaturalSq nat (A.α X Y Z)) k i)
      (λ i k → B.α (nat X k) (nat Y k) (nat Z k) i)
      (f* .-α₂ X Y Z ) (g* .-α₂ X Y Z) B.is-groupoid i j k

  lemma (mg*nat*sq nat nat-𝕀 nat-⊗) k .-Λ X i j =
    isGroupoid→Cube
      (λ j k → nat-⊗ A.𝕀 X k j)
      (λ j k → B.Λ (nat X k) (~ j))
      (λ i k → nat (A.Λ X i) k)
      (λ i k → nat-𝕀 k i B.⊗ nat X k)
      (f* .-Λ X)
      (g* .-Λ X)
      (B* .is-groupoid) i j k
  lemma (mg*nat*sq nat nat-𝕀 nat-⊗) k .-ρ X i j =
    isGroupoid→Cube
      (λ j k → nat-⊗ X A.𝕀 k j)
      (λ j k →  B.ρ (nat X k) (~ j))
      (λ i k → nat (A.ρ X i) k)
      (λ i k → nat X k B.⊗ nat-𝕀 k i)
      (f* .-ρ X)
      (g* .-ρ X)
      (B.is-groupoid)
      i
      j
      k

  MG*Fun*Sq≡ : MG*Nat*Sq f* g* → (f , f*) ≡ (g , g*)
  MG*Fun*Sq≡ s@(mg*nat*sq nat nat-𝕀 nat-⊗) =
    ΣPathP (funExt nat , lemma s)
