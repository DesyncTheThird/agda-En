-- {-# OPTIONS --show-implicit #-}
module En.SMG where

open import En.Prelude
open import Cubical.Reflection.RecordEquiv

record SMG* {ℓ} (El : Type ℓ) : Type ℓ where
  constructor smg*
  field
    𝕀 : El
    _⊗_ : El → El → El
  field
    α : (X Y Z : El) → (X ⊗ Y) ⊗ Z ≡ X ⊗ (Y ⊗ Z)
    Λ : (X : El) → 𝕀 ⊗ X ≡ X
    ρ : (X : El) → X ⊗ 𝕀 ≡ X
    β : (X Y : El) → X ⊗ Y ≡ Y ⊗ X
  field
    ▽ : (X Y : El) → sym (α X 𝕀 Y) ∙ ap (_⊗ Y) (ρ X) ≡ ap (X ⊗_) (Λ Y)
    ⬠ : (W X Y Z : El)
      → α (W ⊗ X) Y Z ∙ α W X (Y ⊗ Z)
      ≡ ap (_⊗ Z) (α W X Y) ∙ α W (X ⊗ Y) Z ∙ ap (W ⊗_) (α X Y Z)
    ⬡ : (X Y Z : El)
      → α X Y Z ∙ β X (Y ⊗ Z) ∙ α Y Z X
      ≡ ap (_⊗ Z) (β X Y) ∙ α Y X Z ∙ ap (Y ⊗_) (β X Z)
    β² : (X Y : El) → β X Y ∙ β Y X ≡ refl
    is-groupoid : isGroupoid El

  ⊗-bi : {X X' Y Y' : El} (p : X ≡ X') (q : Y ≡ Y')
    → Square (ap (_⊗ Y) p) (ap (_⊗ Y') p) (ap (X ⊗_) q) ( ap (X' ⊗_) q)
  ⊗-bi p q i j = p j ⊗ q i

  Λ-nat : {X Y : El} (p : X ≡ Y) → Λ X ∙ p ≡ ap (𝕀 ⊗_) p ∙ Λ Y
  Λ-nat p = homotopyNatural {f = λ X → 𝕀 ⊗ X} {g = λ X → X} Λ p

  ρ-nat : {X Y : El} (p : X ≡ Y) → ρ X ∙ p ≡ ap (_⊗ 𝕀) p ∙ ρ Y
  ρ-nat p = homotopyNatural ρ p

  α-nat : {X X' Y Y' Z Z' : El}
    (p : X ≡ X') (q : Y ≡ Y') (r : Z ≡ Z')
    → Square (ap₃ (λ X Y Z → (X ⊗ Y) ⊗ Z) p q r) (ap₃ (λ X Y Z → X ⊗ (Y ⊗ Z)) p q r) (α X Y Z) (α X' Y' Z')
  α-nat p q r i j = α (p j) (q j) (r j) i

record SMG*Fun {ℓ₁ ℓ₂}
  {A : Type ℓ₁} (A* : SMG* A)
  {B : Type ℓ₂} (B* : SMG* B)
  (f : A → B) : Type (ℓ-max ℓ₁ ℓ₂) where
  constructor smg*fun
  private
    module A = SMG* A*
    module B = SMG* B*
  field
    -𝕀 : f A.𝕀 ≡ B.𝕀
    -⊗ : (X Y : A) → f (X A.⊗ Y) ≡ f X B.⊗ f Y
  field
    -α : (X Y Z : A)
        → ap f (A.α X Y Z) ∙ -⊗ X (Y A.⊗ Z) ∙ ap (f X B.⊗_) (-⊗ Y Z)
        ≡ -⊗ (X A.⊗ Y) Z ∙ ap (B._⊗ f Z) (-⊗ X Y) ∙ B.α (f X) (f Y) (f Z)
    -Λ : (X : A) → ap f (A.Λ X) ≡ -⊗ (A.𝕀) X ∙ ap (B._⊗ f X) -𝕀 ∙ B.Λ (f X)
    -ρ : (X : A) → ap f (A.ρ X) ≡ -⊗ X (A.𝕀) ∙ ap (f X B.⊗_) -𝕀 ∙ B.ρ (f X)
    -β : (X Y : A) → ap f (A.β X Y) ∙ -⊗ Y X ≡ -⊗ X Y ∙ B.β (f X) (f Y)

open SMG*Fun public

record SMG*Sq {ℓ} (El : Type ℓ) : Type ℓ where
  no-eta-equality
  constructor smg*sq
  field
    𝕀 : El
    _⊗_ : El → El → El
  field
    α : (X Y Z : El) → (X ⊗ Y) ⊗ Z ≡ X ⊗ (Y ⊗ Z)
    Λ : (X : El) → 𝕀 ⊗ X ≡ X
    ρ : (X : El) → X ⊗ 𝕀 ≡ X
    β : (X Y : El) → X ⊗ Y ≡ Y ⊗ X
  field
    ▽ : (X Y : El) → Triangle₀₂₂₁ (sym (α X 𝕀 Y)) (ap (_⊗ Y) (ρ X)) (ap (X ⊗_) (Λ Y))

    ⬠₌ : (W X Y Z : El)
        → ((W ⊗ X) ⊗ Y) ⊗ Z ≡ W ⊗ (X ⊗ (Y ⊗ Z))
    ⬠₁ : (W X Y Z : El)
        → Triangle₀₁₂₀ (sym (α (W ⊗ X) Y Z)) (⬠₌ W X Y Z) (α W X (Y ⊗ Z))
    ⬠₂ : (W X Y Z : El)
        → Square (ap (_⊗ Z) (α W X Y)) (sym (ap (W ⊗_) (α X Y Z))) (⬠₌ W X Y Z) (α W (X ⊗ Y) Z)

    ⬡₌ : (X Y Z : El)
        → (X ⊗ Y) ⊗ Z ≡ Y ⊗ (Z ⊗ X)
    ⬡₁ : (X Y Z : El)
        → Square (sym (α X Y Z)) (α Y Z X) (β X (Y ⊗ Z)) (⬡₌ X Y Z)
    ⬡₂ : (X Y Z : El)
        → Square (ap (_⊗ Z) (β X Y)) (ap (Y ⊗_) (sym (β X Z))) (⬡₌ X Y Z) (α Y X Z)

    β² : (X Y : El) → β Y X ≡ sym (β X Y)

    is-groupoid : isGroupoid El

  ⬠ : (W X Y Z : El)
    → Pentagon (α (W ⊗ X) Y Z) (α W X (Y ⊗ Z)) (ap (W ⊗_) (α X Y Z)) (α W (X ⊗ Y) Z) (ap (_⊗ Z) (α W X Y))
  ⬠ W X Y Z = pentagon (⬠₌ W X Y Z) (⬠₁ W X Y Z) (⬠₂ W X Y Z)

  ⬡ : (X Y Z : El)
    → Hexagon (α X Y Z) (β X (Y ⊗ Z)) (α Y Z X) (ap (Y ⊗_) (β X Z)) (α Y X Z) (ap (_⊗ Z) (β X Y))
  ⬡ X Y Z = hexagon (⬡₌ X Y Z) (⬡₁ X Y Z) (⬡₂ X Y Z)

  Λ-nat*sq' : {X Y : El} (p : X ≡ Y) → Square (Λ X) (Λ Y) (ap (𝕀 ⊗_) p) p
  Λ-nat*sq' p = homotopyNaturalSq' Λ p

  ρ-nat*sq : {X Y : El} (p : X ≡ Y) → Square (ap (_⊗ 𝕀) p) p (ρ X) (ρ Y)
  ρ-nat*sq p = homotopyNaturalSq ρ p

  ⊗-bi : {X X' Y Y' : El} (p : X ≡ X') (q : Y ≡ Y')
    → Square (ap (_⊗ Y) p) (ap (_⊗ Y') p) (ap (X ⊗_) q) (ap (X' ⊗_) q)
  ⊗-bi p q i j = p j ⊗ q i

  α-nat : {X X' Y Y' Z Z' : El}
    (p : X ≡ X') (q : Y ≡ Y') (r : Z ≡ Z')
    → Square (ap₃ (λ X Y Z → (X ⊗ Y) ⊗ Z) p q r) (ap₃ (λ X Y Z → X ⊗ (Y ⊗ Z)) p q r) (α X Y Z) (α X' Y' Z')
  α-nat p q r i j = α (p j) (q j) (r j) i

  β-nat' : {X X' Y Y' : El} (p : X ≡ X') (q : Y ≡ Y')
    → Square (β X Y) (β X' Y') (ap₂ _⊗_ p q) (ap₂ _⊗_ q p)
  β-nat' p q i j = β (p i) (q i) j

  β-nat : {X X' Y Y' : El} (p : X ≡ X') (q : Y ≡ Y')
    → Square (ap₂ _⊗_ p q) (ap₂ _⊗_ q p) (β X Y) (β X' Y')
  β-nat p q i j = β (p j) (q j) i

open SMG*Sq public

record SMG*Fun*Sq {ℓ₁ ℓ₂}
  {A : Type ℓ₁} (A* : SMG*Sq A)
  {B : Type ℓ₂} (B* : SMG*Sq B)
  (f : A → B) : Type (ℓ-max ℓ₁ ℓ₂) where
  constructor smg*fun*sq
  private
    module A = SMG*Sq A*
    module B = SMG*Sq B*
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

    -β : (X Y : A) → Square (-⊗ X Y) (-⊗ Y X) (ap f (A.β X Y)) (B.β (f X) (f Y))


open SMG*Fun*Sq public

unquoteDecl SMG*Fun*SqIsoΣ = declareRecordIsoΣ SMG*Fun*SqIsoΣ (quote SMG*Fun*Sq)

private
  isSetSquareFromGroupoid : ∀ {ℓ} {X : Type ℓ}
    (X-is-groupoid : isGroupoid X)
    {x₀₀ x₀₁ x₁₀ x₁₁ : X}
    (x₀₋ : x₀₀ ≡ x₀₁)
    (x₁₋ : x₁₀ ≡ x₁₁)
    (x₋₀ : x₀₀ ≡ x₁₀)
    (x₋₁ : x₀₁ ≡ x₁₁)
    → isSet (Square x₀₋ x₁₋ x₋₀ x₋₁)
  isSetSquareFromGroupoid X-is-groupoid {x₁₀ = x₁₀} {x₁₁ = x₁₁} x₀₋ x₁₋ x₋₀ x₋₁ =
    isOfHLevelPathP 2 (X-is-groupoid x₁₀ x₁₁) x₀₋ x₁₋

SMG*Fun*Sq-isSet : ∀ {ℓ} {A : Type ℓ} {A* : SMG*Sq A} {B : Type ℓ} {B* : SMG*Sq B} (f : A → B)
    → isSet (SMG*Fun*Sq A* B* f)
SMG*Fun*Sq-isSet {B* = B*} f =
  let module B = SMG*Sq B* in
  isOfHLevelRetractFromIso 2 SMG*Fun*SqIsoΣ
    (isSetΣ (B.is-groupoid _ _) λ _ →
    isSetΣ (isSetΠ2 λ _ _ → B.is-groupoid _ _) λ _ →
    isSetΣ (isSetΠ3 λ _ _ _ → B.is-groupoid _ _) λ _ →
    isSetΣ (isSetΠ3 λ _ _ _ → isSetSquareFromGroupoid B.is-groupoid _ _ _ _) λ _ →
    isSetΣ (isSetΠ3 λ _ _ _ → isSetSquareFromGroupoid B.is-groupoid _ _ _ _) λ _ →
    isSetΣ (isSetΠ λ _ → isSetSquareFromGroupoid B.is-groupoid _ _ _ _) λ _ →
    isSetΣ (isSetΠ λ _ → isSetSquareFromGroupoid B.is-groupoid _ _ _ _) λ _ →
    isSetΠ2 λ _ _ → isSetSquareFromGroupoid B.is-groupoid _ _ _ _)

idSMG*Fun*Sq : ∀ {ℓ} {A : Type ℓ} (A* : SMG*Sq A) → SMG*Fun*Sq A* A* (idfun A)
idSMG*Fun*Sq A* .-𝕀 = refl
idSMG*Fun*Sq A* .-⊗ X Y = refl
idSMG*Fun*Sq A* .-α₌ X Y Z = A* .α X Y Z
idSMG*Fun*Sq A* .-α₁ X Y Z i j = A* .α X Y Z i
idSMG*Fun*Sq A* .-α₂ X Y Z i j = A* .α X Y Z i
idSMG*Fun*Sq A* .-Λ X i j = A* .Λ X (i ∧ ~ j)
idSMG*Fun*Sq A* .-ρ X i j = A* .ρ X (i ∧ ~ j)
idSMG*Fun*Sq A* .-β X Y i j = A* .β X Y i

compSMG*Fun*Sq : ∀ {ℓ₁ ℓ₂ ℓ₃}
  {A : Type ℓ₁} {A* : SMG*Sq A}
  {B : Type ℓ₂} {B* : SMG*Sq B}
  {C : Type ℓ₃} {C* : SMG*Sq C}
  {f : A → B} {g : B → C}
  → SMG*Fun*Sq A* B* f → SMG*Fun*Sq B* C* g → SMG*Fun*Sq A* C* (g ∘ f)
compSMG*Fun*Sq {A = A} {A*} {B} {B*} {C} {C*} {f} {g} F G = H
  where
  module A = SMG*Sq A*
  module B = SMG*Sq B*
  module C = SMG*Sq C*
  module F = SMG*Fun*Sq F
  module G = SMG*Fun*Sq G

  H-𝕀 : g (f A.𝕀) ≡ C.𝕀
  H-𝕀 = ap g F.-𝕀 ∙ G.-𝕀

  H-⊗ : (X Y : A) → g (f (X A.⊗ Y)) ≡ g (f X) C.⊗ g (f Y)
  H-⊗ X Y = ap g (F.-⊗ X Y) ∙ G.-⊗ (f X) (f Y)

  H-α₌ : (X Y Z : A)
      → g (f (X A.⊗ Y)) C.⊗ g (f Z) ≡ g (f X) C.⊗ g (f (Y A.⊗ Z))
  H-α₌ X Y Z = sym (H-⊗ (X A.⊗ Y) Z)
               ∙∙ ap (λ x → g (f x)) (A.α X Y Z)
               ∙∙ H-⊗ X (Y A.⊗ Z)

  H-α₁ : (X Y Z : A)
    → Square (H-⊗ (X A.⊗ Y) Z) (H-⊗ X (Y A.⊗ Z))
             (ap (λ x → g (f x)) (A.α X Y Z)) (H-α₌ X Y Z)
  H-α₁ X Y Z = ∙∙-fill₅₀₃₄ (sym (H-⊗ (X A.⊗ Y) Z))
                 (ap (λ x → g (f x)) (A.α X Y Z))
                 (sym (H-⊗ X (Y A.⊗ Z)))

  P : (X Y Z : A)
    → PathP (λ k → G.-⊗ (f (X A.⊗ Y)) (f Z) k ≡ G.-⊗ (f X) (f (Y A.⊗ Z)) k)
            (ap g (F.-α₌ X Y Z)) (H-α₌ X Y Z)
  P X Y Z k i =
    hcomp (λ m → λ { (i = i0) → compPath-filler' (ap g (F.-⊗ (X A.⊗ Y) Z))
                                  (G.-⊗ (f (X A.⊗ Y)) (f Z)) (~ m) k
                   ; (i = i1) → compPath-filler' (ap g (F.-⊗ X (Y A.⊗ Z)))
                                  (G.-⊗ (f X) (f (Y A.⊗ Z))) (~ m) k
                   ; (k = i0) → g (F.-α₁ X Y Z i m)
                   ; (k = i1) → H-α₌ X Y Z i })
          (H-α₁ X Y Z i k)

  Q : (X Y Z : A)
    → Square (ap (λ W → g W C.⊗ g (f Z)) (F.-⊗ X Y))
             (ap (λ W → g (f X) C.⊗ g W) (F.-⊗ Y Z))
             (H-α₌ X Y Z)
             (G.-α₌ (f X) (f Y) (f Z))
  Q X Y Z i j =
    hcomp (λ k → λ { (i = i0) → G.-⊗ (F.-⊗ X Y j) (f Z) k
                   ; (i = i1) → G.-⊗ (f X) (F.-⊗ Y Z j) k
                   ; (j = i0) → P X Y Z k i
                   ; (j = i1) → G.-α₁ (f X) (f Y) (f Z) i k })
          (g (F.-α₂ X Y Z i j))

  R : (X : A)
     → Square (ap g (sym (B.Λ (f X))) ∙ G.-⊗ B.𝕀 (f X)) (sym (C.Λ (g (f X))))
              (λ _ → g (f X)) (ap (C._⊗ g (f X)) G.-𝕀)
  R X k j =
    hcomp (λ l → λ { (k = i0) → compPath-filler' (ap g (sym (B.Λ (f X)))) (G.-⊗ B.𝕀 (f X)) l j
                   ; (k = i1) → sym (C.Λ (g (f X))) j
                   ; (j = i0) → g (B.Λ (f X) (k ∨ l))
                   ; (j = i1) → G.-𝕀 k C.⊗ g (f X) })
          (G.-Λ (f X) k j)

  S : (X : A)
     → Square (ap g (sym (B.ρ (f X))) ∙ G.-⊗ (f X) B.𝕀) (sym (C.ρ (g (f X))))
              (λ _ → g (f X)) (ap (g (f X) C.⊗_) G.-𝕀)
  S X k j =
    hcomp (λ l → λ { (k = i0) → compPath-filler' (ap g (sym (B.ρ (f X)))) (G.-⊗ (f X) B.𝕀) l j
                   ; (k = i1) → sym (C.ρ (g (f X))) j
                   ; (j = i0) → g (B.ρ (f X) (k ∨ l))
                   ; (j = i1) → g (f X) C.⊗ G.-𝕀 k })
          (G.-ρ (f X) k j)

  H-α₂-□Wormhole : (X Y Z : A)
    → □Wormhole
      (ap (C._⊗ g (f Z)) (ap g (F.-⊗ X Y)) ∙ ap (C._⊗ g (f Z)) (G.-⊗ (f X) (f Y)))
      (C.α (g (f X)) (g (f Y)) (g (f Z)))
      (ap (g (f X) C.⊗_) (ap g (F.-⊗ Y Z)) ∙ ap (g (f X) C.⊗_) (G.-⊗ (f Y) (f Z)))
      (H-α₌ X Y Z)
      (ap (C._⊗ g (f Z)) (ap g (F.-⊗ X Y) ∙ G.-⊗ (f X) (f Y)))
      (C.α (g (f X)) (g (f Y)) (g (f Z)))
      (ap (g (f X) C.⊗_) (ap g (F.-⊗ Y Z) ∙ G.-⊗ (f Y) (f Z)))
      (H-α₌ X Y Z)
  H-α₂-□Wormhole X Y Z =
    □worm
      (λ i j → ap-∙ (C._⊗ g (f Z)) (ap g (F.-⊗ X Y)) (G.-⊗ (f X) (f Y)) (~ j) i)
      (λ i j → C.α (g (f X)) (g (f Y)) (g (f Z)) i)
      (λ i j → ap-∙ (g (f X) C.⊗_) (ap g (F.-⊗ Y Z)) (G.-⊗ (f Y) (f Z)) (~ j) i)
      (λ i j → H-α₌ X Y Z i)

  H : SMG*Fun*Sq A* C* (λ x → g (f x))
  H .-𝕀 = H-𝕀
  H .-⊗ = H-⊗
  H .-α₌ = H-α₌
  H .-α₁ = H-α₁
  H .-α₂ X Y Z i j = 
    hcomp (λ k → λ { (i = i0) → ap-∙ (C._⊗ g (f Z)) (ap g (F.-⊗ X Y)) (G.-⊗ (f X) (f Y)) (~ k) j
                   ; (i = i1) → ap-∙ (g (f X) C.⊗_) (ap g (F.-⊗ Y Z)) (G.-⊗ (f Y) (f Z)) (~ k) j
                   ; (j = i0) → H-α₌ X Y Z i
                   ; (j = i1) → C.α (g (f X)) (g (f Y)) (g (f Z)) i })
          ((Q X Y Z i ∙ G.-α₂ (f X) (f Y) (f Z) i) j)
  H .-Λ X i j =
    hcomp (λ k → λ { (i = i0) → H-⊗ A.𝕀 X j
                   ; (i = i0) → H-⊗ A.𝕀 X j
                   ; (i = i1) → R X k j
                   ; (j = i0) → g (f (A.Λ X i))
                   ; (j = i1) → compPath-filler (ap g F.-𝕀) G.-𝕀 k i C.⊗ g (f X) })
          ((ap g (F.-Λ X i) ∙ G.-⊗ (F.-𝕀 i) (f X)) j)
  H .-ρ X i j =
    hcomp (λ k → λ { (i = i0) → H-⊗ X A.𝕀 j
                   ; (i = i0) → H-⊗ X A.𝕀 j
                   ; (i = i1) → S X k j
                   ; (j = i0) → g (f (A.ρ X i))
                   ; (j = i1) → g (f X) C.⊗ compPath-filler (ap g F.-𝕀) G.-𝕀 k i })
          ((ap g (F.-ρ X i) ∙ G.-⊗ (f X) (F.-𝕀 i)) j)
  H .-β X Y i = ap g (F.-β X Y i) ∙ G.-β (f X) (f Y) i

record SMG*Nat*Sq {ℓ ℓ'}
  {A : Type ℓ } {A* : SMG*Sq A}
  {B : Type ℓ'} {B* : SMG*Sq B}
  {f g : A → B}
  (f* : SMG*Fun*Sq A* B* f)
  (g* : SMG*Fun*Sq A* B* g)
  : Type (ℓ-max ℓ ℓ') where
  constructor smg*nat*sq
  private
    module A = SMG*Sq A*
    module B = SMG*Sq B*
    module f* = SMG*Fun*Sq f*
    module g* = SMG*Fun*Sq g*
  field
    nat : (X : A) → f X ≡ g X
    nat-𝕀 : Triangle₀₂₂₁ (nat A.𝕀) (g* .-𝕀) (f* .-𝕀)
    nat-⊗ : (X Y : A) → Square (f* .-⊗ X Y) (g* .-⊗ X Y) (nat (X A.⊗ Y)) (ap₂ B._⊗_ (nat X) (nat Y))

module _ {ℓ ℓ'}
  {A : Type ℓ } {A* : SMG*Sq A}
  {B : Type ℓ'} {B* : SMG*Sq B}
  {f g : A → B}
  (f* : SMG*Fun*Sq A* B* f)
  (g* : SMG*Fun*Sq A* B* g)
  where

  private
    module A = SMG*Sq A*
    module B = SMG*Sq B*

  open SMG*Nat*Sq

  -- _⊗A_ = SMG*Sq._⊗_
  -- _⊗B_ = B*._⊗_

  -- lemma2 : (s : SMG*Nat*Sq f* g*) (i : I) (X : A) → Square (s .nat-⊗ A.𝕀 X i) (sym (B.Λ (nat s X i)))
  --        (ap (λ x → nat s x i) (A.Λ X)) (ap (B._⊗ nat s X i) (s .nat-𝕀 i))
  -- lemma2 s i X = {!!}
  --   -- isGroupoid→Cube
  --   -- {c₀₀₀ = f (A.𝕀 A.⊗ X)} {c₀₀₁ = g (A.𝕀 A.⊗ X)} {c₀₁₀ = f A.𝕀 B.⊗ f X} {c₀₁₁ = g A.𝕀 B.⊗ g X}
  --   --   {c₁₀₀ = f X} {c₁₀₁ = g X} {c₁₁₀ = B.𝕀 B.⊗ f X} {c₁₁₁ = B.𝕀 B.⊗ g X}
  --   -- {c₀₀₋ = s .nat (A.𝕀 A.⊗ X)} {c₀₁₋ = ap₂ B._⊗_ (s .nat A.𝕀) (s .nat X)}
  --   -- {c₀₋₀ = s .nat-⊗ A.𝕀 X i0} {c₀₋₁ = s .nat-⊗ A.𝕀 X i1}
  --   -- {c₁₀₋ = s .nat X} {c₁₁₋ = ap (B.𝕀 B.⊗_) (s .nat X)}
  --   -- {c₁₋₀ = sym (B.Λ (f X))} {c₁₋₁ = sym (B.Λ (g X))}
  --   -- {c₋₀₀ = ap f (A.Λ X)} {c₋₀₁ = ap g (A.Λ X)}
  --   -- {c₋₁₀ = ap (B._⊗ f X) (f* .-𝕀)} {c₋₁₁ = ap (B._⊗ g X) (g* .-𝕀)}
  --   --   (flipSquare (s .nat-⊗ A.𝕀 X)) {!!} {!!} {!!} {!!} {!!} B.is-groupoid i j k

  private
    nat-α-worm : (s : SMG*Nat*Sq f* g*) (X Y Z : A)
      → □Wormhole (ap f (A.α X Y Z)) (s .nat (X A.⊗ (Y A.⊗ Z))) (ap g (A.α X Y Z)) (s .nat ((X A.⊗ Y) A.⊗ Z))
          (f* .-α₌ X Y Z) (ap₂ B._⊗_ (s .nat X) (s .nat (Y A.⊗ Z))) (g* .-α₌ X Y Z) (ap₂ B._⊗_ (s .nat (X A.⊗ Y)) (s .nat Z))
    nat-α-worm s X Y Z = □worm (f* .-α₁ X Y Z) (s .nat-⊗ X (Y A.⊗ Z))
      (g* .-α₁ X Y Z) (s .nat-⊗ (X A.⊗ Y) Z)

  lemma : (s : SMG*Nat*Sq f* g*) → PathP (λ i → SMG*Fun*Sq A* B* (λ x → SMG*Nat*Sq.nat s x i)) f* g*
  -- lemma s i =
  --   smg*fun*sq (s .nat-𝕀 i) (λ X Y → s .nat-⊗ X Y i) {!!} {!!} {!!} {!!} {!!} {!!}

  lemma (smg*nat*sq nat nat-𝕀 nat-⊗) i .-𝕀 = nat-𝕀 i
  lemma (smg*nat*sq nat nat-𝕀 nat-⊗) i .-⊗ X Y = nat-⊗ X Y i
  lemma (smg*nat*sq nat nat-𝕀 nat-⊗) i .-α₌ X Y Z j =
    □-slide (nat-α-worm (smg*nat*sq nat nat-𝕀 nat-⊗) X Y Z) (homotopyNaturalSq nat (A.α X Y Z)) i j

  lemma (smg*nat*sq nat nat-𝕀 nat-⊗) k .-α₁ X Y Z i j =
    isGroupoid→Cube
      (λ j k → nat-⊗ (X A.⊗ Y) Z k j)
      (λ j k → nat-⊗ X (Y A.⊗ Z) k j)
      (λ i k → nat (A.α X Y Z i) k)
      (λ i k → □-slide (nat-α-worm (smg*nat*sq nat nat-𝕀 nat-⊗) X Y Z) (homotopyNaturalSq nat (A.α X Y Z)) k i)
      (f* .-α₁ X Y Z) (g* .-α₁ X Y Z) B.is-groupoid i j k

  lemma (smg*nat*sq nat nat-𝕀 nat-⊗) k .-α₂ X Y Z i j =
    isGroupoid→Cube
      (λ j k → nat-⊗ X Y k j B.⊗ nat Z k)
      (λ j k → nat X k B.⊗ nat-⊗ Y Z k j)
      (λ i k → □-slide (nat-α-worm (smg*nat*sq nat nat-𝕀 nat-⊗) X Y Z) (homotopyNaturalSq nat (A.α X Y Z)) k i)
      (λ i k → B.α (nat X k) (nat Y k) (nat Z k) i)
      (f* .-α₂ X Y Z ) (g* .-α₂ X Y Z) B.is-groupoid i j k

  lemma (smg*nat*sq nat nat-𝕀 nat-⊗) k .-Λ X i j =
    isGroupoid→Cube
      (λ j k → nat-⊗ A.𝕀 X k j)
      (λ j k → B.Λ (nat X k) (~ j))
      (λ i k → nat (A.Λ X i) k)
      (λ i k → nat-𝕀 k i B.⊗ nat X k)
      (f* .-Λ X)
      (g* .-Λ X)
      (B* .is-groupoid) i j k
  lemma (smg*nat*sq nat nat-𝕀 nat-⊗) k .-ρ X i j =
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
  lemma (smg*nat*sq nat nat-𝕀 nat-⊗) k .-β X Y i j =
    isGroupoid→Cube
      (λ j k → nat-⊗ X Y k j)
      (λ j k → nat-⊗ Y X k j)
      (λ i k → nat (A.β X Y i) k)
      (λ i k → B.β (nat X k) (nat Y k) i)
      (f* .-β X Y)
      (g* .-β X Y)
      (B.is-groupoid)
      i
      j
      k

  SMG*Fun*Sq≡ : SMG*Nat*Sq f* g* → (f , f*) ≡ (g , g*)
  SMG*Fun*Sq≡ s@(smg*nat*sq nat nat-𝕀 nat-⊗) =
    ΣPathP (funExt nat , lemma s)
