module En.MG where

open import En.Prelude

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

  opaque

    push-𝕀⊗ : ∀ {X Y}{f g : X ≡ Y} → ap (𝕀 ⊗_) f ≡ ap (𝕀 ⊗_) g → f ≡ g
    push-𝕀⊗ {X} {Y} {f} {g} p =
     f
       ≡⟨ sym (compPathl-cancel (sym (Λ X)) f) ⟩
     sym (Λ X) ∙ Λ X ∙ f
       ≡⟨ ap (sym (Λ X) ∙_) (homotopyNatural Λ f) ⟩
     sym (Λ X) ∙ ap (𝕀 ⊗_) f ∙ Λ Y
       ≡⟨ ap (λ - → sym (Λ X) ∙ - ∙ Λ Y) p ⟩
     sym (Λ X) ∙ ap (𝕀 ⊗_) g ∙ Λ Y
       ≡⟨ sym (ap (sym (Λ X) ∙_) (homotopyNatural Λ g)) ⟩
     sym (Λ X) ∙ Λ X ∙ g
       ≡⟨ compPathl-cancel (sym (Λ X)) g ⟩
     g
       ∎

    push-⊗𝕀 : ∀ {X Y}{f g : X ≡ Y} → ap (_⊗ 𝕀) f ≡ ap (_⊗ 𝕀) g → f ≡ g
    push-⊗𝕀 {X} {Y} {f} {g} p =
     f
       ≡⟨ sym (compPathl-cancel (sym (ρ X)) f) ⟩
     sym (ρ X) ∙ ρ X ∙ f
       ≡⟨ ap (sym (ρ X) ∙_) (homotopyNatural ρ f) ⟩
     sym (ρ X) ∙ ap (_⊗ 𝕀) f ∙ ρ Y
       ≡⟨ ap (λ - → sym (ρ X) ∙ - ∙ ρ Y) p ⟩
     sym (ρ X) ∙ ap (_⊗ 𝕀) g ∙ ρ Y
       ≡⟨ sym (ap (sym (ρ X) ∙_) (homotopyNatural ρ g)) ⟩
     sym (ρ X) ∙ ρ X ∙ g
       ≡⟨ compPathl-cancel (sym (ρ X)) g ⟩
     g
       ∎

    Λ-α : (Y Z : El) → Triangle₀₁₂₂ (α 𝕀 Y Z) (Λ (Y ⊗ Z)) (ap (_⊗ Z) (Λ Y))
    Λ-α Y Z = compPath→Triangle₀₁₂₂ (push-𝕀⊗ ((ap-∙ (𝕀 ⊗_) _ _) ∙ ≡-prism top left right front))
     where
      top : ap (_⊗ Z) (sym (α 𝕀 𝕀 Y)) ∙ ap (_⊗ Z) (ap (_⊗ Y) (ρ 𝕀)) ≡ ap (_⊗ Z) (ap (𝕀 ⊗_) (Λ Y))
      top = sym (ap-∙ (_⊗ Z) _ _) ∙ ap (ap (_⊗ Z)) (Triangle₀₂₂₁→compPath (▽ 𝕀 Y))
      front : ap (_⊗ Z) (ap (𝕀 ⊗_) (Λ Y)) ∙ α 𝕀 Y Z ≡ α 𝕀 (𝕀 ⊗ Y) Z ∙ ap (𝕀 ⊗_) (ap (_⊗ Z) (Λ Y))
      front = sym (homotopyNatural₂ (α 𝕀) (Λ Y) refl)
      right : ap (_⊗ Z) (ap (_⊗ Y) (ρ 𝕀)) ∙ α 𝕀 Y Z ≡ (α (𝕀 ⊗ 𝕀) Y Z ∙ α 𝕀 𝕀 (Y ⊗ Z)) ∙ ap (𝕀 ⊗_) (Λ (Y ⊗ Z))
      right =
       ap (_⊗ Z) (ap (_⊗ Y) (ρ 𝕀)) ∙ α 𝕀 Y Z
         ≡⟨ sym (homotopyNatural₂  (λ x y → α x y Z) (ρ 𝕀) refl) ⟩
       α (𝕀 ⊗ 𝕀) Y Z ∙ ap (_⊗ (Y ⊗ Z)) (ρ 𝕀)
         ≡⟨ ap (α (𝕀 ⊗ 𝕀) Y Z ∙_) (sym (compPathl-cancel _ _) ∙ ap (α 𝕀 𝕀 (Y ⊗ Z) ∙_) (Triangle₀₂₂₁→compPath (▽ 𝕀 (Y ⊗ Z)))) ∙ assoc _ _ _ ⟩
       (α (𝕀 ⊗ 𝕀) Y Z ∙ α 𝕀 𝕀 (Y ⊗ Z)) ∙ ap (𝕀 ⊗_) (Λ (Y ⊗ Z))
         ∎
      left : ap (_⊗ Z) (sym (α 𝕀 𝕀 Y)) ∙ (α (𝕀 ⊗ 𝕀) Y Z ∙ α 𝕀 𝕀 (Y ⊗ Z)) ≡ α 𝕀 (𝕀 ⊗ Y) Z ∙ ap (𝕀 ⊗_) (α 𝕀 Y Z)
      left = ap (ap (_⊗ Z) (sym (α 𝕀 𝕀 Y)) ∙_) (⬠→⬠∙ (⬠ 𝕀 𝕀 Y Z)) ∙ compPathl-cancel (ap (_⊗ Z) (sym (α 𝕀 𝕀 Y))) _

  ρ-α : (X Y : El) → Triangle₀₁₂₂ (α X Y 𝕀) (ap (X ⊗_) (ρ Y)) (ρ (X ⊗ Y))
  ρ-α X Y = compPath→Triangle₀₁₂₂ (push-⊗𝕀 ((ap-∙ (_⊗ 𝕀) _ _) ∙ ap (ap (_⊗ 𝕀) (α X Y 𝕀) ∙_) (sym (≡-prism top left right front)) ∙ compPathl-cancel _ _))
   where
   -- proof by symmetry
    _⊗'_ : El → El → El
    A ⊗' B = B ⊗ A
    α' : ∀ A B C → (A ⊗' B) ⊗' C ≡ A ⊗' (B ⊗' C)
    α' A B C = sym (α C B A)
    Λ' : (A : El) → 𝕀 ⊗' A ≡ A
    Λ' A = ρ A
    ρ' : (A : El) → A ⊗' 𝕀 ≡ A
    ρ' A = Λ A

    top : ap (X ⊗_) (α Y 𝕀 𝕀) ∙ ap (X ⊗_) (ap (Y ⊗_) (Λ 𝕀)) ≡ ap (X ⊗_) (ap (_⊗ 𝕀) (ρ Y))
    top = sym (ap-∙ (X ⊗_) _ _) ∙ ap (ap (X ⊗_)) (sym (ap (α Y 𝕀 𝕀 ∙_) (Triangle₀₂₂₁→compPath (▽ Y 𝕀))) ∙ compPathl-cancel _ _)

    front : ap (X ⊗_) (ap (_⊗ 𝕀) (ρ Y)) ∙ sym (α X Y 𝕀) ≡ sym (α X (Y ⊗ 𝕀) 𝕀) ∙ ap (_⊗ 𝕀) (ap (X ⊗_) (ρ Y))
    front = (ap (_∙ sym (α X Y 𝕀)) (sym (compPathl-cancel _ _)) ∙ sym (assoc _ _ _)) ∙ ap (sym (α X (Y ⊗ 𝕀) 𝕀) ∙_) (ap (_∙ sym (α X Y 𝕀)) (homotopyNatural₂  (λ x y → α x y 𝕀) refl (ρ Y)) ∙ compPathr-cancel _ _)

    right' : (α (X ⊗ Y) 𝕀 𝕀 ∙ α X Y (𝕀 ⊗ 𝕀)) ∙ ap (X ⊗_) (ap (Y ⊗_) (Λ 𝕀)) ≡ ap (_⊗ 𝕀) (ρ (X ⊗ Y)) ∙ α X Y 𝕀
    right' =
      (α (X ⊗ Y) 𝕀 𝕀 ∙ α X Y (𝕀 ⊗ 𝕀)) ∙ ap (X ⊗_) (ap (Y ⊗_) (Λ 𝕀))
        ≡⟨ sym (assoc _ _ _) ⟩
      α (X ⊗ Y) 𝕀 𝕀 ∙ α X Y (𝕀 ⊗ 𝕀) ∙ ap (X ⊗_) (ap (Y ⊗_) (Λ 𝕀))
        ≡⟨ ap ((α (X ⊗ Y) 𝕀 𝕀) ∙_) (homotopyNatural₂ (α X) refl (Λ 𝕀)) ⟩
      α (X ⊗ Y) 𝕀 𝕀 ∙ ap ((X ⊗ Y) ⊗_) (Λ 𝕀) ∙ α X Y 𝕀
        ≡⟨ ap (λ - → (α (X ⊗ Y) 𝕀 𝕀) ∙ - ∙ α X Y 𝕀) (sym ((Triangle₀₂₂₁→compPath (▽ (X ⊗ Y) 𝕀)))) ⟩
      α (X ⊗ Y) 𝕀 𝕀 ∙  (sym (α (X ⊗ Y) 𝕀 𝕀) ∙ ap (_⊗ 𝕀) (ρ (X ⊗ Y))) ∙ α X Y 𝕀
        ≡⟨ assoc _ _ _ ∙ ap (_∙ α X Y 𝕀) (compPathl-cancel _ _) ⟩
      ap (_⊗ 𝕀) (ρ (X ⊗ Y)) ∙ α X Y 𝕀
        ∎

    right : ap (X ⊗_) (ap (Y ⊗_) (Λ 𝕀)) ∙ sym (α X Y 𝕀) ≡ (sym (α X Y (𝕀 ⊗' 𝕀)) ∙ sym (α (X ⊗ Y) 𝕀 𝕀)) ∙ ap (_⊗ 𝕀) (ρ (X ⊗ Y))
    right = ap (_∙ sym (α X Y 𝕀)) (sym (compPathl-cancel _ _) ∙ ap (sym (α (X ⊗ Y) 𝕀 𝕀 ∙ α X Y (𝕀 ⊗ 𝕀)) ∙_) right') ∙ sym (assoc _ _ _) ∙ ap (sym (α (X ⊗ Y) 𝕀 𝕀 ∙ α X Y (𝕀 ⊗ 𝕀)) ∙_) (compPathr-cancel _ _) ∙ ap (_∙ ap (_⊗ 𝕀) (ρ (X ⊗ Y))) (sym-∙ _ _)

    left' : α X (Y ⊗ 𝕀) 𝕀 ∙ ap (X ⊗_) (α Y 𝕀 𝕀) ≡ ap (_⊗ 𝕀) (sym (α X Y 𝕀)) ∙ (α (X ⊗ Y) 𝕀 𝕀 ∙ α X Y (𝕀 ⊗ 𝕀))
    left' = sym (compPathl-cancel _ _) ∙ sym (ap (ap (_⊗ 𝕀) (sym (α X Y 𝕀)) ∙_) ((⬠→⬠∙ (⬠ X Y 𝕀 𝕀))))
    left : ap (X ⊗_) (α Y 𝕀 𝕀) ∙ (sym (α X Y (𝕀 ⊗ 𝕀)) ∙ sym (α (X ⊗ Y) 𝕀 𝕀)) ≡ sym (α X (Y ⊗ 𝕀) 𝕀) ∙ ap (_⊗ 𝕀) (sym (α X Y 𝕀))
    left = ap (ap (X ⊗_) (α Y 𝕀 𝕀) ∙_) (sym (sym-∙ _ _)) ∙ ap (_∙ sym ((α (X ⊗ Y) 𝕀 𝕀 ∙ α X Y (𝕀 ⊗ 𝕀)))) (sym (compPathl-cancel _ _) ∙ ap (sym (α X (Y ⊗ 𝕀) 𝕀) ∙_) left') ∙ sym (assoc _ _ _) ∙ ap (sym (α X (Y ⊗ 𝕀) 𝕀) ∙_) (compPathr-cancel _ _)

    Λ𝕀≡ρ𝕀 : Bigon (Λ 𝕀) (ρ 𝕀)
    Λ𝕀≡ρ𝕀 = push-⊗𝕀 $
      ap (_⊗ 𝕀) (Λ 𝕀)
        ≡⟨ sym (Triangle₀₁₂₂→compPath (Λ-α 𝕀 𝕀)) ⟩
      α 𝕀 𝕀 𝕀 ∙ Λ (𝕀 ⊗ 𝕀)
        ≡⟨ ap (α 𝕀 𝕀 𝕀 ∙_) (sym (compPathr-cancel _ _) ◁ ap (_∙ sym (Λ 𝕀)) ➀ ▷ compPathr-cancel _ _) ⟩
      α 𝕀 𝕀 𝕀 ∙ ap (𝕀 ⊗_) (Λ 𝕀)
        ≡⟨  ap ((α 𝕀 𝕀 𝕀) ∙_) (sym (Triangle₀₂₂₁→compPath (▽ 𝕀 𝕀))) ∙ compPathl-cancel _ _ ⟩
      ap (_⊗ 𝕀) (ρ 𝕀)
        ∎
      where
       ➀ : Λ (𝕀 ⊗ 𝕀) ∙ Λ 𝕀 ≡ ap (𝕀 ⊗_) (Λ 𝕀) ∙ Λ 𝕀
       ➀ = homotopyNatural Λ (Λ 𝕀)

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

compMG*Fun*Sq : ∀ {ℓ₁ ℓ₂ ℓ₃}
  {A : Type ℓ₁} {A* : MG*Sq A}
  {B : Type ℓ₂} {B* : MG*Sq B}
  {C : Type ℓ₃} {C* : MG*Sq C}
  {f : A → B} {g : B → C}
  → MG*Fun*Sq A* B* f → MG*Fun*Sq B* C* g → MG*Fun*Sq A* C* (g ∘ f)
compMG*Fun*Sq {A = A} {A*} {B} {B*} {C} {C*} {f} {g} F G = H
  where
  module A = MG*Sq A*
  module B = MG*Sq B*
  module C = MG*Sq C*
  module F = MG*Fun*Sq F
  module G = MG*Fun*Sq G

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

  H : MG*Fun*Sq A* C* (λ x → g (f x))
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
