module En.Free where

open import En.Prelude

module Universal {ℓA ℓF ℓY ℓH} {A : Type ℓA} {F : Type ℓF} {Y : Type ℓY}
  (Hom : (F → Y) → Type ℓH) (η : A → F) (univ : isEquiv (λ (g : Σ (F → Y) Hom) → g .fst ∘ η)) where

  Hom* : Type (ℓ-max (ℓ-max ℓF ℓY) ℓH)
  Hom* = Σ (F → Y) Hom

  _♭ : Hom* → A → Y
  g ♭ = g .fst ∘ η

  _♯ : (A → Y) → Hom*
  _♯ = invIsEq univ

  ♭♯ : (f : A → Y) → (f ♯) ♭ ≡ f
  ♭♯ = secIsEq univ

  ♯♭ : (g : Hom*) → (g ♭) ♯ ≡ g
  ♯♭ = retIsEq univ

  ♭-path : {g h : Hom*} → g ♭ ≡ h ♭ → g ≡ h
  ♭-path = isEquiv→inj univ

  ♭-path-sec : {g h : Hom*} (p : g ♭ ≡ h ♭) → ap _♭ (♭-path {g} {h} p) ≡ p
  ♭-path-sec = isEquiv→inj-sec univ

  ♭-□ : {g₀ g₁ g₂ g₃ : Hom*} {p : g₀ ≡ g₁} {q : g₂ ≡ g₃} {r : g₀ ≡ g₂} {s : g₁ ≡ g₃}
    → Square (ap _♭ p) (ap _♭ q) (ap _♭ r) (ap _♭ s) → Square p q r s
  ♭-□ = isEquiv→□-inj univ

  module _ {ℓP} (2-Hom : {f g : F → Y} → Hom f → Hom g → ((x : F) → f x ≡ g x) → Type ℓP)
    (2-Hom→PathP : {f g : F → Y} {h : Hom f} {k : Hom g} {θ : (x : F) → f x ≡ g x}
      → 2-Hom h k θ → PathP (λ i → Hom (λ x → θ x i)) h k)
    where

    2-Hom→Path : {f g : F → Y} {h : Hom f} {k : Hom g} {θ : (x : F) → f x ≡ g x}
      → 2-Hom h k θ → Path Hom* (f , h) (g , k)
    2-Hom→Path {θ = θ} c i = (λ x → θ x i) , 2-Hom→PathP c i

    2-Hom-□ : {f₀ f₁ f₂ f₃ : F → Y} {h₀ : Hom f₀} {h₁ : Hom f₁} {h₂ : Hom f₂} {h₃ : Hom f₃}
      {α : (x : F) → f₀ x ≡ f₁ x} {β : (x : F) → f₂ x ≡ f₃ x}
      {γ : (x : F) → f₀ x ≡ f₂ x} {δ : (x : F) → f₁ x ≡ f₃ x}
      → 2-Hom h₀ h₁ α → 2-Hom h₂ h₃ β → 2-Hom h₀ h₂ γ → 2-Hom h₁ h₃ δ
      → ((a : A) → Square (α (η a)) (β (η a)) (γ (η a)) (δ (η a)))
      → (x : F) → Square (α x) (β x) (γ x) (δ x)
    2-Hom-□ cα cβ cγ cδ S x i j =
      ♭-□ {p = 2-Hom→Path cα} {2-Hom→Path cβ} {2-Hom→Path cγ} {2-Hom→Path cδ}
        (λ i j a → S a i j) i j .fst x

record Structure ℓ ℓS ℓH : Type (ℓ-suc (ℓ-max ℓ (ℓ-max ℓS ℓH))) where
  field
    Str : Type ℓ → Type ℓS
    Hom : {X Y : Type ℓ} → Str X → Str Y → (X → Y) → Type ℓH
    idHom : {X : Type ℓ} (X* : Str X) → Hom X* X* (idfun X)
    compHom : {X Y Z : Type ℓ} {X* : Str X} {Y* : Str Y} {Z* : Str Z} {f : X → Y} {g : Y → Z}
      → Hom X* Y* f → Hom Y* Z* g → Hom X* Z* (g ∘ f)

  infix 4 _⇒_

  _⇒_ : {X Y : Type ℓ} → Str X → Str Y → Type (ℓ-max ℓ ℓH)
  _⇒_ {X} {Y} X* Y* = Σ (X → Y) (Hom X* Y*)

  idHom* : {X : Type ℓ} (X* : Str X) → X* ⇒ X*
  idHom* X* = idfun _ , idHom X*

  compHom* : {X Y Z : Type ℓ} {X* : Str X} {Y* : Str Y} {Z* : Str Z} → X* ⇒ Y* → Y* ⇒ Z* → X* ⇒ Z*
  compHom* (f , h) (g , k) = g ∘ f , compHom h k

module _ {ℓ ℓS ℓH} (𝒮 : Structure ℓ ℓS ℓH) where

  open Structure 𝒮

  -- free structures

  module _ {ℓA} {A : Type ℓA} {F : Type ℓ} (F* : Str F) (η : A → F) where

    isFree : Type (ℓ-max (ℓ-max (ℓ-suc ℓ) ℓS) (ℓ-max ℓA ℓH))
    isFree = {Y : Type ℓ} (Y* : Str Y) → isEquiv (λ (g : F* ⇒ Y*) → g .fst ∘ η)

  -- freeness from extension and uniqueness

  module _ {ℓA} {A : Type ℓA} {F : Type ℓ} {F* : Str F} {η : A → F} where

    module MakeFree
      (_♯ : {Y : Type ℓ} (Y* : Str Y) → (A → Y) → F* ⇒ Y*)
      (♭♯ : {Y : Type ℓ} (Y* : Str Y) (f : A → Y) → (_♯ Y* f) .fst ∘ η ≡ f)
      (hom≡ : {Y : Type ℓ} {Y* : Str Y} {g h : F* ⇒ Y*} → g .fst ∘ η ≡ h .fst ∘ η → g ≡ h)
      where

      makeFree : isFree F* η
      makeFree Y* = isoToIsEquiv (iso _ (_♯ Y*) (♭♯ Y*) λ g → hom≡ (♭♯ Y* (g .fst ∘ η)))

  module IsFree {ℓA} {A : Type ℓA} {F : Type ℓ} {F* : Str F} {η : A → F} (isFreeF : isFree F* η)
    {Y : Type ℓ} (Y* : Str Y) = Universal (Hom F* Y*) η (isFreeF Y*)

  module _ {ℓA} {A : Type ℓA} {F : Type ℓ} {F* : Str F} {η : A → F} (isFreeF : isFree F* η) where

    open IsFree isFreeF F*

    freeEndo≡id : (g : F* ⇒ F*) → g ♭ ≡ η → g ≡ idHom* F*
    freeEndo≡id g = ♭-path

  -- free structures are unique

  module _ {ℓA} {A : Type ℓA} {F G : Type ℓ}
    {F* : Str F} {ηF : A → F} (isFreeF : isFree F* ηF)
    {G* : Str G} {ηG : A → G} (isFreeG : isFree G* ηG)
    where

    private
      module F = IsFree isFreeF
      module G = IsFree isFreeG

    free≃ : F ≃ G
    free≃ = isoToEquiv i
      where
        open Iso
        to : F* ⇒ G*
        to = F._♯ G* ηG
        from : G* ⇒ F*
        from = G._♯ F* ηF
        i : Iso F G
        i .fun = to .fst
        i .inv = from .fst
        i .sec = funExt⁻ (ap fst (freeEndo≡id isFreeG (compHom* from to)
          (ap (to .fst ∘_) (G.♭♯ F* ηF) ∙ F.♭♯ G* ηG)))
        i .ret = funExt⁻ (ap fst (freeEndo≡id isFreeF (compHom* to from)
          (ap (from .fst ∘_) (F.♭♯ G* ηG) ∙ G.♭♯ F* ηF)))
