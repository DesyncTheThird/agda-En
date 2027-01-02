module En.GroupAction.Left.Properties where

open import En.Prelude hiding ( _·_ ; Rel )
open import En.Prelude.Group
open import Cubical.HITs.GroupoidQuotients as GQ using ( [_] ; eq// ; comp// )
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import En.GroupoidQuotients.Properties using ( //-cong )
open import En.GroupAction.Left.Base hiding ( ▹Assoc ; ▹Id ; ▹InvR ; ▹InvL )

-- change of group

module _ {G H : Group ℓ} {Y : Type ℓ'} (f : GroupEquiv G H) (φ : H ↷ Y) where

  private
    module f = IsGroupHom (f .snd)
    module φ = LeftAction φ
    module φ↾f = LeftAction (φ ↾ˡ homᵍ f)

  LeftRel≃ : {x y : Y} → φ↾f.Rel x y ≃ φ.Rel x y
  LeftRel≃ = Σ-cong-equiv-fst (GroupEquiv→Equiv f)

  LeftRel≃-∙ : {x y z : Y} (r : φ↾f.Rel x y) (s : φ↾f.Rel y z)
    → –> LeftRel≃ (r φ↾f.∙ˡ s) ≡ –> LeftRel≃ r φ.∙ˡ –> LeftRel≃ s
  LeftRel≃-∙ {z = z} (g , p) (h , q) =
    ΣPathP (f.pres· g h ,
      ⬭refl₀₁₁₀ p □∙₁□
        (⬭refl₀₁₁₀ (ap (–>ᵍ f g φ.▹_) q) □∙₁□
          ∙-fill₂₀₁₂ (ap (φ._▹ z) (f.pres· g h)) (φ.▹Assoc (–>ᵍ f g) (–>ᵍ f h) z)))

  LeftActionGroupoid≃ : G ⋉ (φ ↾ˡ homᵍ f) ≃ H ⋉ φ
  LeftActionGroupoid≃ = //-cong φ↾f.isTransRel φ.isTransRel LeftRel≃ LeftRel≃-∙

-- orbits

module LeftOrbit {G : Group ℓ} {Y : Type ℓ'} (φ : G ↷ Y) where

  open GroupNotation G
  open LeftAction φ

  -- canonical relations and paths

  permRel : (g : ⟨ G ⟩) (y : Y) → Rel (g ▹ y) y
  permRel g y = g , refl

  perm// : (g : ⟨ G ⟩) (y : Y) → Path (G ⋉ φ) [ g ▹ y ] [ y ]
  perm// g y = eq// (permRel g y)

  perm//-≡ : {g h : ⟨ G ⟩} (p : g ≡ h) (y : Y)
    → Triangle₀₂₂₁ (ap (λ g → [ g ▹ y ]) p) (perm// h y) (perm// g y)
  perm//-≡ p y = apd (λ g → perm// g y) p

  eq//-split : {x y : Y} (g : ⟨ G ⟩) (p : x ≡ g ▹ y)
    → Triangle₀₂₂₁ (ap [_] p) (perm// g y) (eq// (g , p))
  eq//-split {y = y} g p = apd from (ΣPathP (p , ⬭refl₀₁₁₁ p))
    where
      from : (r : Σ[ z ∈ Y ] z ≡ g ▹ y) → Path (G ⋉ φ) [ r .fst ] [ y ]
      from r = eq// (g , r .snd)

  permRel-· : (g h : ⟨ G ⟩) (y : Y)
    → permRel g (h ▹ y) ∙ˡ permRel h y ≡ (g · h , sym (▹Assoc g h y))
  permRel-· g h y = ΣPathP (refl , refl∙refl∙ (sym (▹Assoc g h y)))

  perm//-· : (g h : ⟨ G ⟩) (y : Y)
    → Triangle₀₂₂₁ (ap [_] (▹Assoc g h y)) (perm// g (h ▹ y) ∙ perm// h y) (perm// (g · h) y)
  perm//-· g h y = △₀₂₂₁→△₁₂₂₀ (eq//-split (g · h) (sym (▹Assoc g h y))) □∙₂⬭ sym p≡
    where
      p≡ =
        perm// g (h ▹ y) ∙ perm// h y
          ≡⟨ △₀₁₂₀→△∙ (comp// (permRel g (h ▹ y)) (permRel h y)) ⟩
        eq// (permRel g (h ▹ y) ∙ˡ permRel h y)
          ≡⟨ ap eq// (permRel-· g h y) ⟩
        eq// (g · h , sym (▹Assoc g h y))
          ∎

  -- maps out are 1-cocycles

  record Cocycle {ℓB} {B : Type ℓB} (f : Y → B) : Type (ℓ-max (ℓ-max ℓ ℓ') ℓB) where
    constructor cocycle
    field
      perm : (g : ⟨ G ⟩) (y : Y) → f (g ▹ y) ≡ f y
      perm-· : (g h : ⟨ G ⟩) (y : Y)
        → Triangle₀₂₂₁ (ap f (▹Assoc g h y)) (perm g (h ▹ y) ∙ perm h y) (perm (g · h) y)

  module _ {ℓB} {B : Type ℓB} (k : G ⋉ φ → B) where

    open Cocycle

    toCocycle : Cocycle (k ∘ [_])
    toCocycle .perm g y = ap k (perm// g y)
    toCocycle .perm-· g h y =
      □-ap k (perm//-· g h y) □∙₂⬭
        ap-∙ k (perm// g (h ▹ y)) (perm// h y)

  module _ {ℓB} {B : Type ℓB} (isGroupoidB : isGroupoid B) {f : Y → B} (c : Cocycle f) where

    open Cocycle c

    relPath : {x y : Y} → Rel x y → f x ≡ f y
    relPath {y = y} (g , p) = ap f p ∙ perm g y

    opaque
      relPath-∙ : {x y z : Y} (r : Rel x y) (s : Rel y z)
        → Triangle₀₁₂₀ (relPath r) (relPath s) (relPath (r ∙ˡ s))
      relPath-∙ {x} {y} {z} (g , p) (h , q) = △∙→△₀₁₂₀ $
        (P ∙ perm g y) ∙ Q ∙ perm h z
          ≡⟨ sym (assoc P (perm g y) (Q ∙ perm h z)) ∙ ap (P ∙_) (assoc (perm g y) Q (perm h z)) ⟩
        P ∙ (perm g y ∙ Q) ∙ perm h z
          ≡⟨ ap (λ - → P ∙ - ∙ perm h z) (sym (Square→compPath (apd (perm g) q))) ⟩
        P ∙ (Q' ∙ perm g (h ▹ z)) ∙ perm h z
          ≡⟨ ap (P ∙_) (sym (assoc Q' (perm g (h ▹ z)) (perm h z))) ⟩
        P ∙ Q' ∙ perm g (h ▹ z) ∙ perm h z
          ≡⟨ ap (λ - → P ∙ Q' ∙ -) (sym (Triangle₀₂₂₁→compPath (△₀₂₂₁→△₁₂₂₀ (perm-· g h z)))) ⟩
        P ∙ Q' ∙ A' ∙ perm (g · h) z
          ≡⟨ ap (P ∙_) (assoc Q' A' (perm (g · h) z)) ∙ assoc P (Q' ∙ A') (perm (g · h) z) ⟩
        (P ∙ Q' ∙ A') ∙ perm (g · h) z
          ≡⟨ ap (_∙ perm (g · h) z) (sym (ap-∙³ f p (ap (g ▹_) q) (sym (▹Assoc g h z)))) ⟩
        ap f (p ∙ ap (g ▹_) q ∙ sym (▹Assoc g h z)) ∙ perm (g · h) z
          ∎
        where
          P : f x ≡ f (g ▹ y)
          P = ap f p
          Q : f y ≡ f (h ▹ z)
          Q = ap f q
          Q' : f (g ▹ y) ≡ f (g ▹ h ▹ z)
          Q' = ap f (ap (g ▹_) q)
          A' : f (g ▹ h ▹ z) ≡ f ((g · h) ▹ z)
          A' = ap f (sym (▹Assoc g h z))

    rec : G ⋉ φ → B
    rec = GQ.rec isTransRel isGroupoidB f relPath relPath-∙

    rec-perm// : (g : ⟨ G ⟩) (y : Y) → ap rec (perm// g y) ≡ perm g y
    rec-perm// g y = sym (lUnit (perm g y))

  module _ {ℓC} {C : Type ℓC} (isGroupoidC : isGroupoid C) {f f' : G ⋉ φ → C}
    (pt : (y : Y) → f [ y ] ≡ f' [ y ])
    (pt-perm : (g : ⟨ G ⟩) (y : Y)
      → Square (pt (g ▹ y)) (pt y) (ap f (perm// g y)) (ap f' (perm// g y)))
    where

    hom≡-rel : {x y : Y} (r : Rel x y) → Square (pt x) (pt y) (ap f (eq// r)) (ap f' (eq// r))
    hom≡-rel {y = y} (g , p) =
      apd pt p □∙₂□ pt-perm g y □∙₃⬭
        split f □∙₁⬭
        split f'
      where
        split : (k : G ⋉ φ → C)
          → ap k (ap [_] p) ∙ ap k (perm// g y) ≡ ap k (eq// (g , p))
        split k =
          sym (ap-∙ k (ap [_] p) (perm// g y)) ∙ ap (ap k) (Triangle₀₂₂₁→compPath (eq//-split g p))

    hom≡ : (q : G ⋉ φ) → f q ≡ f' q
    hom≡ = GQ.elimSet isTransRel (λ q → isGroupoidC (f q) (f' q)) pt hom≡-rel

  module _ {ℓC} {C : Type ℓC} {f f' : G ⋉ φ → C} (pt : (y : Y) → f [ y ] ≡ f' [ y ]) where

    hom≡-perm : {x y : Y} (g : ⟨ G ⟩) (p : x ≡ g ▹ y)
      → Square (pt x) (pt y) (ap f (eq// (g , p))) (ap f' (eq// (g , p)))
      → Square (pt (g ▹ y)) (pt y) (ap f (perm// g y)) (ap f' (perm// g y))
    hom≡-perm {y = y} g p S =
      apd pt (sym p) □∙₂□ S □∙₃⬭
        unsplit f □∙₁⬭
        unsplit f'
      where
        unsplit : (k : G ⋉ φ → C)
          → ap k (ap [_] (sym p)) ∙ ap k (eq// (g , p)) ≡ ap k (perm// g y)
        unsplit k =
          sym (ap-∙ k (ap [_] (sym p)) (eq// (g , p))) ∙
            ap (ap k) (Triangle₀₂₂₁→compPath (△₀₂₂₁→△₁₂₂₀ (eq//-split g p)))
