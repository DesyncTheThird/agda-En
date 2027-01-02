module En.GroupAction.Right.Properties where

open import En.Prelude hiding ( _·_ ; Rel )
open import En.Prelude.Group
open import Cubical.HITs.GroupoidQuotients as GQ using ( [_] ; eq// ; comp// )
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup
open import En.GroupoidQuotients.Properties
open import En.GroupAction.Right.Base hiding ( ◂Assoc ; ◂Id ; ◂InvR ; ◂InvL )

-- orbit–stabiliser theorem

module _ {G : Group ℓ} {X : Type ℓ} (isSetX : isSet X) (φ : X ↶ G) (x₀ : X) (t : Transversal φ x₀) where

  open GroupNotation G
  open RightAction φ using ( _◂_ )

  private
    module φ = RightAction φ
    c = t .fst
    c-path = t .snd

  orbitStabiliser : ⟨ G ⟩ ≃ X × ⟨ Subgroup→Group G (Stabiliser isSetX φ x₀) ⟩
  orbitStabiliser = isoToEquiv (iso G→X×Stab X×Stab→G X×Stab→G→X×Stab G→X×Stab→G)
    where
      orbitMap : ⟨ G ⟩ → X
      orbitMap g = x₀ ◂ g

      stabPart : ⟨ G ⟩ → ⟨ Subgroup→Group G (Stabiliser isSetX φ x₀) ⟩
      stabPart g = g · c y ⁻¹ᵍ , fixes
        where
          y = orbitMap g
          fixes : x₀ ◂ (g · c y ⁻¹ᵍ) ≡ x₀
          fixes =
            x₀ ◂ (g · c y ⁻¹ᵍ)
              ≡⟨ φ.◂Assoc x₀ g (c y ⁻¹ᵍ) ⟩
            y ◂ c y ⁻¹ᵍ
              ≡⟨ ap (_◂ c y ⁻¹ᵍ) (sym (c-path y)) ⟩
            (x₀ ◂ c y) ◂ c y ⁻¹ᵍ
              ≡⟨ φ.◂InvR x₀ (c y) ⟩
            x₀
              ∎

      G→X×Stab : ⟨ G ⟩ → X × ⟨ Subgroup→Group G (Stabiliser isSetX φ x₀) ⟩
      G→X×Stab g = orbitMap g , stabPart g

      X×Stab→G : X × ⟨ Subgroup→Group G (Stabiliser isSetX φ x₀) ⟩ → ⟨ G ⟩
      X×Stab→G (y , s , _) = s · c y

      X×Stab→G→X×Stab : (u : X × ⟨ Subgroup→Group G (Stabiliser isSetX φ x₀) ⟩) → G→X×Stab (X×Stab→G u) ≡ u
      X×Stab→G→X×Stab (y , s , p) = ≡-× q (Σ≡Prop (λ _ → isSetX _ _) r)
        where
          q : x₀ ◂ (s · c y) ≡ y
          q =
            x₀ ◂ (s · c y)
              ≡⟨ φ.◂Assoc x₀ s (c y) ⟩
            (x₀ ◂ s) ◂ c y
              ≡⟨ ap (_◂ c y) p ⟩
            x₀ ◂ c y
              ≡⟨ c-path y ⟩
            y
              ∎
          r : (s · c y) · c (x₀ ◂ (s · c y)) ⁻¹ᵍ ≡ s
          r =
            (s · c y) · c (x₀ ◂ (s · c y)) ⁻¹ᵍ
              ≡⟨ ap (λ z → (s · c y) · c z ⁻¹ᵍ) q ⟩
            (s · c y) · c y ⁻¹ᵍ
              ≡⟨ sym (·Assoc s (c y) (c y ⁻¹ᵍ)) ⟩
            s · (c y · c y ⁻¹ᵍ)
              ≡⟨ ap (s ·_) (·InvR (c y)) ⟩
            s · 1g
              ≡⟨ ·IdR s ⟩
            s
              ∎

      G→X×Stab→G : (g : ⟨ G ⟩) → X×Stab→G (G→X×Stab g) ≡ g
      G→X×Stab→G g =
        (g · c y ⁻¹ᵍ) · c y
          ≡⟨ sym (·Assoc g (c y ⁻¹ᵍ) (c y)) ⟩
        g · (c y ⁻¹ᵍ · c y)
          ≡⟨ ap (g ·_) (·InvL (c y)) ⟩
        g · 1g
          ≡⟨ ·IdR g ⟩
        g
          ∎
        where y = orbitMap g

-- orbit–stabiliser along a homomorphism

module _ {G H : Group ℓ} {X : Type ℓ} (isSetX : isSet X) (f : GroupHom G H) (φ : X ↶ H)
  (x₀ : X) (t : Transversal (φ ↾ʳ f) x₀)
  where

  private
    c = t .fst
    module G = GroupNotation G
    module H = GroupNotation H
    module f = IsGroupHom (f .snd)
    module φ↾f = RightAction (φ ↾ʳ f)

  stabiliserMap : ⟨ Subgroup→Group G (Stabiliser isSetX (φ ↾ʳ f) x₀) ⟩ → ⟨ Subgroup→Group H (Stabiliser isSetX φ x₀) ⟩
  stabiliserMap (g , p) = f .fst g , p

  -- orbit-stabiliser commutes with f:
  --
  --              OSG
  --      G -----------> X x Stab_G(x0)
  --      |                   |
  --    f |                   | id x stabiliserMap
  --      v                   v
  --      H -----------> X x Stab_H(x0)
  --              OSH

  orbitStabiliserNatural : (g : ⟨ G ⟩)
    → –> (orbitStabiliser isSetX φ x₀ (compTransversal f φ t)) (f .fst g)
    ≡ map-× (idfun X) stabiliserMap (–> (orbitStabiliser isSetX (φ ↾ʳ f) x₀ t) g)
  orbitStabiliserNatural g = ≡-× refl (Σ≡Prop (λ _ → isSetX _ _)
    (f .fst g H.· f .fst (c y) H.⁻¹ᵍ
      ≡⟨ ap (f .fst g H.·_) (sym (f.presinv (c y))) ⟩
    f .fst g H.· f .fst (c y G.⁻¹ᵍ)
      ≡⟨ sym (f.pres· g (c y G.⁻¹ᵍ)) ⟩
    f .fst (g G.· c y G.⁻¹ᵍ)
      ∎))
    where y = x₀ φ↾f.◂ g

  -- equivalences on stabilisers lift to equivalences

  isEquivStabiliserMap→isEquiv : isEquiv stabiliserMap → isEquiv (f .fst)
  isEquivStabiliserMap→isEquiv e = tpt isEquiv (sym (funExt path)) (composite .snd)
    where
      OSG = orbitStabiliser isSetX (φ ↾ʳ f) x₀ t
      OSH = orbitStabiliser isSetX φ x₀ (compTransversal f φ t)
      composite =
        ⟨ G ⟩
          ≃⟨ OSG ⟩
        X × ⟨ Subgroup→Group G (Stabiliser isSetX (φ ↾ʳ f) x₀) ⟩
          ≃⟨ ≃-× (idEquiv X) (stabiliserMap , e) ⟩
        X × ⟨ Subgroup→Group H (Stabiliser isSetX φ x₀) ⟩
          ≃⟨ OSH ⁻¹ₑ ⟩
        ⟨ H ⟩
          ■
      path : (g : ⟨ G ⟩) → f .fst g ≡ –> composite g
      path g =
        f .fst g
          ≡⟨ sym (retEq OSH (f .fst g)) ⟩
        <– OSH (–> OSH (f .fst g))
          ≡⟨ ap (<– OSH) (orbitStabiliserNatural g) ⟩
        –> composite g
          ∎

-- change of group

module _ {G H : Group ℓ} {Y : Type ℓ'} (f : GroupEquiv G H) (φ : Y ↶ H) where

  private
    module f = IsGroupHom (f .snd)
    module φ = RightAction φ
    module φ↾f = RightAction (φ ↾ʳ homᵍ f)

  RightRel≃ : {x y : Y} → φ↾f.Rel x y ≃ φ.Rel x y
  RightRel≃ = Σ-cong-equiv-fst (GroupEquiv→Equiv f)

  RightRel≃-∙ : {x y z : Y} (r : φ↾f.Rel x y) (s : φ↾f.Rel y z)
    → –> RightRel≃ (r φ↾f.∙ʳ s) ≡ –> RightRel≃ r φ.∙ʳ –> RightRel≃ s
  RightRel≃-∙ {x} (g , p) (h , q) =
    ΣPathP (f.pres· g h ,
      ∙-fill₀₂₂₁ (ap (x φ.◂_) (f.pres· g h)) (φ.◂Assoc x (–>ᵍ f g) (–>ᵍ f h)) □∙₁□
        ⬭refl₀₁₁₀ (ap (φ._◂ –>ᵍ f h) p ∙ q))

  RightActionGroupoid≃ : Y ⋊ (φ ↾ʳ homᵍ f) ≃ Y ⋊ φ
  RightActionGroupoid≃ = //-cong φ↾f.isTransRel φ.isTransRel RightRel≃ RightRel≃-∙

-- orbits

module RightOrbit {G : Group ℓ} {Y : Type ℓ'} (φ : Y ↶ G) where

  open GroupNotation G
  open RightAction φ

  -- canonical relations and paths

  permRel : (g : ⟨ G ⟩) (y : Y) → Rel y (y ◂ g)
  permRel g y = g , refl

  perm// : (g : ⟨ G ⟩) (y : Y) → Path (Y ⋊ φ) [ y ] [ y ◂ g ]
  perm// g y = eq// (permRel g y)

  perm//-≡ : {g h : ⟨ G ⟩} (p : g ≡ h) (y : Y)
    → Triangle₀₁₂₀ (perm// g y) (ap (λ g → [ y ◂ g ]) p) (perm// h y)
  perm//-≡ p y = apd (λ g → perm// g y) p

  eq//-split : {x y : Y} (g : ⟨ G ⟩) (p : x ◂ g ≡ y)
    → Triangle₀₁₂₀ (perm// g x) (ap [_] p) (eq// (g , p))
  eq//-split {x} g p = apd to (ΣPathP (p , ⬭refl₀₀₁₀ p))
    where
      to : (r : Σ[ z ∈ Y ] x ◂ g ≡ z) → Path (Y ⋊ φ) [ x ] [ r .fst ]
      to r = eq// (g , r .snd)

  permRel-· : (g h : ⟨ G ⟩) (y : Y)
    → permRel g y ∙ʳ permRel h (y ◂ g) ≡ (g · h , ◂Assoc y g h)
  permRel-· g h y = ΣPathP (refl , ∙refl∙refl (◂Assoc y g h))

  perm//-· : (g h : ⟨ G ⟩) (y : Y)
    → Triangle₀₁₂₀ (perm// (g · h) y) (ap [_] (◂Assoc y g h)) (perm// g y ∙ perm// h (y ◂ g))
  perm//-· g h y = eq//-split (g · h) (◂Assoc y g h) □∙₂⬭ sym p≡
    where
      p≡ =
        perm// g y ∙ perm// h (y ◂ g)
          ≡⟨ △₀₁₂₀→△∙ (comp// (permRel g y) (permRel h (y ◂ g))) ⟩
        eq// (permRel g y ∙ʳ permRel h (y ◂ g))
          ≡⟨ ap eq// (permRel-· g h y) ⟩
        eq// (g · h , ◂Assoc y g h)
          ∎

  -- maps out are 1-cocycles

  record Cocycle {ℓB} {B : Type ℓB} (f : Y → B) : Type (ℓ-max (ℓ-max ℓ ℓ') ℓB) where
    constructor cocycle
    field
      perm : (g : ⟨ G ⟩) (y : Y) → f y ≡ f (y ◂ g)
      perm-· : (g h : ⟨ G ⟩) (y : Y)
        → Triangle₀₁₂₀ (perm (g · h) y) (ap f (◂Assoc y g h)) (perm g y ∙ perm h (y ◂ g))

  module _ {ℓB} {B : Type ℓB} (k : Y ⋊ φ → B) where

    open Cocycle

    toCocycle : Cocycle (k ∘ [_])
    toCocycle .perm g y = ap k (perm// g y)
    toCocycle .perm-· g h y =
      □-ap k (perm//-· g h y) □∙₂⬭
        ap-∙ k (perm// g y) (perm// h (y ◂ g))

  module _ {ℓB} {B : Type ℓB} (isGroupoidB : isGroupoid B) {f : Y → B} (c : Cocycle f) where

    open Cocycle c

    relPath : {x y : Y} → Rel x y → f x ≡ f y
    relPath {x} (g , p) = perm g x ∙ ap f p

    opaque
      relPath-∙ : {x y z : Y} (r : Rel x y) (s : Rel y z)
        → Triangle₀₁₂₀ (relPath r) (relPath s) (relPath (r ∙ʳ s))
      relPath-∙ {x} {y} {z} (g , p) (h , q) = △∙→△₀₁₂₀ $
        (perm g x ∙ P) ∙ perm h y ∙ Q
          ≡⟨ sym (assoc (perm g x) P (perm h y ∙ Q)) ∙ ap (perm g x ∙_) (assoc P (perm h y) Q) ⟩
        perm g x ∙ (P ∙ perm h y) ∙ Q
          ≡⟨ ap (λ - → perm g x ∙ - ∙ Q) (Square→compPath (apd (perm h) p)) ⟩
        perm g x ∙ (perm h (x ◂ g) ∙ P') ∙ Q
          ≡⟨ ap (perm g x ∙_) (sym (assoc (perm h (x ◂ g)) P' Q)) ∙ assoc (perm g x) (perm h (x ◂ g)) (P' ∙ Q) ⟩
        (perm g x ∙ perm h (x ◂ g)) ∙ P' ∙ Q
          ≡⟨ ap (_∙ P' ∙ Q) (lUnit (perm g x ∙ perm h (x ◂ g)) ∙ Square→compPath (perm-· g h x)) ⟩
        (perm (g · h) x ∙ A') ∙ P' ∙ Q
          ≡⟨ sym (assoc (perm (g · h) x) A' (P' ∙ Q)) ⟩
        perm (g · h) x ∙ A' ∙ P' ∙ Q
          ≡⟨ ap (perm (g · h) x ∙_) (sym (ap-∙³ f (◂Assoc x g h) (ap (_◂ h) p) q)) ⟩
        perm (g · h) x ∙ ap f (◂Assoc x g h ∙ ap (_◂ h) p ∙ q)
          ∎
        where
          P : f (x ◂ g) ≡ f y
          P = ap f p
          Q : f (y ◂ h) ≡ f z
          Q = ap f q
          P' : f ((x ◂ g) ◂ h) ≡ f (y ◂ h)
          P' = ap f (ap (_◂ h) p)
          A' : f (x ◂ (g · h)) ≡ f ((x ◂ g) ◂ h)
          A' = ap f (◂Assoc x g h)

    rec : Y ⋊ φ → B
    rec = GQ.rec isTransRel isGroupoidB f relPath relPath-∙

    rec-perm// : (g : ⟨ G ⟩) (y : Y) → ap rec (perm// g y) ≡ perm g y
    rec-perm// g y = sym (rUnit (perm g y))

  module _ {ℓC} {C : Type ℓC} (isGroupoidC : isGroupoid C) {f f' : Y ⋊ φ → C}
    (pt : (y : Y) → f [ y ] ≡ f' [ y ])
    (pt-perm : (g : ⟨ G ⟩) (y : Y)
      → Square (pt y) (pt (y ◂ g)) (ap f (perm// g y)) (ap f' (perm// g y)))
    where

    hom≡-rel : {x y : Y} (r : Rel x y) → Square (pt x) (pt y) (ap f (eq// r)) (ap f' (eq// r))
    hom≡-rel {x} (g , p) =
      pt-perm g x □∙₂□ apd pt p □∙₃⬭
        split f □∙₁⬭
        split f'
      where
        split : (k : Y ⋊ φ → C)
          → ap k (perm// g x) ∙ ap k (ap [_] p) ≡ ap k (eq// (g , p))
        split k =
          sym (ap-∙ k (perm// g x) (ap [_] p)) ∙ ap (ap k) (△₀₁₂₀→△∙ (eq//-split g p))

    hom≡ : (q : Y ⋊ φ) → f q ≡ f' q
    hom≡ = GQ.elimSet isTransRel (λ q → isGroupoidC (f q) (f' q)) pt hom≡-rel
