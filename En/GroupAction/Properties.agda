module En.GroupAction.Properties where

open import En.Prelude hiding ( _·_ )
open import En.Prelude.Group
open import Cubical.Foundations.Univalence using ( pathToEquiv )
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup
open import En.GroupoidQuotients.Properties
open import En.GroupAction.Base

-- orbit–stabiliser theorem

module _ {G : Group ℓ} {X : Type ℓ} (isSetX : isSet X) (φ : Action G X) (x₀ : X) (t : Transversal φ x₀) where

  open GroupNotation G
  open Action φ using ( _◂_ )

  private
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
              ≡⟨ ◂Assoc φ x₀ g (c y ⁻¹ᵍ) ⟩
            y ◂ c y ⁻¹ᵍ
              ≡⟨ ap (_◂ c y ⁻¹ᵍ) (sym (c-path y)) ⟩
            (x₀ ◂ c y) ◂ c y ⁻¹ᵍ
              ≡⟨ ◂InvR φ x₀ (c y) ⟩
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
              ≡⟨ ◂Assoc φ x₀ s (c y) ⟩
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

module _ {G H : Group ℓ} {X : Type ℓ} (isSetX : isSet X) (ψ : GroupHom G H) (φ : Action H X)
  (x₀ : X) (t : Transversal (restrictAction ψ φ) x₀)
  where

  private
    φG : Action G X
    φG = restrictAction ψ φ
    c = t .fst
    module G = GroupNotation G
    module H = GroupNotation H
    open IsGroupHom (ψ .snd)

  stabiliserMap : ⟨ Subgroup→Group G (Stabiliser isSetX φG x₀) ⟩ → ⟨ Subgroup→Group H (Stabiliser isSetX φ x₀) ⟩
  stabiliserMap (g , p) = ψ .fst g , p

  -- orbit-stabiliser commutes with psi:
  --
  --              OSG
  --      G -----------> X x Stab_G(x0)
  --      |                   |
  --  psi |                   | id x stabiliserMap
  --      v                   v
  --      H -----------> X x Stab_H(x0)
  --              OSH

  orbitStabiliserNatural : (g : ⟨ G ⟩)
    → –> (orbitStabiliser isSetX φ x₀ (compTransversal ψ φ t)) (ψ .fst g)
    ≡ map-× (idfun X) stabiliserMap (–> (orbitStabiliser isSetX φG x₀ t) g)
  orbitStabiliserNatural g = ≡-× refl (Σ≡Prop (λ _ → isSetX _ _)
    (ψ .fst g H.· ψ .fst (c y) H.⁻¹ᵍ
      ≡⟨ ap (ψ .fst g H.·_) (sym (presinv (c y))) ⟩
    ψ .fst g H.· ψ .fst (c y G.⁻¹ᵍ)
      ≡⟨ sym (pres· g (c y G.⁻¹ᵍ)) ⟩
    ψ .fst (g G.· c y G.⁻¹ᵍ)
      ∎))
    where y = x₀ ◂⟨ φG ⟩ g

  -- equivalences on stabilisers lift to equivalences

  isEquivStabiliserMap→isEquiv : isEquiv stabiliserMap → isEquiv (ψ .fst)
  isEquivStabiliserMap→isEquiv e = tpt isEquiv (sym (funExt path)) (composite .snd)
    where
      OSG = orbitStabiliser isSetX φG x₀ t
      OSH = orbitStabiliser isSetX φ x₀ (compTransversal ψ φ t)
      composite =
        ⟨ G ⟩
          ≃⟨ OSG ⟩
        X × ⟨ Subgroup→Group G (Stabiliser isSetX φG x₀) ⟩
          ≃⟨ ≃-× (idEquiv X) (stabiliserMap , e) ⟩
        X × ⟨ Subgroup→Group H (Stabiliser isSetX φ x₀) ⟩
          ≃⟨ OSH ⁻¹ₑ ⟩
        ⟨ H ⟩
          ■
      path : (g : ⟨ G ⟩) → ψ .fst g ≡ –> composite g
      path g =
        ψ .fst g
          ≡⟨ sym (retEq OSH (ψ .fst g)) ⟩
        <– OSH (–> OSH (ψ .fst g))
          ≡⟨ ap (<– OSH) (orbitStabiliserNatural g) ⟩
        –> composite g
          ∎

-- change of group

module _ {G H : Group ℓ} {Y : Type ℓ'} (ψ : GroupEquiv G H) (φ : Action H Y) where

  private
    φG : Action G Y
    φG = restrictAction (GroupEquiv→GroupHom ψ) φ

  ActionRel≃ : {x y : Y} → ActionRel φG x y ≃ ActionRel φ x y
  ActionRel≃ = Σ-cong-equiv-fst (GroupEquiv→Equiv ψ)

  ActionRel≃-∙ : {x y z : Y} (r : ActionRel φG x y) (s : ActionRel φG y z)
    → –> (ActionRel≃ {x} {z}) (isTransActionRel φG x y z r s)
    ≡ isTransActionRel φ x y z (–> (ActionRel≃ {x} {y}) r) (–> (ActionRel≃ {y} {z}) s)
  ActionRel≃-∙ {x} {y} {z} (g , p) (h , q) = ΣPathP (IsGroupHom.pres· (ψ .snd) g h , sorry)
    -- TODO: change of group preserves composition (ActionRel≃-∙)

  ActionGroupoid≃ : ActionGroupoid φG ≃ ActionGroupoid φ
  ActionGroupoid≃ =
    //-cong (isTransActionRel φG) (isTransActionRel φ) (λ {x} {y} → ActionRel≃ {x} {y}) ActionRel≃-∙

-- precomposition commutes with restriction

module _ {G H : Group ℓ} {X : Type ℓ'} (ψ : GroupHom G H) (φ : Action H X) (A : Type ℓ'') where

  private
    module G = GroupNotation G
    module H = GroupNotation H
    open IsGroupHom (ψ .snd)

  preComp-restrict : preCompAction (restrictAction ψ φ) A ≡ restrictAction ψ (preCompAction φ A)
  preComp-restrict i .Action._◂_ v g x = v (x ◂⟨ φ ⟩ presinv g i)
  preComp-restrict i .◂Assoc v g h = ϕ i
    where
      ϕ : PathP (λ i → (λ x → v (x ◂⟨ φ ⟩ presinv (g G.· h) i))
                     ≡ (λ x → v (x ◂⟨ φ ⟩ presinv h i ◂⟨ φ ⟩ presinv g i)))
                (◂Assoc (preCompAction (restrictAction ψ φ) A) v g h)
                (◂Assoc (restrictAction ψ (preCompAction φ A)) v g h)
      ϕ = sorry
      -- TODO: associativity case of preComp-restrict
  preComp-restrict i .◂IdR v = ϕ i
    where
      ϕ : PathP (λ i → (λ x → v (x ◂⟨ φ ⟩ presinv G.1g i)) ≡ v)
                (◂IdR (preCompAction (restrictAction ψ φ) A) v)
                (◂IdR (restrictAction ψ (preCompAction φ A)) v)
      ϕ = sorry
      -- TODO: identity case of preComp-restrict

-- change of group for wreath products

module _ {G H : Group ℓ} {X : Type ℓ'} (ψ : GroupEquiv G H) (φ : Action H X) (A : Type ℓ'') where

  WreathGroupoid≃ : A ≀ restrictAction (GroupEquiv→GroupHom ψ) φ ≃ A ≀ φ
  WreathGroupoid≃ =
    A ≀ restrictAction (GroupEquiv→GroupHom ψ) φ
      ≃⟨ pathToEquiv (ap ActionGroupoid (preComp-restrict (GroupEquiv→GroupHom ψ) φ A)) ⟩
    ActionGroupoid (restrictAction (GroupEquiv→GroupHom ψ) (preCompAction φ A))
      ≃⟨ ActionGroupoid≃ ψ (preCompAction φ A) ⟩
    A ≀ φ
      ■
