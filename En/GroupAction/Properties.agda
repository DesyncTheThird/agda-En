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

module _ {G : Group ℓ} {X : Type ℓ} (isSetX : isSet X) (φ : X ↶ G) (x₀ : X) (t : Transversal φ x₀) where

  open GroupNotation G
  open Action φ using ( _◂_ )

  private
    module φ = Action φ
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
  (x₀ : X) (t : Transversal (φ ↾ f) x₀)
  where

  private
    c = t .fst
    module G = GroupNotation G
    module H = GroupNotation H
    module f = IsGroupHom (f .snd)
    module φ↾f = Action (φ ↾ f)

  stabiliserMap : ⟨ Subgroup→Group G (Stabiliser isSetX (φ ↾ f) x₀) ⟩ → ⟨ Subgroup→Group H (Stabiliser isSetX φ x₀) ⟩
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
    ≡ map-× (idfun X) stabiliserMap (–> (orbitStabiliser isSetX (φ ↾ f) x₀ t) g)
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
      OSG = orbitStabiliser isSetX (φ ↾ f) x₀ t
      OSH = orbitStabiliser isSetX φ x₀ (compTransversal f φ t)
      composite =
        ⟨ G ⟩
          ≃⟨ OSG ⟩
        X × ⟨ Subgroup→Group G (Stabiliser isSetX (φ ↾ f) x₀) ⟩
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
    module φ = Action φ
    module φ↾f = Action (φ ↾ homᵍ f)

  Rel≃ : {x y : Y} → φ↾f.Rel x y ≃ φ.Rel x y
  Rel≃ = Σ-cong-equiv-fst (GroupEquiv→Equiv f)

  Rel≃-∙ : {x y z : Y} (r : φ↾f.Rel x y) (s : φ↾f.Rel y z)
    → –> Rel≃ (r φ↾f.∙ᵃ s) ≡ –> Rel≃ r φ.∙ᵃ –> Rel≃ s
  Rel≃-∙ {x} {y} {z} (g , p) (h , q) = ΣPathP (f.pres· g h , S)
    where
      pp = ((g , p) φ↾f.∙ᵃ (h , q)) .snd
      qq1 = φ.◂Assoc x (–> Rel≃ (g , p) .fst) (–> Rel≃ (h , q) .fst)
      qq2 = (λ i → –> Rel≃ (g , p) .snd i φ.◂ –> Rel≃ (h , q) .fst)
      qq = qq1 ∙ qq2 ∙ q
      rr = ap (x φ.◂_) (f.pres· g h)
      S : Triangle₀₁₁₂ pp (sym qq) rr
      S = compPath→Square $
        rr ∙ qq ≡⟨ refl ⟩
        rr ∙ qq1 ∙ qq2 ∙ q ≡⟨ assoc rr qq1 (qq2 ∙ q) ⟩
        (rr ∙ qq1) ∙ qq2 ∙ q ≡⟨ refl ⟩
        pp ≡⟨ rUnit pp ⟩
        pp ∙ refl ∎

  ActionGroupoid≃ : ActionGroupoid (φ ↾ homᵍ f) ≃ ActionGroupoid φ
  ActionGroupoid≃ = //-cong φ↾f.isTransRel φ.isTransRel Rel≃ Rel≃-∙

-- precomposition commutes with restriction


funExtSq : {A : Type ℓ} {B : Type ℓ'} → {f₀ f₁ f₂ f₃ : A → B}
      → (p : (x : A) → f₀ x ≡ f₁ x )
      → (q : (x : A) → f₃ x ≡ f₂ x )
      → (r : (x : A) → f₀ x ≡ f₃ x )
      → (s : (x : A) → f₁ x ≡ f₂ x )
      → ((x : A) → Square (p x) (q x) (r x) (s x))
      → Square (funExt p) (funExt q) (funExt r) (funExt s)
funExtSq p q r s P i j a = P a i j


module _ {G H : Group ℓ} {X : Type ℓ'} (f : GroupHom G H) (φ : X ↶ H) (A : Type ℓ'') where

  open Action using ( _◂_ )
  private
    module G = GroupNotation G
    module H = GroupNotation H
    module f = IsGroupHom (f .snd)
    module φ = Action φ
    module A^φ↾f = Action (A ^ (φ ↾ f))
    module [A^φ]↾f = Action ((A ^ φ) ↾ f)

  ^-↾-◂Assoc : (v : X → A) (g h : ⟨ G ⟩)
    → PathP (λ i → Path (X → A) (λ x → v (x φ.◂ f.presinv (g G.· h) i)) (λ x → v (x φ.◂ f.presinv h i φ.◂ f.presinv g i)))
        (A^φ↾f.◂Assoc v g h) ([A^φ]↾f.◂Assoc v g h)
  ^-↾-◂Assoc v g h = S
    where
      S : Square
            (A^φ↾f.◂Assoc v g h)
            ([A^φ]↾f.◂Assoc v g h)
            (funExt λ x → ap v (ap (x φ.◂_) (f.presinv (g G.· h))))
            (funExt (λ x → ap v (ap₂ (λ g h → x φ.◂ h φ.◂ g) (f.presinv g) (f.presinv h))))

      p = f.presinv (g G.· h)
      q = ap H.inv (f.pres· g h)
      r = H.invDistr (f .fst g) (f .fst h)
      [fg]⁻¹ = H.inv (f .fst g)
      f[g⁻¹] = f .fst (G.inv g)
      [fh]⁻¹ = H.inv (f .fst h)
      f[h⁻¹] = f .fst (G.inv h)
      s = G.invDistr g h
      t = f.pres· (G.inv h) (G.inv g)
      aap : ∀ x → (φ ↾ f ◂ (φ ↾ f ◂ x) (h G.⁻¹ᵍ)) (g G.⁻¹ᵍ) ≡ x φ.◂ f .fst h H.⁻¹ᵍ φ.◂ f .fst g H.⁻¹ᵍ
      aap x = ap₂ (λ g h → x φ.◂ h φ.◂ g) (f.presinv g) (f.presinv h)

      S = funExtSq _ _ _ _
        λ x → compPath→Square (
          ap v (ap (x φ.◂_) p) ∙ ap v (ap (x φ.◂_) q) ∙ ap v (ap (x φ.◂_) r ∙ (φ.◂Assoc x [fh]⁻¹ [fg]⁻¹))
            ≡⟨ ap (ap v (ap (x φ.◂_) (f.presinv (g G.· h))) ∙_) (sym (ap-∙ v _ _)) ⟩
          ap v (ap (x φ.◂_) p) ∙ ap v (ap (x φ.◂_) q ∙ ap (x φ.◂_) r ∙ (φ.◂Assoc x [fh]⁻¹ [fg]⁻¹))
            ≡⟨ sym (ap-∙ v _ _) ⟩
          ap v (ap (x φ.◂_) p ∙ ap (x φ.◂_) q ∙ ap (x φ.◂_) r ∙ (φ.◂Assoc x [fh]⁻¹ [fg]⁻¹))
            ≡⟨ sorry ⟩
          ap v (ap (x φ.◂_) (p ∙ q ∙ r) ∙ (φ.◂Assoc x [fh]⁻¹ [fg]⁻¹))
            ≡⟨ sorry ⟩
          ap v ((ap (x φ.◂_) ((ap (f .fst) s) ∙ t) ∙ φ.◂Assoc x f[h⁻¹] f[g⁻¹]) ∙ (ap (λ a → x φ.◂ f[h⁻¹] φ.◂ a) (f.presinv g) ∙ ap (λ b → x φ.◂ b φ.◂ [fg]⁻¹) (f.presinv h)))
            ≡⟨ ap (λ P → ap v ((ap (x φ.◂_) ((ap (f .fst) s) ∙ t) ∙ φ.◂Assoc x f[h⁻¹] f[g⁻¹]) ∙ P)) (sym (ap₂-coh (λ g h → x φ.◂ h φ.◂ g) (f.presinv g) (f.presinv h))) ⟩
          ap v ((ap (x φ.◂_) ((ap (f .fst) s) ∙ t) ∙ φ.◂Assoc x f[h⁻¹] f[g⁻¹]) ∙ aap x)
            ≡⟨ sorry ⟩
          ap v (((ap (x φ.◂_) (ap (f .fst) s)) ∙ ap (x φ.◂_) t ∙ φ.◂Assoc x f[h⁻¹] f[g⁻¹]) ∙ aap x)
            ≡⟨ refl ⟩
          ap v ((ap ((φ ↾ f) ◂ x) s ∙ ◂Assoc (φ ↾ f) x (G.inv h) (G.inv g)) ∙ aap x)
            ≡⟨ ap-∙ v _ _ ⟩
          ap v (ap ((φ ↾ f) ◂ x) s ∙ ◂Assoc (φ ↾ f) x (G.inv h) (G.inv g)) ∙ ap v (aap x) ∎
          )

  ^-↾-◂Id : (v : X → A)
    → PathP (λ i → Path (X → A) (funExt (λ x → ap (λ g → v (x φ.◂ g)) (f.presinv G.1g)) i) v)
        (A^φ↾f.◂Id v) ([A^φ]↾f.◂Id v)
  ^-↾-◂Id v = R
    where R : Triangle₀₁₁₂
              (A^φ↾f.◂Id v)
              (sym ([A^φ]↾f.◂Id v))
              (funExt (λ x → ap (λ g → v (x φ.◂ g)) (f.presinv G.1g)))
          R = funExtSq _ _ _ _
              λ x → compPath→Square (
                ap v (ap (x φ.◂_) (f.presinv G.1g)) ∙ ap v (ap (λ g → x φ.◂ H.inv g) f.pres1) ∙ ap v (ap (x φ.◂_) H.inv1g ∙ (φ.◂Id x))
                  ≡⟨ ap (ap v (ap (x φ.◂_) (f.presinv G.1g)) ∙_) (sym (ap-∙ v (ap (λ g → x φ.◂ H.inv g) f.pres1) (ap (x φ.◂_) H.inv1g ∙ (φ.◂Id x)))) ⟩
                ap v (ap (x φ.◂_) (f.presinv G.1g)) ∙ ap v (ap (λ g → x φ.◂ H.inv g) f.pres1 ∙ (ap (x φ.◂_) H.inv1g ∙ (φ.◂Id x)))
                  ≡⟨ sym (ap-∙ v _ _) ⟩
                ap v (ap (x φ.◂_) (f.presinv G.1g) ∙ (ap (λ g → (x φ.◂ H.inv g)) f.pres1) ∙ ap (x φ.◂_) H.inv1g ∙ (φ.◂Id x))
                  ≡⟨ refl ⟩
                ap v (ap (x φ.◂_) (f.presinv G.1g) ∙ ap (x φ.◂_) (ap H.inv f.pres1) ∙ ap (x φ.◂_) H.inv1g ∙ (φ.◂Id x))
                  ≡⟨ ap (λ p → ap v (ap (x φ.◂_) (f.presinv G.1g) ∙ p)) (assoc _ _ _) ⟩
                ap v (ap (x φ.◂_) (f.presinv G.1g) ∙ (ap (x φ.◂_) (ap H.inv f.pres1) ∙ ap (x φ.◂_) H.inv1g) ∙ (φ.◂Id x))
                  ≡⟨ ap (λ p → ap v (ap (x φ.◂_) (f.presinv G.1g) ∙ p ∙ (φ.◂Id x))) (sym (ap-∙ (x φ.◂_) _ _)) ⟩
                ap v (ap (x φ.◂_) (f.presinv G.1g) ∙ ap (x φ.◂_) ((ap H.inv f.pres1) ∙ H.inv1g) ∙ (φ.◂Id x))
                  ≡⟨ ap (λ p → ap v p) (assoc _ _ _) ⟩
                ap v ((ap (x φ.◂_) (f.presinv G.1g) ∙ ap (x φ.◂_) ((ap H.inv f.pres1) ∙ H.inv1g)) ∙ (φ.◂Id x))
                  ≡⟨ ap (λ p → ap v (p ∙ (φ.◂Id x))) (sym (ap-∙ (x φ.◂_) _ _)) ⟩
                ap v (ap (x φ.◂_) ((f.presinv G.1g) ∙ (ap H.inv f.pres1) ∙ H.inv1g) ∙ (φ.◂Id x))
                  ≡⟨ ap (λ p → ap v (ap (x φ.◂_) p ∙ (φ.◂Id x))) (H.is-set _ _ _ _) ⟩
                ap v (ap (x φ.◂_) (ap (f .fst) G.inv1g ∙ f.pres1) ∙ (φ.◂Id x))
                  ≡⟨ ap (λ p → (ap v (p ∙ (φ.◂Id x)))) (ap-∙ (φ._◂_ x) (ap (f .fst) G.inv1g) f.pres1) ⟩
                ap v ((ap (x φ.◂_) (ap (f .fst) G.inv1g) ∙ (ap (x φ.◂_) f.pres1)) ∙ (φ.◂Id x))
                  ≡⟨ ap (ap v) (sym (assoc (ap (x φ.◂_) (ap (f .fst) G.inv1g)) (ap (x φ.◂_) f.pres1) (φ.◂Id x))) ⟩
                ap v (ap (x φ.◂_) (ap (f .fst) G.inv1g) ∙ (ap (x φ.◂_) f.pres1) ∙ (φ.◂Id x))
                  ≡⟨ rUnit _ ⟩
                ap v (ap (x φ.◂_) (ap (f .fst) G.inv1g) ∙ (ap (x φ.◂_) f.pres1) ∙ (φ.◂Id x)) ∙ refl ∎
              )

  ^-↾ : A ^ (φ ↾ f) ≡ (A ^ φ) ↾ f
  ^-↾ i ._◂_ v g x = v (x φ.◂ f.presinv g i)
  ^-↾ i .◂Assoc v g h = ^-↾-◂Assoc v g h i
  ^-↾ i .◂Id v = ^-↾-◂Id v i

-- change of group for wreath products

module _ {G H : Group ℓ} {X : Type ℓ'} (f : GroupEquiv G H) (φ : X ↶ H) (A : Type ℓ'') where

  ≀-↾≃ : A ≀ φ ↾ homᵍ f ≃ A ≀ φ
  ≀-↾≃ =
    A ≀ φ ↾ homᵍ f
      ≃⟨ pathToEquiv (ap ActionGroupoid (^-↾ (homᵍ f) φ A)) ⟩
    ActionGroupoid ((A ^ φ) ↾ homᵍ f)
      ≃⟨ ActionGroupoid≃ f (A ^ φ) ⟩
    A ≀ φ
      ■
