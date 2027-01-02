module En.YB.Properties where

open import En.Prelude
open import En.MG using ( MG*Sq ; MG*Fun*Sq )
open import En.SMG using ( SMG*Sq ; SMG*Fun*Sq ; SMG*Sq→MG*Sq )
open import En.SList.Base
open import En.YB.Base
open import En.Free

module _ {ℓ ℓ'} {A : Type ℓ} {A* : SMG*Sq A} {B : Type ℓ'} {B* : SMG*Sq B}
         {f : A → B} (F : MG*Fun*Sq (SMG*Sq→MG*Sq A*) (SMG*Sq→MG*Sq B*) f) where
  private
    module A* = SMG*Sq A*
    module B* = SMG*Sq B*
    module F = MG*Fun*Sq F
    open SMG*Fun*Sq

  YBAct+MG→SMG : YBAct A B → SMG*Fun*Sq A* B* f
  YBAct+MG→SMG α .-𝕀 = F.-𝕀
  YBAct+MG→SMG α .-⊗ = F.-⊗
  YBAct+MG→SMG α .-α₌ = F.-α₌
  YBAct+MG→SMG α .-α₁ = F.-α₁
  YBAct+MG→SMG α .-α₂ = F.-α₂
  YBAct+MG→SMG α .-Λ = F.-Λ
  YBAct+MG→SMG α .-ρ = F.-ρ
  YBAct+MG→SMG α .-β X Y = sorry

module _ {ℓ ℓ'} {El : Type ℓ} {M* : MG*Sq El} {A : Type ℓ'} (Op : YBOp M* A) where

  private
    module M = MG*Sq M*
    module Op = YBOp Op
  open YBAct

  YBOp→YBAct : YBAct A El
  YBOp→YBAct ._▸_ x w = Op.[ x ] M.⊗ w
  YBOp→YBAct .σ x y = σ▸ M* (Op.σ x y)
  YBOp→YBAct .σ² x y w i = σ▸ M* (Op.σ² x y i) w
  YBOp→YBAct .yb x y z w = ⬡∙→⬡ (Op.yb x y z w)
  YBOp→YBAct .isGpd = M.is-groupoid

module Properties {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} (C* : YBAct A C) where

  open YBAct C*

  σσ : (x y : A) (w : C) → σ x y w ∙ σ y x w ≡ refl
  σσ x y w = ap (σ x y w ∙_) (σ² x y w) ∙ rCancel (σ x y w)

open Properties public

module _ {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} (C* : YBAct A C) where

  private
    module C = YBAct C*

  idYBActHom : YBActHom C* C* (idfun C)
  idYBActHom .-▸ x w = refl
  idYBActHom .-σ x y w = ⬡refl (C.σ x y w)

module _ {ℓ ℓ' ℓ'' ℓ'''} {A : Type ℓ} {A' : Type ℓ'} {C : Type ℓ''} {D : Type ℓ'''}
  (f : A' → A) {C* : YBAct A C} {D* : YBAct A D} {g : C → D} where

  restrictYBActHom : YBActHom C* D* g → YBActHom (restrictYBAct f C*) (restrictYBAct f D*) g
  restrictYBActHom h .-▸ x = h .-▸ (f x)
  restrictYBActHom h .-σ x y = h .-σ (f x) (f y)

module _ {ℓ ℓ' ℓ''} {A : Type ℓ} {C : Type ℓ'} {D : Type ℓ''}
  {C* : YBAct A C} {D* : YBAct A D} {f : C → D} where

  private
    module C = YBAct C*
    module D = YBAct D*

  YBActHom≡ : {h h' : YBActHom C* D* f} → (∀ x w → h .-▸ x w ≡ h' .-▸ x w) → h ≡ h'
  YBActHom≡ {h} {h'} e i .-▸ x w = e x w i
  YBActHom≡ {h} {h'} e i .-σ =
    isProp→PathP
      {B = λ i → (x y : A) (w : C)
        → Hexagon (e x (y C.▸ w) i) (ap (x D.▸_) (e y w i)) (D.σ x y (f w))
                  (ap (y D.▸_) (e x w i)) (e y (x C.▸ w) i) (ap f (C.σ x y w))}
      (λ i → isPropΠ3 λ _ _ _ → isGroupoid→isPropHexagon D.isGpd)
      (h .-σ) (h' .-σ) i

module _ {ℓ ℓ' ℓ''} {A : Type ℓ} {C : Type ℓ'} {D : Type ℓ''}
  {C* : YBAct A C} {D* : YBAct A D} {f : C → D} where

  private
    module C where
      open YBAct C* public
      open YBAct▸* C* public
    module D where
      open YBAct D* public
      open YBAct▸* D* public

  -- lift along lists
  module _ (h : YBActHom C* D* f) where

    -▸*∷ : (x : A) {u : C} {v : D} → f u ≡ v → f (x C.▸ u) ≡ x D.▸ v
    -▸*∷ x {u} p = h .-▸ x u ∙ ap (x D.▸_) p

    --                           g₆ ────σ x y v────→ h₇
    --                           ↑                   ↑
    --                 x ▸ y ▸ p │         □         │ y ▸ x ▸ p
    --                           │                   │
    --                           c₂ ──σ x y (f u)──→ d₃
    --                           ↑                   ↑
    -- -▸ x (y ▸ u) ∙ x ▸ -▸ y u │       ₀₂₃₅        │ -▸ y (x ▸ u) ∙ y ▸ -▸ x u
    --                           │                   │
    --                           a₀ ──f (σ x y u)──→ f₅
    --
    -▸*-swap : (x y : A) {u : C} {v : D} (p : f u ≡ v)
      → Square (-▸*∷ x (-▸*∷ y p)) (-▸*∷ y (-▸*∷ x p)) (ap f (C.σ x y u)) (D.σ x y v)
    -▸*-swap x y {u} p =
      (⬡→⬡₀₂₃₅ (h .-σ x y u) ⬡₀₂₃₅∙₂□ homotopyNaturalSq (D.σ x y) p) □∙₀⬭ B x y □∙₂⬭ B y x
      where
        B : (a b : A) → Bigon (h .-▸ a (b C.▸ u) ∙ ap (a D.▸_) (h .-▸ b u) ∙ ap (λ v → a D.▸ b D.▸ v) p)
                              (-▸*∷ a (-▸*∷ b p))
        B a b = ap (h .-▸ a (b C.▸ u) ∙_) (sym (ap-∙ (a D.▸_) (h .-▸ b u) (ap (b D.▸_) p)))

    opaque
      -▸* : (xs : SList A) (w : C) → f (xs C.▸* w) ≡ xs D.▸* f w
      -▸* xs w =
        SListRecPaths.rec (λ xs → f (xs C.▸* w)) (λ xs → xs D.▸* f w)
          refl (λ x → -▸*∷ x) (λ x y → -▸*-swap x y) D.isGpd xs

    opaque
      unfolding -▸*

      -▸*-nil : (w : C) → -▸* nil w ≡ refl
      -▸*-nil w = refl

      -▸*-cons : (x : A) (xs : SList A) (w : C) → -▸* (x :: xs) w ≡ -▸*∷ x (-▸* xs w)
      -▸*-cons x xs w = refl

module _ {ℓ ℓ'} {A : Type ℓ} {C : Type ℓ'} (C* : YBAct A C) where

  private
    module C where
      open YBAct C* public
      open YBAct▸* C* public

  -▸*-idYBActHom : (xs : SList A) (w : C) → -▸* (idYBActHom C*) xs w ≡ refl
  -▸*-idYBActHom xs w =
    SListRec2Paths.rec (λ xs → xs C.▸* w) (λ xs → xs C.▸* w)
      (λ xs → -▸* (idYBActHom C*) xs w) (λ _ → refl)
      (-▸*-nil (idYBActHom C*) w)
      (λ x {xs} P → -▸*-cons (idYBActHom C*) x xs w ∙ ap (-▸*∷ (idYBActHom C*) x) P ∙ sym (rUnit refl))
      C.isGpd xs

module _ {ℓ ℓ' ℓ'' ℓ'''} {A : Type ℓ} {C : Type ℓ'} {D : Type ℓ''} {E : Type ℓ'''}
  {C* : YBAct A C} {D* : YBAct A D} {E* : YBAct A E} {f : C → D} {g : D → E} where

  private
    module C where
      open YBAct C* public
      open YBAct▸* C* public
    module D where
      open YBAct D* public
      open YBAct▸* D* public
    module E where
      open YBAct E* public
      open YBAct▸* E* public

  -▸*∷-compYBActHom : (h : YBActHom C* D* f) (k : YBActHom D* E* g) (x : A) {u : C} {v : D} {e : E}
    (q : f u ≡ v) (s : g v ≡ e)
    → Bigon (ap g (-▸*∷ h x q) ∙ -▸*∷ k x s)
            ((ap g (h .-▸ x u) ∙ k .-▸ x (f u)) ∙ ap (x E.▸_) (ap g q ∙ s))
  -▸*∷-compYBActHom h k x {u} {v} q s =
    let p = h .-▸ x u ; r = k .-▸ x v
    in ap (_∙ (r ∙ ap (x E.▸_) s)) (ap-∙ g p (ap (x D.▸_) q))
       ∙ sym (assoc _ _ _)
       ∙ ap (ap g p ∙_) (assoc _ r _
                         ∙ ap (_∙ ap (x E.▸_) s) (sym (homotopyNatural (k .-▸ x) q))
                         ∙ sym (assoc _ _ _))
       ∙ assoc _ _ _
       ∙ ap ((ap g p ∙ k .-▸ x (f u)) ∙_) (sym (ap-∙ (x E.▸_) (ap g q) s))

  compYBActHom : YBActHom C* D* f → YBActHom D* E* g → YBActHom C* E* (g ∘ f)
  compYBActHom h k .-▸ x w = ap g (h .-▸ x w) ∙ k .-▸ x (f w)
  compYBActHom h k .-σ x y w =
    ⬡₀₂₃₅→⬡ (□≡ (-▸*∷-compYBActHom h k x (h .-▸ y w) (k .-▸ y (f w))) refl
                (-▸*∷-compYBActHom h k y (h .-▸ x w) (k .-▸ x (f w))) refl
      (□-ap g (⬡→⬡₀₂₃₅ (h .-σ x y w)) ∙h ⬡→⬡₀₂₃₅ (k .-σ x y (f w))))

  -▸*-compYBActHom : (h : YBActHom C* D* f) (k : YBActHom D* E* g) (xs : SList A) (w : C)
    → -▸* (compYBActHom h k) xs w ≡ ap g (-▸* h xs w) ∙ -▸* k xs (f w)
  -▸*-compYBActHom h k xs w =
    SListRec2Paths.rec (λ xs → g (f (xs C.▸* w))) (λ xs → xs E.▸* g (f w))
      (λ xs → -▸* (compYBActHom h k) xs w) (λ xs → ap g (-▸* h xs w) ∙ -▸* k xs (f w))
      (-▸*-nil (compYBActHom h k) w ∙ rUnit refl
        ∙ λ i → ap g (-▸*-nil h w (~ i)) ∙ -▸*-nil k (f w) (~ i))
      (λ x {xs} P →
        -▸*-cons (compYBActHom h k) x xs w
        ∙ ap (-▸*∷ (compYBActHom h k) x) P
        ∙ sym (-▸*∷-compYBActHom h k x (-▸* h xs w) (-▸* k xs (f w)))
        ∙ λ i → ap g (-▸*-cons h x xs w (~ i)) ∙ -▸*-cons k x xs (f w) (~ i))
      E.isGpd xs

module _ {ℓA ℓC ℓD} {A : Type ℓA} {C : Type ℓC} {D : Type ℓD}
  {C* : YBAct A C} {D* : YBAct A D} {f : C → D} where

  compYBActHom-idl : (h : YBActHom C* D* f) → compYBActHom (idYBActHom C*) h ≡ h
  compYBActHom-idl h = YBActHom≡ λ x w → sym (lUnit (h .-▸ x w))

  compYBActHom-idr : (h : YBActHom C* D* f) → compYBActHom h (idYBActHom D*) ≡ h
  compYBActHom-idr h = YBActHom≡ λ x w → sym (rUnit (h .-▸ x w))

module _ {ℓA ℓC ℓD ℓE ℓF} {A : Type ℓA} {C : Type ℓC} {D : Type ℓD} {E : Type ℓE} {F : Type ℓF}
  {C* : YBAct A C} {D* : YBAct A D} {E* : YBAct A E} {F* : YBAct A F}
  {f : C → D} {g : D → E} {l : E → F} where

  compYBActHom-assoc : (h : YBActHom C* D* f) (k : YBActHom D* E* g) (m : YBActHom E* F* l)
    → compYBActHom (compYBActHom h k) m ≡ compYBActHom h (compYBActHom k m)
  compYBActHom-assoc h k m = YBActHom≡ λ x w →
    ap (_∙ m .-▸ x (g (f w))) (ap-∙ l (ap g (h .-▸ x w)) (k .-▸ x (f w)))
    ∙ sym (assoc _ _ _)

YBActStructure : {ℓA : Level} (A : Type ℓA) (ℓ : Level) → Structure ℓ (ℓ-max ℓA ℓ) (ℓ-max ℓA ℓ)
YBActStructure A ℓ .Structure.Str = YBAct A
YBActStructure A ℓ .Structure.Hom = YBActHom
YBActStructure A ℓ .Structure.idHom = idYBActHom
YBActStructure A ℓ .Structure.compHom = compYBActHom

module _ {ℓ ℓ' ℓ''} {A : Type ℓ} {C : Type ℓ'} {D : Type ℓ''}
  {C* : YBAct A C} {D* : YBAct A D} {f g : C → D} where

  private
    module C where
      open YBAct C* public
      open YBAct▸* C* public
    module D where
      open YBAct D* public
      open YBAct▸* D* public

  -- 2-cells of homs
  YBActHomSq : YBActHom C* D* f → YBActHom C* D* g → ((w : C) → f w ≡ g w) → Type _
  YBActHomSq h k θ = (x : A) (w : C) → Square (θ (x C.▸ w)) (ap (x D.▸_) (θ w)) (h .-▸ x w) (k .-▸ x w)

  YBActHomSq→PathP : {h : YBActHom C* D* f} {k : YBActHom C* D* g} {θ : (w : C) → f w ≡ g w}
    → YBActHomSq h k θ → PathP (λ i → YBActHom C* D* (λ w → θ w i)) h k
  YBActHomSq→PathP H i .-▸ x w j = H x w j i
  YBActHomSq→PathP {h} {k} {θ} H i .-σ =
    isProp→PathP
      {B = λ i → (x y : A) (w : C)
        → Hexagon (λ j → H x (y C.▸ w) j i) (ap (x D.▸_) (λ j → H y w j i)) (D.σ x y (θ w i))
                  (ap (y D.▸_) (λ j → H x w j i)) (λ j → H y (x C.▸ w) j i) (ap (λ v → θ v i) (C.σ x y w))}
      (λ i → isPropΠ3 λ _ _ _ → isGroupoid→isPropHexagon D.isGpd)
      (h .-σ) (k .-σ) i

  YBActHomSq→Path : (h : YBActHom C* D* f) (k : YBActHom C* D* g) (θ : (w : C) → f w ≡ g w)
    → YBActHomSq h k θ → Path (Σ (C → D) (YBActHom C* D*)) (f , h) (g , k)
  YBActHomSq→Path h k θ H i .fst w = θ w i
  YBActHomSq→Path h k θ H i .snd = YBActHomSq→PathP {h = h} {k} {θ} H i


module _ {ℓA ℓC ℓX} {A : Type ℓA} {C : Type ℓC} (X : Type ℓX) (isGpdX : isGroupoid X) (C* : YBAct A C) where

  private
    module C = YBAct C*
  open YBAct

  ⊗YBAct : YBAct A (C × X)
  ⊗YBAct ._▸_ a (c , x) = a C.▸ c , x
  ⊗YBAct .σ a b (c , x) i = C.σ a b c i , x
  ⊗YBAct .σ² a b (c , x) i j = C.σ² a b c i j , x
  ⊗YBAct .yb a b a' (c , x) = ⬡-ap (_, x) (C.yb a b a' c)
  ⊗YBAct .isGpd = isOfHLevel× 3 C.isGpd isGpdX

module Copower {ℓA ℓC ℓX ℓY} {A : Type ℓA} {C : Type ℓC} (X : Type ℓX) (isGpdX : isGroupoid X)
  (C* : YBAct A C) {Y : Type ℓY} (Y* : YBAct A Y) where

  _♭ : Σ (C × X → Y) (YBActHom (⊗YBAct X isGpdX C*) Y*) → X → Σ (C → Y) (YBActHom C* Y*)
  ((g , hg) ♭) x .fst c = g (c , x)
  ((g , hg) ♭) x .snd .-▸ a c = hg .-▸ a (c , x)
  ((g , hg) ♭) x .snd .-σ a b c = hg .-σ a b (c , x)

  _♯ : (X → Σ (C → Y) (YBActHom C* Y*)) → Σ (C × X → Y) (YBActHom (⊗YBAct X isGpdX C*) Y*)
  (G ♯) .fst p = G (snd p) .fst (fst p)
  (G ♯) .snd .-▸ a p = G (snd p) .snd .-▸ a (fst p)
  (G ♯) .snd .-σ a b p = G (snd p) .snd .-σ a b (fst p)

  ♭♯ : (G : X → Σ (C → Y) (YBActHom C* Y*)) → (G ♯) ♭ ≡ G
  ♭♯ G = refl

  ♯♭ : (g : Σ (C × X → Y) (YBActHom (⊗YBAct X isGpdX C*) Y*)) → (g ♭) ♯ ≡ g
  ♯♭ g = refl

  univ : isEquiv _♭
  univ = isoToIsEquiv (iso _♭ _♯ ♭♯ ♯♭)
