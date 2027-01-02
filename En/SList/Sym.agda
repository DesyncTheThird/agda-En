module En.SList.Sym where

open import En.Prelude hiding ( _·_ ; Rel )
open FN hiding ( fzero ; fsuc ; FinVec )
open FS using ( fzero ; fsuc )
import Cubical.Data.Sum as ⊎
import Cubical.Data.Empty as ⊥
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using ( makeIsGroupHom )
open import En.GroupoidQuotients as GQ hiding ( rec ; elim )
open import En.GroupAction hiding ( ◂Assoc ; ▹Assoc )
open import En.SList.Base
open import En.Sn.Base as Sn hiding ( nil ; _::_ ; [_] )
open import En.Sn.Properties
open import En.Sn.Permutation
open import En.Sn.Presentation using ( ↑ ; ↑Hom )
open import En.Sn.Stairs using ( !-↑-fzero ; !-↑-fsuc )
open import En.YB.Base
open import En.YB.Properties
open import En.YB.Free

-- vectors as functions on positions
-- library uses FN but we're using FS

FinVec : Type ℓ → ℕ → Type ℓ
FinVec A m = FS.Fin m → A

-- vectors up to the coxeter groups acting on positions

Vec//𝔖 : Type ℓ → Type ℓ
Vec//𝔖 A = Σ[ m ∈ ℕ ] A ≀ 𝔖Action m

-- as the extension of a container

𝔖Container : ActionContainer ℓ-zero ℓ-zero ℓ-zero
𝔖Container = actionContainer ℕ FS.Fin 𝔖 𝔖Action

_ : {A : Type ℓ} → Vec//𝔖 A ≡ ⟦ 𝔖Container ⟧ A
_ = refl

private
  module 𝔖 {m : ℕ} where
    open GroupStr (𝔖 m .snd) public
    open RightAction (𝔖Action m) public

  open 𝔖 using ( _◂_ )

-- shift up

↑𝔖Hom : (m : ℕ) → GroupHom (𝔖 m) (𝔖 (suc m))
↑𝔖Hom zero .fst _ = Sn.nil
↑𝔖Hom zero .snd = makeIsGroupHom λ _ _ → refl
↑𝔖Hom (suc n) = ↑Hom

↑𝔖 : (m : ℕ) → ⟨ 𝔖 m ⟩ → ⟨ 𝔖 (suc m) ⟩
↑𝔖 m = ↑𝔖Hom m .fst

↑𝔖-· : (m : ℕ) (σ ρ : ⟨ 𝔖 m ⟩) → ↑𝔖 m (𝔖._·_ {m} σ ρ) ≡ 𝔖._·_ {suc m} (↑𝔖 m σ) (↑𝔖 m ρ)
↑𝔖-· m = IsGroupHom.pres· (↑𝔖Hom m .snd)

private
  _ : ↑𝔖 zero tt ≡ Sn.nil
  _ = refl

  _ : ↑𝔖 2 Sn.[ 0 ] ≡ Sn.[ 1 ]
  _ = refl

↑↑-comm : {n : ℕ} (σ : Sym n) → 0 Sn.:: ↑ (↑ σ) ≡ ↑ (↑ σ) ++ Sn.[ 0 ]
↑↑-comm {n} =
  SymElimProp.elim (λ σ → 0 Sn.:: ↑ (↑ σ) ≡ ↑ (↑ σ) ++ Sn.[ 0 ])
    refl
    (λ k {σ} ih →
      0 Sn.:: FN.fsuc (FN.fsuc k) Sn.:: ↑ (↑ σ)
        ≡⟨ sym (comm 0 (FN.fsuc (FN.fsuc k))  tt (↑ (↑ σ))) ⟩
      FN.fsuc (FN.fsuc k) Sn.:: 0 Sn.:: ↑ (↑ σ)
        ≡⟨ ap (FN.fsuc (FN.fsuc k) Sn.::_) ih ⟩
      FN.fsuc (FN.fsuc k) Sn.:: (↑ (↑ σ) ++ Sn.[ 0 ])
        ∎)
    (λ σ → trunc (0 Sn.:: ↑ (↑ σ)) (↑ (↑ σ) ++ Sn.[ 0 ]))

↑𝔖²-comm : (m : ℕ) (σ : ⟨ 𝔖 m ⟩)
  → 𝔖._·_ {suc (suc m)} Sn.[ 0 ] (↑𝔖 (suc m) (↑𝔖 m σ)) ≡ 𝔖._·_ {suc (suc m)} (↑𝔖 (suc m) (↑𝔖 m σ)) Sn.[ 0 ]
↑𝔖²-comm zero σ = refl
↑𝔖²-comm (suc n) σ = ↑↑-comm σ

module _ {A : Type ℓ} where

  private
    module W {m : ℕ} where
      open LeftAction (A ^ˡ 𝔖Action m) public
      open LeftOrbit (A ^ˡ 𝔖Action m) public
      open Positions (𝔖Action m) {A} public

  open W

  FinVecRel : {m : ℕ} → FinVec A m → FinVec A m → Type ℓ
  FinVecRel {m} = Rel {m}

  isTransFinVecRel : {m : ℕ} → BinaryRelation.isTrans (FinVecRel {m})
  isTransFinVecRel {m} = isTransRel {m}

  -- vectors as lists

  FinVec→SList : {n : ℕ} → FinVec A n → SList A
  FinVec→SList {zero} v = nil
  FinVec→SList {suc n} v = v 0 :: FinVec→SList (v ∘ fsuc)

  private
    vec3 : A → A → A → FinVec A 3
    vec3 a b c fzero = a
    vec3 a b c (fsuc fzero) = b
    vec3 a b c (fsuc (fsuc fzero)) = c

    module _ (a b c : A) where
      _ : FinVec→SList (vec3 a b c) ≡ a :: b :: c :: nil
      _ = refl

  -- pointwise equal vectors are equal lists

  FinVec→SList≡ : {m : ℕ} {v w : FinVec A m}
    → ((x : FS.Fin m) → v x ≡ w x) → FinVec→SList v ≡ FinVec→SList w
  FinVec→SList≡ H = ap FinVec→SList (funExt H)

  -- generators act by swaps

  swapAt : {n : ℕ} (k : Fin n) (u : FinVec A (suc n)) → FinVec→SList (u ∘ τ {n} k) ≡ FinVec→SList u
  swapAt {zero} (_ , ())
  swapAt {suc n} (zero , _) u = swap (u 1) (u 0) (FinVec→SList (u ∘S fsuc ∘S fsuc))
  swapAt {suc n} (suc k , ϕ) u = ap (u 0 ::_) (swapAt {n} (k , ϕ) (u ∘ fsuc))

  private
    module _ (a b c : A) where
      _ : swapAt {2} 0 (vec3 a b c) ≡ swap b a (c :: nil)
      _ = refl

      _ : swapAt {2} 1 (vec3 a b c) ≡ ap (a ::_) (swap c b nil)
      _ = refl

  swapAt² : {n : ℕ} (k l : Fin n) (u : FinVec A (suc n))
    → FinVec→SList (u ∘ τ {n} k ∘ τ {n} l) ≡ FinVec→SList u
  swapAt² k l u = swapAt l (u ∘ τ k) ∙ swapAt k u

  swapAt³ : {n : ℕ} (k l m : Fin n) (u : FinVec A (suc n))
    → FinVec→SList (u ∘ τ {n} k ∘ τ {n} l ∘ τ {n} m) ≡ FinVec→SList u
  swapAt³ k l m u = swapAt m (u ∘ τ k ∘ τ l) ∙ swapAt² k l u

  swapAt²-fsuc : {n : ℕ} {k l : ℕ} (ϕ₁ : k <ᵗ n) (ϕ₂ : l <ᵗ n) (u : FinVec A (suc (suc n)))
    → ap (u 0 ::_) (swapAt² {n} (k , ϕ₁) (l , ϕ₂) (u ∘ fsuc)) ≡ swapAt² {suc n} (suc k , ϕ₁) (suc l , ϕ₂) u
  swapAt²-fsuc {k = k} {l} ϕ₁ ϕ₂ u = ap-∙ (u 0 ::_) (swapAt (l , ϕ₂) (u ∘ fsuc ∘ τ (k , ϕ₁))) (swapAt (k , ϕ₁) (u ∘ fsuc))

  swapAt³-fsuc : {n : ℕ} {k l m : ℕ} (ϕ₁ : k <ᵗ n) (ϕ₂ : l <ᵗ n) (ϕ₃ : m <ᵗ n) (u : FinVec A (suc (suc n)))
    → ap (u 0 ::_) (swapAt³ {n} (k , ϕ₁) (l , ϕ₂) (m , ϕ₃) (u ∘ fsuc))
    ≡ swapAt³ {suc n} (suc k , ϕ₁) (suc l , ϕ₂) (suc m , ϕ₃) u
  swapAt³-fsuc {k = k} {l} {m} ϕ₁ ϕ₂ ϕ₃ u =
    ap-∙³ (u 0 ::_)
      (swapAt (m , ϕ₃) (u ∘ fsuc ∘ τ (k , ϕ₁) ∘ τ (l , ϕ₂)))
      (swapAt (l , ϕ₂) (u ∘ fsuc ∘ τ (k , ϕ₁)))
      (swapAt (k , ϕ₁) (u ∘ fsuc))

  swapAt²-∙ : {n : ℕ} (k l : Fin n) (u : FinVec A (suc n)) {xs : SList A} (p : FinVec→SList u ≡ xs)
    → swapAt² k l u ∙ p ≡ swapAt l (u ∘ τ k) ∙ swapAt k u ∙ p
  swapAt²-∙ k l u p = sym (assoc (swapAt l (u ∘ τ k)) (swapAt k u) p)

  swapAt³-∙ : {n : ℕ} (k l m : Fin n) (u : FinVec A (suc n)) {xs : SList A} (p : FinVec→SList u ≡ xs)
    → swapAt³ k l m u ∙ p ≡ swapAt m (u ∘ τ k ∘ τ l) ∙ swapAt l (u ∘ τ k) ∙ swapAt k u ∙ p
  swapAt³-∙ k l m u p =
    swapAt³ k l m u ∙ p
      ≡⟨ sym (assoc (swapAt m (u ∘ τ k ∘ τ l)) (swapAt² k l u) p) ⟩
    swapAt m (u ∘ τ k ∘ τ l) ∙ swapAt² k l u ∙ p
      ≡⟨ ap (swapAt m (u ∘ τ k ∘ τ l) ∙_) (swapAt²-∙ k l u p) ⟩
    swapAt m (u ∘ τ k ∘ τ l) ∙ swapAt l (u ∘ τ k) ∙ swapAt k u ∙ p
      ∎

  -- satisfy the coxeter relations

  swapAt-cancel : {n : ℕ} (k : Fin n) (u : FinVec A (suc n))
    → Triangle₀₂₂₁
        (FinVec→SList≡ (λ x → ap u (τInvol k x)))
        refl
        (swapAt² k k u)
  swapAt-cancel {zero} (_ , ())
  swapAt-cancel {suc n} (zero , _) u =
    △₀₁₂₀→△∙ (□-inv (swap x y xs) refl □∙₁⬭ sym (swap² x y xs))
    where
      x = u 0
      y = u 1
      xs = FinVec→SList (u ∘S fsuc ∘S fsuc)
  swapAt-cancel {suc n} (suc k , ϕ) u =
    □-ap (u 0 ::_) (swapAt-cancel (k , ϕ) (u ∘ fsuc)) □∙₀⬭
      swapAt²-fsuc ϕ ϕ u

  swapAt-comm : {n : ℕ} (k l : Fin n) (ψ : suc (k .fst) <ᵗ l .fst) (u : FinVec A (suc n))
    → Triangle₀₂₂₁
        (FinVec→SList≡ (λ x → ap u (τComm k l ψ x)))
        (swapAt² l k u)
        (swapAt² k l u)
  swapAt-comm {zero} (_ , ())
  swapAt-comm {suc n} (zero , _) (zero , _) ()
  swapAt-comm {suc n} (zero , _) (suc zero , _) ()
  swapAt-comm {suc zero} (zero , _) (suc (suc l) , ()) ψ u
  swapAt-comm {suc (suc n)} (zero , _) (suc (suc l) , ϕ₂) ψ u =
    sym (homotopyNatural (swap (u 1) (u 0)) (swapAt (l , ϕ₂) (u ∘S fsuc ∘S fsuc)))
  swapAt-comm {suc n} (suc k , _) (zero , _) ()
  swapAt-comm {suc (suc n)} (suc k , ϕ₁) (suc l , ϕ₂) ψ u =
    □-ap (u 0 ::_) (swapAt-comm (k , ϕ₁) (l , ϕ₂) ψ (u ∘ fsuc)) □∙₀⬭
      swapAt²-fsuc ϕ₁ ϕ₂ u □∙₂⬭
      swapAt²-fsuc ϕ₂ ϕ₁ u

  swapAt-braid : {n : ℕ} (k l : Fin n) (δ : suc (k .fst) ≡ l .fst) (u : FinVec A (suc n))
    → Triangle₀₂₂₁
        (FinVec→SList≡ (λ x → ap u (τBraid k l δ x)))
        (swapAt³ k l k u)
        (swapAt³ l k l u)
  swapAt-braid {zero} (_ , ())
  swapAt-braid {suc n} (zero , _) (zero , _) δ = ⊥.rec (snotz δ)
  swapAt-braid {suc n} (zero , _) (suc (suc l) , _) δ = ⊥.rec (znots (injSuc δ))
  swapAt-braid {suc zero} (zero , _) (suc zero , ()) δ u
  swapAt-braid {suc (suc n)} (zero , _) (suc zero , _) δ u =
    sym (⬡→⬡∙
      (SList-hexagon (u 2) (u 1) (u 0) (FinVec→SList (u ∘S fsuc ∘S fsuc ∘S fsuc))))
  swapAt-braid {suc n} (suc k , _) (zero , _) δ = ⊥.rec (snotz δ)
  swapAt-braid {suc n} (suc k , ϕ₁) (suc l , ϕ₂) δ u =
    □-ap (u 0 ::_) (swapAt-braid (k , ϕ₁) (l , ϕ₂) (injSuc δ) (u ∘ fsuc)) □∙₀⬭
      swapAt³-fsuc ϕ₂ ϕ₁ ϕ₂ u □∙₂⬭
      swapAt³-fsuc ϕ₁ ϕ₂ ϕ₁ u

  -- relabellings are unique

  reindex : {m : ℕ} {g h : FS.Fin m → FS.Fin m} (v : FinVec A m) (e e' : g ≡ h)
    {xs : SList A} {q : FinVec→SList (v ∘ h) ≡ xs} {r : FinVec→SList (v ∘ g) ≡ xs}
    → Triangle₀₂₂₁ (ap (λ e → FinVec→SList (v ∘ e)) e) q r
    → Triangle₀₂₂₁ (ap (λ e → FinVec→SList (v ∘ e)) e') q r
  reindex {g = g} {h} v e e' T =
    T □∙₃⬭ ap (ap (λ e → FinVec→SList (v ∘ e))) (isSetΠ (λ _ → FS.isSetFin) g h e e')

  -- words act by paths

  opaque
    permute : {n : ℕ} (σ : Sym n) (v : FinVec A (suc n))
      → FinVec→SList (σ ▹ v) ≡ FinVec→SList v
    permute {n} =
      SymElimSet.elim P (λ v → refl) (λ k {σ} f v → swapAt k (σ ▹ v) ∙ f v)
        (λ k {σ} f → funExt λ v →
          let w = σ ▹ v in
          reindex v
            (funExt λ x → ap (–> (Sym→Aut σ)) (τInvol k x))
            (ap (λ σ → –> (Sym→Aut σ)) (cancel k σ))
            (swapAt-cancel k w □∙₁□ ⬭refl₀₁₁₀ (f v) □∙₀⬭
              swapAt²-∙ k k w (f v) □∙₂⬭
              sym (lUnit (f v))))
        (λ k l ψ {σ} f → funExt λ v →
          let w = σ ▹ v in
          reindex v
            (funExt λ x → ap (–> (Sym→Aut σ)) (τComm k l ψ x))
            (ap (λ σ → –> (Sym→Aut σ)) (comm k l ψ σ))
            (swapAt-comm k l ψ w □∙₁□ ⬭refl₀₁₁₀ (f v) □∙₀⬭
              swapAt²-∙ k l w (f v) □∙₂⬭
              swapAt²-∙ l k w (f v)))
        (λ k l δ {σ} f → funExt λ v →
          let w = σ ▹ v in
          reindex v
            (funExt λ x → ap (–> (Sym→Aut σ)) (τBraid k l δ x))
            (ap (λ σ → –> (Sym→Aut σ)) (braid k l δ σ))
            (swapAt-braid k l δ w □∙₁□ ⬭refl₀₁₁₀ (f v) □∙₀⬭
              swapAt³-∙ l k l w (f v) □∙₂⬭
              swapAt³-∙ k l k w (f v)))
        (λ σ → isSetΠ λ v → is-groupoid (FinVec→SList (σ ▹ v)) (FinVec→SList v))
      where
        P : Sym n → Type ℓ
        P σ = (v : FinVec A (suc n)) → FinVec→SList (σ ▹ v) ≡ FinVec→SList v

    permute-nil : {n : ℕ} (v : FinVec A (suc n)) → permute Sn.nil v ≡ refl
    permute-nil v = refl

    private
      _ : (a b c : A) → permute {2} Sn.[ 0 ] (vec3 a b c) ≡ swap b a (c :: nil) ∙ refl
      _ = λ a b c → refl

      _ : (a b c : A)
        → permute {2} (1 Sn.:: Sn.[ 0 ]) (vec3 a b c)
        ≡ ap (b ::_) (swap c a nil) ∙ swap b a (c :: nil) ∙ refl
      _ = λ a b c → refl

    permute-· : {n : ℕ} (σ ρ : Sym n) (v : FinVec A (suc n))
      → Triangle₀₂₂₁
          (ap FinVec→SList (▹Assoc σ ρ v))
          (permute σ (ρ ▹ v) ∙ permute ρ v)
          (permute (σ ++ ρ) v)
    permute-· {n} σ ρ v =
      SymElimProp.elim T
        (reindex v refl (e Sn.nil) (lUnit (permute ρ v)))
        (λ k {σ} ih → reindex v (ap (_∘ τ k) (e σ)) (e (k Sn.:: σ))
          (apd (λ e → swapAt k (v ∘ e)) (e σ) □∙₁□ ih □∙₂⬭
            assoc (swapAt k (σ ▹ ρ ▹ v)) (permute σ (ρ ▹ v)) (permute ρ v)))
        (λ σ → isGroupoid→isPropSquare is-groupoid)
        σ
      where
        e : (σ : Sym n) → –> (Sym→Aut (σ ++ ρ)) ≡ –> (Sym→Aut ρ) ∘ –> (Sym→Aut σ)
        e σ = funExt λ x → 𝔖.◂Assoc {suc n} x σ ρ

        T : Sym n → Type ℓ
        T σ =
          Triangle₀₂₂₁
            (ap (λ e → FinVec→SList (v ∘ e)) (e σ))
            (permute σ (ρ ▹ v) ∙ permute ρ v)
            (permute (σ ++ ρ) v)

  permute𝔖 : (m : ℕ) (σ : ⟨ 𝔖 m ⟩) (w : FinVec A m) → FinVec→SList (σ ▹ w) ≡ FinVec→SList w
  permute𝔖 zero _ _ = refl
  permute𝔖 (suc n) = permute

  permute𝔖-· : (m : ℕ) (σ ρ : ⟨ 𝔖 m ⟩) (w : FinVec A m)
    → Triangle₀₂₂₁
        (ap FinVec→SList (▹Assoc σ ρ w))
        (permute𝔖 m σ (ρ ▹ w) ∙ permute𝔖 m ρ w)
        (permute𝔖 m (𝔖._·_ {m} σ ρ) w)
  permute𝔖-· zero _ _ _ = lUnit refl
  permute𝔖-· (suc n) = permute-·

  permuteCocycle : (m : ℕ) → Cocycle {m} FinVec→SList
  permuteCocycle m = cocycle (permute𝔖 m) (permute𝔖-· m)

  -- vectors up to the coxeter group as lists

  Vec//𝔖→SList : Vec//𝔖 A → SList A
  Vec//𝔖→SList (m , q) = rec is-groupoid (permuteCocycle m) q

  private
    module _ (a b c : A) where
      _ : Vec//𝔖→SList (3 , [ vec3 a b c ]) ≡ a :: b :: c :: nil
      _ = refl

  permRel-nil² : {n : ℕ} (w : FinVec A (suc n))
    → permRel {suc n} Sn.nil w ∙ᵛ[ w ] permRel {suc n} Sn.nil w ≡ permRel {suc n} Sn.nil w
  permRel-nil² {n} w =
    permRel {suc n} Sn.nil w ∙ᵛ[ w ] permRel {suc n} Sn.nil w
      ≡⟨ permRel-· {suc n} Sn.nil Sn.nil w ⟩
    (Sn.nil , sym (▹Assoc {suc n} Sn.nil Sn.nil w))
      ≡⟨ ΣPathP (refl , ap (λ e → sym (funExt λ x → ap w (e x))) (funExt λ x → sym (rUnit refl))) ⟩
    permRel {suc n} Sn.nil w
      ∎

  perm//-tt : (w : FinVec A zero) → perm// {zero} tt w ≡ refl
  perm//-tt w =
    eq//-idem {Rt = isTransFinVecRel {zero}} (permRel {zero} tt w)
      (ΣPathP (refl , isProp→isSet (λ u v → funExt λ ()) w w ((permRel {zero} tt w ∙ᵛ[ w ] permRel {zero} tt w) .snd) refl))

  perm//-nil : {n : ℕ} (w : FinVec A (suc n)) → perm// {suc n} Sn.nil w ≡ refl
  perm//-nil {n} w = eq//-idem {Rt = isTransFinVecRel {suc n}} (permRel {suc n} Sn.nil w) (permRel-nil² w)

  -- cons

  infixr 30 _∷ᵛ_

  _∷ᵛ_ : {m : ℕ} → A → FinVec A m → FinVec A (suc m)
  x ∷ᵛ v = ⊎.rec (λ _ → x) v

  private
    module _ (a b c : A) where
      _ : FinVec→SList (a ∷ᵛ b ∷ᵛ c ∷ᵛ (λ ())) ≡ a :: b :: c :: nil
      _ = refl

  ∷ᵛ-η : {m : ℕ} (v : FinVec A (suc m)) → v 0 ∷ᵛ (v ∘ fsuc) ≡ v
  ∷ᵛ-η v = ⊎-η refl refl

  ∷ᵛ-η-∷ᵛ : {m : ℕ} (x : A) (w : FinVec A m) → ∷ᵛ-η (x ∷ᵛ w) ≡ refl
  ∷ᵛ-η-∷ᵛ x w = ap funExt (⊎-ηP refl refl)

  ∷ᵛ-↑ : {m : ℕ} (x : A) (σ : ⟨ 𝔖 m ⟩) (w : FinVec A m) (y : FS.Fin (suc m))
    → (x ∷ᵛ (σ ▹ w)) y ≡ (↑𝔖 m σ ▹ x ∷ᵛ w) y
  ∷ᵛ-↑ {zero} x σ w fzero = refl
  ∷ᵛ-↑ {suc n} x σ w fzero = ap (x ∷ᵛ w) (sym (!-↑-fzero σ))
  ∷ᵛ-↑ {suc n} x σ w (fsuc y) = ap (x ∷ᵛ w) (sym (!-↑-fsuc σ y))

  ∷ᵛ-rel : {m : ℕ} (x : A) (v w : FinVec A m)
    → FinVecRel v w → FinVecRel {suc m} (x ∷ᵛ v) (x ∷ᵛ w)
  ∷ᵛ-rel {m} x v w (σ , H) .fst = ↑𝔖 m σ
  ∷ᵛ-rel {m} x v w (σ , H) .snd = ap (x ∷ᵛ_) H ∙ funExt (∷ᵛ-↑ x σ w)

  -- cons on positions

  here : {m : ℕ} (x : A) (w : FinVec A m) → x ∷ᵛ w ∋ x
  here x w = fzero , refl

  there : {m : ℕ} (x : A) (w : FinVec A m) {a : A} → w ∋ a → x ∷ᵛ w ∋ a
  there x w (z , p) = fsuc z , p

  ◂[]-here : {m : ℕ} (x : A) (v w : FinVec A m) (r : FinVecRel v w)
    → fzero ◂[ x ∷ᵛ w ] ∷ᵛ-rel x v w r ≡ here x w
  ◂[]-here {zero} x v w r = sym (move (x ∷ᵛ w) refl refl)
  ◂[]-here {suc n} x v w (σ , H) = sym (move (x ∷ᵛ w) refl (sym (!-↑-fzero σ)))

  ◂[]-there : {m : ℕ} (x : A) (v w : FinVec A m) (r : FinVecRel v w) (y : FS.Fin m)
    → fsuc y ◂[ x ∷ᵛ w ] ∷ᵛ-rel x v w r ≡ there x w (y ◂[ w ] r)
  ◂[]-there {suc n} x v w (σ , H) y = sym (move (x ∷ᵛ w) (funExt⁻ H y) (sym (!-↑-fsuc σ y)))

  ◂ᵛ[]-here : {m : ℕ} (x : A) (v w : FinVec A m) (r : FinVecRel v w)
    → here x v ◂ᵛ[ x ∷ᵛ w ] ∷ᵛ-rel x v w r ≡ here x w
  ◂ᵛ[]-here {m} x v w r =
    ap (_◃_ {suc m} {x ∷ᵛ w} refl) (◂[]-here x v w r) ∙ sym (move (x ∷ᵛ w) refl refl)

  ◂ᵛ[]-there : {m : ℕ} (x : A) (v w : FinVec A m) (r : FinVecRel v w) {a : A} (t : v ∋ a)
    → there x v t ◂ᵛ[ x ∷ᵛ w ] ∷ᵛ-rel x v w r ≡ there x w (t ◂ᵛ[ w ] r)
  ◂ᵛ[]-there {m} x v w r (z , p) = ap (_◃_ {suc m} {x ∷ᵛ w} p) (◂[]-there x v w r z)

  ∷ᵛ-rel-∙ : {m : ℕ} (x : A) (u v w : FinVec A m) (r : FinVecRel u v) (s : FinVecRel v w)
    → ∷ᵛ-rel x u w (r ∙ᵛ[ w ] s) ≡ ∷ᵛ-rel x u v r ∙ᵛ[ x ∷ᵛ w ] ∷ᵛ-rel x v w s
  ∷ᵛ-rel-∙ {m} x u v w r s =
    ◂[]-ext FS.isSetFin (x ∷ᵛ w) rs∷ (r∷ ∙ᵛ[ x ∷ᵛ w ] s∷) (↑𝔖-· m (r .fst) (s .fst)) λ
      { fzero →
          fzero ◂[ x ∷ᵛ w ] rs∷
            ≡⟨ ◂[]-here x u w (r ∙ᵛ[ w ] s) ⟩
          here x w
            ≡⟨ sym (◂ᵛ[]-here x v w s) ⟩
          here x v ◂ᵛ[ x ∷ᵛ w ] s∷
            ≡⟨ ap (_◂ᵛ[ x ∷ᵛ w ] s∷) (sym (◂[]-here x u v r)) ⟩
          (fzero ◂[ x ∷ᵛ v ] r∷) ◂ᵛ[ x ∷ᵛ w ] s∷
            ≡⟨ sym (◂[]-∙ (x ∷ᵛ u) (x ∷ᵛ v) (x ∷ᵛ w) r∷ s∷ fzero) ⟩
          fzero ◂[ x ∷ᵛ w ] (r∷ ∙ᵛ[ x ∷ᵛ w ] s∷)
            ∎
      ; (fsuc y) →
          fsuc y ◂[ x ∷ᵛ w ] rs∷
            ≡⟨ ◂[]-there x u w (r ∙ᵛ[ w ] s) y ⟩
          there x w (y ◂[ w ] (r ∙ᵛ[ w ] s))
            ≡⟨ ap (there x w) (◂[]-∙ u v w r s y) ⟩
          there x w ((y ◂[ v ] r) ◂ᵛ[ w ] s)
            ≡⟨ sym (◂ᵛ[]-there x v w s (y ◂[ v ] r)) ⟩
          there x v (y ◂[ v ] r) ◂ᵛ[ x ∷ᵛ w ] s∷
            ≡⟨ ap (_◂ᵛ[ x ∷ᵛ w ] s∷) (sym (◂[]-there x u v r y)) ⟩
          (fsuc y ◂[ x ∷ᵛ v ] r∷) ◂ᵛ[ x ∷ᵛ w ] s∷
            ≡⟨ sym (◂[]-∙ (x ∷ᵛ u) (x ∷ᵛ v) (x ∷ᵛ w) r∷ s∷ (fsuc y)) ⟩
          fsuc y ◂[ x ∷ᵛ w ] (r∷ ∙ᵛ[ x ∷ᵛ w ] s∷)
            ∎
      }
    where
      r∷ = ∷ᵛ-rel x u v r
      s∷ = ∷ᵛ-rel x v w s
      rs∷ = ∷ᵛ-rel x u w (r ∙ᵛ[ w ] s)

  eq∷// : {m : ℕ} (x : A) (v w : FinVec A m) → FinVecRel v w
    → Path (A ≀ 𝔖Action (suc m)) [ x ∷ᵛ v ] [ x ∷ᵛ w ]
  eq∷// x v w r = eq// (∷ᵛ-rel x v w r)

  -- opaque for speed
  opaque
    comp∷// : {m : ℕ} (x : A) (u v w : FinVec A m) (r : FinVecRel u v) (s : FinVecRel v w)
      → Triangle₀₁₂₀ (eq∷// x u v r) (eq∷// x v w s) (eq∷// x u w (r ∙ᵛ[ w ] s))
    comp∷// x u v w r s =
      comp// {a = x ∷ᵛ u} {x ∷ᵛ v} {x ∷ᵛ w} (∷ᵛ-rel x u v r) (∷ᵛ-rel x v w s) ▷
        ap eq// (sym (∷ᵛ-rel-∙ x u v w r s))

  infixr 30 _∷//_

  _∷//_ : {m : ℕ} → A → A ≀ 𝔖Action m → A ≀ 𝔖Action (suc m)
  _∷//_ {m} x =
    GQ.rec (isTransFinVecRel {m})
      squash//
      (λ v → [ x ∷ᵛ v ])
      (λ {v} {w} → eq∷// x v w)
      (λ {u} {v} {w} → comp∷// x u v w)

  ∷ᵛ²-rel : {m : ℕ} (x y : A) (v w : FinVec A m)
    → FinVecRel v w → FinVecRel {suc (suc m)} (x ∷ᵛ y ∷ᵛ v) (x ∷ᵛ y ∷ᵛ w)
  ∷ᵛ²-rel x y v w r = ∷ᵛ-rel x (y ∷ᵛ v) (y ∷ᵛ w) (∷ᵛ-rel y v w r)

