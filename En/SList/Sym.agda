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

  -- a walk under a cons
  under : {m : ℕ} (x : A) {v w : FinVec A m} {r : FinVecRel v w} {a : A} {t : v ∋ a} {t' : w ∋ a}
    → Walk w t r t' → there x v t ◂ᵛ[ x ∷ᵛ w ] ∷ᵛ-rel x v w r ≡ there x w t'
  under x {v} {w} {r} {t = t} W = ◂ᵛ[]-there x v w r t ∙ ap (there x w) (W .path)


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

  -- defined by pattern matching because it's faster than GQ.rec

  _∷//_ : {m : ℕ} → A → A ≀ 𝔖Action m → A ≀ 𝔖Action (suc m)
  x ∷// [ v ] = [ x ∷ᵛ v ]
  x ∷// eq// {a = v} {w} r i = eq∷// x v w r i
  x ∷// comp// {a = u} {v} {w} r s j i = comp∷// x u v w r s j i
  x ∷// squash// q q' p p' S S' i j k =
    squash// (x ∷// q) (x ∷// q') (ap (x ∷//_) p) (ap (x ∷//_) p') (ap (ap (x ∷//_)) S) (ap (ap (x ∷//_)) S') i j k

  ∷ᵛ²-rel : {m : ℕ} (x y : A) (v w : FinVec A m)
    → FinVecRel v w → FinVecRel {suc (suc m)} (x ∷ᵛ y ∷ᵛ v) (x ∷ᵛ y ∷ᵛ w)
  ∷ᵛ²-rel x y v w r = ∷ᵛ-rel x (y ∷ᵛ v) (y ∷ᵛ w) (∷ᵛ-rel y v w r)

  swapRel : {m : ℕ} (x y : A) (v : FinVec A m)
    → FinVecRel {suc (suc m)} (x ∷ᵛ y ∷ᵛ v) (y ∷ᵛ x ∷ᵛ v)
  swapRel x y v .fst = Sn.[ 0 ]
  swapRel x y v .snd =
    funExt λ
      { fzero → refl
      ; (fsuc fzero) → refl
      ; (fsuc (fsuc z)) → refl
      }

  private
    module _ (a b : A) {m : ℕ} (v : FinVec A m) where
      _ : swapRel a b v .fst ≡ Sn.[ 0 ]
      _ = refl

      _ : 0 ◂[ b ∷ᵛ a ∷ᵛ v ] swapRel a b v ≡ there b (a ∷ᵛ v) (here a v)
      _ = refl

      _ : 1 ◂[ b ∷ᵛ a ∷ᵛ v ] swapRel a b v ≡ here b (a ∷ᵛ v)
      _ = refl

  -- swapping on positions

  -- exchange on first 2 positions
  swap∋ : {m : ℕ} (x y : A) (v : FinVec A m) {a : A} → x ∷ᵛ y ∷ᵛ v ∋ a → y ∷ᵛ x ∷ᵛ v ∋ a
  swap∋ x y v (fzero , p) = fsuc fzero , p
  swap∋ x y v (fsuc fzero , p) = fzero , p
  swap∋ x y v (fsuc (fsuc z) , p) = fsuc (fsuc z) , p

  swapRel-◂ᵛ[] : {m : ℕ} (x y : A) (v : FinVec A m) {a : A} (t : x ∷ᵛ y ∷ᵛ v ∋ a)
    → t ◂ᵛ[ y ∷ᵛ x ∷ᵛ v ] swapRel x y v ≡ swap∋ x y v t
  swapRel-◂ᵛ[] x y v (fzero , p) = ΣPathP (refl , sym (rUnit p))
  swapRel-◂ᵛ[] x y v (fsuc fzero , p) = ΣPathP (refl , sym (rUnit p))
  swapRel-◂ᵛ[] x y v (fsuc (fsuc z) , p) = ΣPathP (refl , sym (rUnit p))

  infixr 2 swap-step
  infix 3 swap-end

  swap-step : {m : ℕ} (x y : A) (v : FinVec A m) {w : FinVec A (suc (suc m))} {a : A} (t : x ∷ᵛ y ∷ᵛ v ∋ a)
    → {s : FinVecRel (y ∷ᵛ x ∷ᵛ v) w} {t' : w ∋ a}
    → Walk w (swap∋ x y v t) s t' → Walk w t (swapRel x y v ∙ᵛ[ w ] s) t'
  swap-step x y v t W = walk-step t (swapRel x y v) W (swapRel-◂ᵛ[] x y v t)

  swap-end : {m : ℕ} (x y : A) (v : FinVec A m) {a : A} (t : x ∷ᵛ y ∷ᵛ v ∋ a)
    → Walk (y ∷ᵛ x ∷ᵛ v) t (swapRel x y v) (swap∋ x y v t)
  swap-end x y v t = walk (swapRel-◂ᵛ[] x y v t)

  syntax swap-step x y v t W = t ⇄⟨ x ∣ y ∣ v ⟩ W
  syntax swap-end x y v t = t ⇄⟨ x ∣ y ∣ v ⟩∎

  swapRel-nat : {m : ℕ} (x y : A) (v w : FinVec A m) (r : FinVecRel v w)
    → swapRel x y v ∙ᵛ[ y ∷ᵛ x ∷ᵛ w ] ∷ᵛ²-rel y x v w r
    ≡ ∷ᵛ²-rel x y v w r ∙ᵛ[ y ∷ᵛ x ∷ᵛ w ] swapRel x y w
  swapRel-nat {m} x y v w r =
    ◂ᵛ[]-ext FS.isSetFin yxw (sxyv ∙ᵛ[ yxw ] y∷x∷r) (x∷y∷r ∙ᵛ[ yxw ] sxyw) (↑𝔖²-comm m (r .fst)) λ
      { fzero →
          walk[ yxw ]
            here x yv
              ⇄⟨ x ∣ y ∣ v ⟩
            there y xv (here x v)
              ◂⟨ y∷x∷r ∣ under y (walk[ xw ]
                    here x v
                      ◂⟨ x∷r ∣ ◂ᵛ[]-here x v w r ⟩∎
                    here x w) ⟩∎
            there y xw (here x w)
          ⋈
          walk[ yxw ]
            here x yv
              ◂⟨ x∷y∷r ∣ ◂ᵛ[]-here x yv yw y∷r ⟩
            here x yw
              ⇄⟨ x ∣ y ∣ w ⟩∎
      ; (fsuc fzero) →
          walk[ yxw ]
            there x yv (here y v)
              ⇄⟨ x ∣ y ∣ v ⟩
            here y xv
              ◂⟨ y∷x∷r ∣ ◂ᵛ[]-here y xv xw x∷r ⟩∎
            here y xw
          ⋈
          walk[ yxw ]
            there x yv (here y v)
              ◂⟨ x∷y∷r ∣ under x (walk[ yw ]
                    here y v
                      ◂⟨ y∷r ∣ ◂ᵛ[]-here y v w r ⟩∎
                    here y w) ⟩
            there x yw (here y w)
              ⇄⟨ x ∣ y ∣ w ⟩∎
      ; (fsuc (fsuc z)) →
          walk[ yxw ]
            there x yv (there y v (z , refl))
              ⇄⟨ x ∣ y ∣ v ⟩
            there y xv (there x v (z , refl))
              ◂⟨ y∷x∷r ∣ under y (walk[ xw ]
                    there x v (z , refl)
                      ◂⟨ x∷r ∣ ◂ᵛ[]-there x v w r (z , refl) ⟩∎
                    there x w ((z , refl) ◂ᵛ[ w ] r)) ⟩∎
            there y xw (there x w ((z , refl) ◂ᵛ[ w ] r))
          ⋈
          walk[ yxw ]
            there x yv (there y v (z , refl))
              ◂⟨ x∷y∷r ∣ under x (walk[ yw ]
                    there y v (z , refl)
                      ◂⟨ y∷r ∣ ◂ᵛ[]-there y v w r (z , refl) ⟩∎
                    there y w ((z , refl) ◂ᵛ[ w ] r)) ⟩
            there x yw (there y w ((z , refl) ◂ᵛ[ w ] r))
              ⇄⟨ x ∣ y ∣ w ⟩∎
      }
    where
      xv = x ∷ᵛ v
      xw = x ∷ᵛ w
      yv = y ∷ᵛ v
      yw = y ∷ᵛ w
      xyv = x ∷ᵛ y ∷ᵛ v
      xyw = x ∷ᵛ y ∷ᵛ w
      yxv = y ∷ᵛ x ∷ᵛ v
      yxw = y ∷ᵛ x ∷ᵛ w

      sxyv = swapRel x y v
      sxyw = swapRel x y w
      x∷r = ∷ᵛ-rel x v w r
      y∷r = ∷ᵛ-rel y v w r
      x∷y∷r = ∷ᵛ-rel x yv yw y∷r
      y∷x∷r = ∷ᵛ-rel y xv xw x∷r

  swapRel² : {m : ℕ} (x y : A) (v : FinVec A m)
    → swapRel y x v ∙ᵛ[ y ∷ᵛ x ∷ᵛ v ] swapRel x y v ≡ permRel {suc (suc m)} Sn.nil (y ∷ᵛ x ∷ᵛ v)
  swapRel² {m} x y v =
    ◂ᵛ[]-ext FS.isSetFin yxv (syxv ∙ᵛ[ yxv ] sxyv) idr (cancel 0 Sn.nil) λ
      { fzero →
          walk[ yxv ]
            here y xv
              ⇄⟨ y ∣ x ∣ v ⟩
            there x yv (here y v)
              ⇄⟨ x ∣ y ∣ v ⟩∎
          ⋈
          walk[ yxv ]
            here y xv
              ◂⟨ idr ∣ ◂ᵛ[]-pt yxv idr fzero ⟩∎
            here y xv
      ; (fsuc fzero) →
          walk[ yxv ]
            there y xv (here x v)
              ⇄⟨ y ∣ x ∣ v ⟩
            here x yv
              ⇄⟨ x ∣ y ∣ v ⟩∎
          ⋈
          walk[ yxv ]
            there y xv (here x v)
              ◂⟨ idr ∣ ◂ᵛ[]-pt yxv idr (fsuc fzero) ⟩∎
            there y xv (here x v)
      ; (fsuc (fsuc z)) →
          walk[ yxv ]
            there y xv (there x v (z , refl))
              ⇄⟨ y ∣ x ∣ v ⟩
            there x yv (there y v (z , refl))
              ⇄⟨ x ∣ y ∣ v ⟩∎
          ⋈
          walk[ yxv ]
            there y xv (there x v (z , refl))
              ◂⟨ idr ∣ ◂ᵛ[]-pt yxv idr (fsuc (fsuc z)) ⟩∎
            there y xv (there x v (z , refl))
      }
    where
      xv = x ∷ᵛ v
      yv = y ∷ᵛ v
      xyv = x ∷ᵛ y ∷ᵛ v
      yxv = y ∷ᵛ x ∷ᵛ v

      sxyv = swapRel x y v
      syxv = swapRel y x v
      idr = permRel {suc (suc m)} Sn.nil yxv

  swapRel-yb : {m : ℕ} (x y z : A) (v : FinVec A m)
    → swapRel x y (z ∷ᵛ v)
        ∙ᵛ[ z ∷ᵛ y ∷ᵛ x ∷ᵛ v ] ∷ᵛ-rel y (x ∷ᵛ z ∷ᵛ v) (z ∷ᵛ x ∷ᵛ v) (swapRel x z v)
        ∙ᵛ[ z ∷ᵛ y ∷ᵛ x ∷ᵛ v ] swapRel y z (x ∷ᵛ v)
    ≡ ∷ᵛ-rel x (y ∷ᵛ z ∷ᵛ v) (z ∷ᵛ y ∷ᵛ v) (swapRel y z v)
        ∙ᵛ[ z ∷ᵛ y ∷ᵛ x ∷ᵛ v ] swapRel x z (y ∷ᵛ v)
        ∙ᵛ[ z ∷ᵛ y ∷ᵛ x ∷ᵛ v ] ∷ᵛ-rel z (x ∷ᵛ y ∷ᵛ v) (y ∷ᵛ x ∷ᵛ v) (swapRel x y v)
  swapRel-yb {m} x y z v =
    ◂ᵛ[]-ext FS.isSetFin zyxv (sxyzv ∙ᵛ[ zyxv ] y∷sxzv ∙ᵛ[ zyxv ] syzxv)
      (x∷syzv ∙ᵛ[ zyxv ] sxzyv ∙ᵛ[ zyxv ] z∷sxyv)
      (sym (braid 0 1 refl Sn.nil)) λ
      { fzero →
          walk[ zyxv ]
            here x yzv
              ⇄⟨ x ∣ y ∣ zv ⟩
            there y xzv (here x zv)
              ◂⟨ y∷sxzv ∣ under y (walk[ zxv ]
                    here x zv
                      ⇄⟨ x ∣ z ∣ v ⟩∎) ⟩
            there y zxv (there z xv (here x v))
              ⇄⟨ y ∣ z ∣ xv ⟩∎
          ⋈
          walk[ zyxv ]
            here x yzv
              ◂⟨ x∷syzv ∣ ◂ᵛ[]-here x yzv zyv syzv ⟩
            here x zyv
              ⇄⟨ x ∣ z ∣ yv ⟩
            there z xyv (here x yv)
              ◂⟨ z∷sxyv ∣ under z (walk[ yxv ]
                    here x yv
                      ⇄⟨ x ∣ y ∣ v ⟩∎) ⟩∎
            there z yxv (there y xv (here x v))
      ; (fsuc fzero) →
          walk[ zyxv ]
            there x yzv (here y zv)
              ⇄⟨ x ∣ y ∣ zv ⟩
            here y xzv
              ◂⟨ y∷sxzv ∣ ◂ᵛ[]-here y xzv zxv sxzv ⟩
            here y zxv
              ⇄⟨ y ∣ z ∣ xv ⟩∎
          ⋈
          walk[ zyxv ]
            there x yzv (here y zv)
              ◂⟨ x∷syzv ∣ under x (walk[ zyv ]
                    here y zv
                      ⇄⟨ y ∣ z ∣ v ⟩∎) ⟩
            there x zyv (there z yv (here y v))
              ⇄⟨ x ∣ z ∣ yv ⟩
            there z xyv (there x yv (here y v))
              ◂⟨ z∷sxyv ∣ under z (walk[ yxv ]
                    there x yv (here y v)
                      ⇄⟨ x ∣ y ∣ v ⟩∎) ⟩∎
            there z yxv (here y xv)
      ; (fsuc (fsuc fzero)) →
          walk[ zyxv ]
            there x yzv (there y zv (here z v))
              ⇄⟨ x ∣ y ∣ zv ⟩
            there y xzv (there x zv (here z v))
              ◂⟨ y∷sxzv ∣ under y (walk[ zxv ]
                    there x zv (here z v)
                      ⇄⟨ x ∣ z ∣ v ⟩∎) ⟩
            there y zxv (here z xv)
              ⇄⟨ y ∣ z ∣ xv ⟩∎
          ⋈
          walk[ zyxv ]
            there x yzv (there y zv (here z v))
              ◂⟨ x∷syzv ∣ under x (walk[ zyv ]
                    there y zv (here z v)
                      ⇄⟨ y ∣ z ∣ v ⟩∎) ⟩
            there x zyv (here z yv)
              ⇄⟨ x ∣ z ∣ yv ⟩
            here z xyv
              ◂⟨ z∷sxyv ∣ ◂ᵛ[]-here z xyv yxv sxyv ⟩∎
            here z yxv
      ; (fsuc (fsuc (fsuc o))) →
          walk[ zyxv ]
            there x yzv (there y zv (there z v (o , refl)))
              ⇄⟨ x ∣ y ∣ zv ⟩
            there y xzv (there x zv (there z v (o , refl)))
              ◂⟨ y∷sxzv ∣ under y (walk[ zxv ]
                    there x zv (there z v (o , refl))
                      ⇄⟨ x ∣ z ∣ v ⟩∎) ⟩
            there y zxv (there z xv (there x v (o , refl)))
              ⇄⟨ y ∣ z ∣ xv ⟩∎
          ⋈
          walk[ zyxv ]
            there x yzv (there y zv (there z v (o , refl)))
              ◂⟨ x∷syzv ∣ under x (walk[ zyv ]
                    there y zv (there z v (o , refl))
                      ⇄⟨ y ∣ z ∣ v ⟩∎) ⟩
            there x zyv (there z yv (there y v (o , refl)))
              ⇄⟨ x ∣ z ∣ yv ⟩
            there z xyv (there x yv (there y v (o , refl)))
              ◂⟨ z∷sxyv ∣ under z (walk[ yxv ]
                    there x yv (there y v (o , refl))
                      ⇄⟨ x ∣ y ∣ v ⟩∎) ⟩∎
            there z yxv (there y xv (there x v (o , refl)))
      }
    where
      xv = x ∷ᵛ v
      yv = y ∷ᵛ v
      zv = z ∷ᵛ v
      xyv = x ∷ᵛ y ∷ᵛ v
      xzv = x ∷ᵛ z ∷ᵛ v
      yxv = y ∷ᵛ x ∷ᵛ v
      yzv = y ∷ᵛ z ∷ᵛ v
      zxv = z ∷ᵛ x ∷ᵛ v
      zyv = z ∷ᵛ y ∷ᵛ v
      xyzv = x ∷ᵛ y ∷ᵛ z ∷ᵛ v
      xzyv = x ∷ᵛ z ∷ᵛ y ∷ᵛ v
      yxzv = y ∷ᵛ x ∷ᵛ z ∷ᵛ v
      yzxv = y ∷ᵛ z ∷ᵛ x ∷ᵛ v
      zxyv = z ∷ᵛ x ∷ᵛ y ∷ᵛ v
      zyxv = z ∷ᵛ y ∷ᵛ x ∷ᵛ v

      sxyv = swapRel x y v
      sxzv = swapRel x z v
      syzv = swapRel y z v
      sxyzv = swapRel x y zv
      y∷sxzv = ∷ᵛ-rel y xzv zxv sxzv
      syzxv = swapRel y z xv
      x∷syzv = ∷ᵛ-rel x yzv zyv syzv
      sxzyv = swapRel x z yv
      z∷sxyv = ∷ᵛ-rel z xyv yxv sxyv

  opaque
    σ// : {m : ℕ} (x y : A) (q : A ≀ 𝔖Action m)
      → x ∷// y ∷// q ≡ y ∷// x ∷// q
    σ// {m} x y =
      GQ.elimSet (isTransFinVecRel {m})
        (λ q → squash// (x ∷// y ∷// q) (y ∷// x ∷// q))
        (λ v → eq// (swapRel x y v))
        (λ {v} {w} r → eq//-□ (swapRel-nat x y v w r))

    σ²// : {m : ℕ} (x y : A) (q : A ≀ 𝔖Action m) → σ// y x q ≡ sym (σ// x y q)
    σ²// {m} x y =
      GQ.elimProp (isTransFinVecRel {m})
        (λ q → squash//
          (y ∷// x ∷// q)
          (x ∷// y ∷// q)
          (σ// y x q) (sym (σ// x y q)))
        (λ v → eq//-inv (swapRel² x y v) (permRel-nil² (y ∷ᵛ x ∷ᵛ v)))

    yb// : {m : ℕ} (x y z : A) (q : A ≀ 𝔖Action m)
      → Hexagon
          (σ// x y (z ∷// q))
          (ap (y ∷//_) (σ// x z q))
          (σ// y z (x ∷// q))
          (ap (z ∷//_) (σ// x y q))
          (σ// x z (y ∷// q))
          (ap (x ∷//_) (σ// y z q))
    yb// {m} x y z =
      GQ.elimProp (isTransFinVecRel {m})
        (λ _ → isGroupoid→isPropHexagon squash//)
        (λ v → eq//-⬡ (swapRel-yb x y z v))

  -- vectors up to the coxeter group are a yang–baxter action

  module _ where

    open YBAct

    Vec//𝔖YBAct : YBAct A (Vec//𝔖 A)
    Vec//𝔖YBAct ._▸_ x (m , q) = suc m , x ∷// q
    Vec//𝔖YBAct .σ x y (m , q) = ap (suc (suc m) ,_) (σ// x y q)
    Vec//𝔖YBAct .σ² x y (m , q) = ap (ap (suc (suc m) ,_)) (σ²// x y q)
    Vec//𝔖YBAct .yb x y z (m , q) = ⬡-ap (suc (suc (suc m)) ,_) (yb// x y z q)
    Vec//𝔖YBAct .isGpd = isGroupoidΣ (isSet→isGroupoid isSetℕ) λ _ → squash//

  nil// : Vec//𝔖 A
  nil// = zero , [ (λ ()) ]

  private
    module V = Free Vec//𝔖YBAct
    module SL = Free (SListYBAct {A = A})

  SList→Vec//𝔖 : SList A → Vec//𝔖 A
  SList→Vec//𝔖 xs = YBAct▸*._▸*_ Vec//𝔖YBAct xs nil//

  private
    module _ (a b : A) where
      _ : SList→Vec//𝔖 (a :: b :: nil) ≡ (2 , [ a ∷ᵛ b ∷ᵛ (λ ()) ])
      _ = refl

      _ : Vec//𝔖→SList (SList→Vec//𝔖 (a :: b :: nil)) ≡ a :: b :: nil
      _ = refl

  -- vectors to lists is a YB hom

  relabel∷ : {m : ℕ} (u : FinVec A (suc m)) {a b : FS.Fin (suc m)} (q : a ≡ b)
    {g h : FS.Fin m → FS.Fin (suc m)} (H : (y : FS.Fin m) → g y ≡ h y)
    → u a :: FinVec→SList (u ∘ g) ≡ u b :: FinVec→SList (u ∘ h)
  relabel∷ u q H = ap₂ _::_ (ap u q) (FinVec→SList≡ (λ y → ap u (H y)))

  relabel∷-unique : {m : ℕ} (u : FinVec A (suc m)) {a b : FS.Fin (suc m)} (q q' : a ≡ b)
    {g h : FS.Fin m → FS.Fin (suc m)} (H H' : (y : FS.Fin m) → g y ≡ h y)
    → relabel∷ u q H ≡ relabel∷ u q' H'
  relabel∷-unique u {a} {b} q q' {g} {h} H H' =
    ap₂ (λ q H → relabel∷ u q {g} {h} H)
      (FS.isSetFin a b q q')
      (funExt λ y → FS.isSetFin (g y) (h y) (H y) (H' y))

  opaque
    unfolding permute

    permute-↑ᵘ : {n : ℕ} (σ : Sym n) (u : FinVec A (suc (suc n)))
      → Triangle₀₂₂₁
          (relabel∷ u (sym (!-↑-fzero σ)) (λ y → sym (!-↑-fsuc σ y)))
          (permute (↑ σ) u)
          (ap (u 0 ::_) (permute σ (u ∘ fsuc)))
    permute-↑ᵘ {n} σ u =
      SymElimProp.elim T
        refl
        (λ k {σ} ih →
          apd (λ (a , v) → ap (a ::_) (swapAt k v))
            (ΣPathP (ap u (sym (!-↑-fzero σ)) , funExt λ y → ap u (sym (!-↑-fsuc σ y)))) □∙₁□
            ih □∙₀⬭
            sym (ap-∙ (u 0 ::_) (swapAt k (σ ▹ (u ∘ fsuc))) (permute σ (u ∘ fsuc))) □∙₃⬭
            relabel∷-unique u
              (sym (!-↑-fzero σ)) (sym (!-↑-fzero (k Sn.:: σ)))
              (λ y → sym (!-↑-fsuc σ (τ k y))) (λ y → sym (!-↑-fsuc (k Sn.:: σ) y)))
        (λ σ → isGroupoid→isPropSquare is-groupoid)
        σ
      where
        T : Sym n → Type ℓ
        T σ =
          Triangle₀₂₂₁
            (relabel∷ u (sym (!-↑-fzero σ)) (λ y → sym (!-↑-fsuc σ y)))
            (permute (↑ σ) u)
            (ap (u 0 ::_) (permute σ (u ∘ fsuc)))

  permute-↑ : {n : ℕ} (x : A) (σ : Sym n) (w : FinVec A (suc n))
    → Triangle₀₂₂₁
        (FinVec→SList≡ (∷ᵛ-↑ {suc n} x σ w))
        (permute (↑ σ) (x ∷ᵛ w))
        (ap (x ::_) (permute σ w))
  permute-↑ x σ w = permute-↑ᵘ σ (x ∷ᵛ w)

  permute𝔖-↑ : (m : ℕ) (x : A) (σ : ⟨ 𝔖 m ⟩) (w : FinVec A m)
    → Triangle₀₂₂₁
        (FinVec→SList≡ (∷ᵛ-↑ {m} x σ w))
        (permute𝔖 (suc m) (↑𝔖 m σ) (x ∷ᵛ w))
        (ap (x ::_) (permute𝔖 m σ w))
  permute𝔖-↑ zero x σ w = sym (permute-nil (x ∷ᵛ w))
  permute𝔖-↑ (suc n) = permute-↑

  Vec//𝔖→SList-∷// : {m : ℕ} (x : A) (q : A ≀ 𝔖Action m)
    → Vec//𝔖→SList (suc m , x ∷// q) ≡ x :: Vec//𝔖→SList (m , q)
  Vec//𝔖→SList-∷// {m} x =
    hom≡ {m} is-groupoid (λ _ → refl)
      (λ σ w → ⬭→⬭₀₀₁₁ $
        ap (x ::_) (refl ∙ permute𝔖 m σ w)
          ≡⟨ ap (ap (x ::_)) (sym (lUnit (permute𝔖 m σ w))) ⟩
        ap (x ::_) (permute𝔖 m σ w)
          ≡⟨ sym (Triangle₀₂₂₁→compPath (permute𝔖-↑ m x σ w)) ⟩
        FinVec→SList≡ (∷ᵛ-↑ x σ w) ∙ permute𝔖 (suc m) (↑𝔖 m σ) (x ∷ᵛ w)
          ≡⟨ ap (λ e → ap FinVec→SList e ∙ permute𝔖 (suc m) (↑𝔖 m σ) (x ∷ᵛ w)) (lUnit (funExt (∷ᵛ-↑ x σ w))) ⟩
        ap FinVec→SList (ap (x ∷ᵛ_) refl ∙ funExt (∷ᵛ-↑ x σ w)) ∙ permute𝔖 (suc m) (↑𝔖 m σ) (x ∷ᵛ w)
          ∎)

  opaque
    unfolding σ// permute

    swapRelPath : {m : ℕ} (x y : A) (v : FinVec A m)
      → ap Vec//𝔖→SList (ap (suc (suc m) ,_) (σ// x y [ v ])) ≡ swap x y (FinVec→SList v)
    swapRelPath x y v =
      refl ∙ swap x y (FinVec→SList v) ∙ refl
        ≡⟨ sym (lUnit (swap x y (FinVec→SList v) ∙ refl)) ⟩
      swap x y (FinVec→SList v) ∙ refl
        ≡⟨ sym (rUnit (swap x y (FinVec→SList v))) ⟩
      swap x y (FinVec→SList v)
        ∎

    Vec//𝔖→SList-σ// : {m : ℕ} (x y : A) (q : A ≀ 𝔖Action m)
      → Hexagon
          (Vec//𝔖→SList-∷// x (y ∷// q))
          (ap (x ::_) (Vec//𝔖→SList-∷// y q))
          (swap x y (Vec//𝔖→SList (m , q)))
          (ap (y ::_) (Vec//𝔖→SList-∷// x q))
          (Vec//𝔖→SList-∷// y (x ∷// q))
          (ap Vec//𝔖→SList (ap (suc (suc m) ,_) (σ// x y q)))
    Vec//𝔖→SList-σ// {m} x y =
      GQ.elimProp (isTransFinVecRel {m})
        (λ q → isGroupoid→isPropHexagon is-groupoid)
        (λ v →
          ⬡≡ refl refl refl refl refl (sym (swapRelPath x y v))
            (⬡refl (swap x y (FinVec→SList v))))

  -- split for faster typechecking
  Vec//𝔖→SList-▸ : (x : A) (w : Vec//𝔖 A)
    → Vec//𝔖→SList (YBAct._▸_ Vec//𝔖YBAct x w) ≡ x :: Vec//𝔖→SList w
  Vec//𝔖→SList-▸ x (m , q) = Vec//𝔖→SList-∷// x q

  Vec//𝔖→SListHom : YBActHom Vec//𝔖YBAct SListYBAct Vec//𝔖→SList
  Vec//𝔖→SListHom .-▸ = Vec//𝔖→SList-▸
  Vec//𝔖→SListHom .-σ x y (m , q) = Vec//𝔖→SList-σ// {m} x y q

  SList→Vec//𝔖→SList : (xs : SList A) → Vec//𝔖→SList (SList→Vec//𝔖 xs) ≡ xs
  SList→Vec//𝔖→SList =
    funExt⁻ $ ap fst $
      SL.♭-path
        {g = Vec//𝔖→SList ∘ SList→Vec//𝔖 , compYBActHom (V.▸*-hom nil//) Vec//𝔖→SListHom}
        {h = idfun (SList A) , idYBActHom SListYBAct}
        (funExt λ _ → refl)

  -- vectors to lists to vectors

  private
    module 𝕍 = YBAct Vec//𝔖YBAct

  -- roundtrip map for every m
  -- show it fixes points, cons, swap so it's the identity

  round : (m : ℕ) → A ≀ 𝔖Action m → Vec//𝔖 A
  round m q = SList→Vec//𝔖 (Vec//𝔖→SList (m , q))

  private
    module _ (a b c : A) where
      _ : round 0 [ (λ ()) ] ≡ nil//
      _ = refl

      _ : round 2 [ a ∷ᵛ b ∷ᵛ (λ ()) ] ≡ (2 , [ a ∷ᵛ b ∷ᵛ (λ ()) ])
      _ = refl

      _ : round 3 [ a ∷ᵛ b ∷ᵛ c ∷ᵛ (λ ()) ] ≡ (3 , [ a ∷ᵛ b ∷ᵛ c ∷ᵛ (λ ()) ])
      _ = refl

      _ : round 3 [ vec3 a b c ] ≡ (3 , [ a ∷ᵛ b ∷ᵛ c ∷ᵛ (λ ()) ])
      _ = refl

  round-pt : {m : ℕ} (v : FinVec A m) → round m [ v ] ≡ (m , [ v ])
  round-pt {zero} v = ap (λ u → zero , [ u ]) (funExt λ ())
  round-pt {suc m} v = ap (v 0 𝕍.▸_) (round-pt (v ∘ fsuc)) ∙ ap (λ u → suc m , [ u ]) (∷ᵛ-η v)

  round-pt-∷ᵛ : {m : ℕ} (x : A) (w : FinVec A m) → round-pt (x ∷ᵛ w) ≡ ap (x 𝕍.▸_) (round-pt w)
  round-pt-∷ᵛ {m} x w =
    ap (x 𝕍.▸_) (round-pt w) ∙ ap (λ u → suc m , [ u ]) (∷ᵛ-η (x ∷ᵛ w))
      ≡⟨ ap (λ e → ap (x 𝕍.▸_) (round-pt w) ∙ ap (λ u → suc m , [ u ]) e) (∷ᵛ-η-∷ᵛ x w) ⟩
    ap (x 𝕍.▸_) (round-pt w) ∙ refl
      ≡⟨ sym (rUnit (ap (x 𝕍.▸_) (round-pt w))) ⟩
    ap (x 𝕍.▸_) (round-pt w)
      ∎

  round-∷// : {m : ℕ} (x : A) {v w : FinVec A m} (p : Path (A ≀ 𝔖Action m) [ v ] [ w ])
    → ap (round (suc m)) (ap (x ∷//_) p) ≡ ap (x 𝕍.▸_) (ap (round m) p)
  round-∷// x p = homotopyNaturalSq (λ q → ap SList→Vec//𝔖 (Vec//𝔖→SList-∷// x q)) p

  ∷//-eq// : {m : ℕ} (x : A) (v w : FinVec A m) (r : FinVecRel v w)
    → ap (x ∷//_) (eq// r) ≡ eq// (∷ᵛ-rel x v w r)
  ∷//-eq// x v w r = refl

  opaque
    unfolding σ//

    σ//-[] : {m : ℕ} (x y : A) (v : FinVec A m) → σ// x y [ v ] ≡ eq// (swapRel x y v)
    σ//-[] x y v = refl

  -- f fixes the point
  module _ (f : (m : ℕ) → A ≀ 𝔖Action m → Vec//𝔖 A)
    (pt : {m : ℕ} (v : FinVec A m) → f m [ v ] ≡ (m , [ v ])) where

    Fixes : {m : ℕ} (v w : FinVec A m) → FinVecRel v w → Type ℓ
    Fixes {m} v w r = Square (pt v) (pt w) (ap (f m) (eq// r)) (ap (m ,_) (eq// r))

  round-swap : {m : ℕ} (x y : A) (v : FinVec A m)
    → Fixes round round-pt (x ∷ᵛ y ∷ᵛ v) (y ∷ᵛ x ∷ᵛ v) (swapRel x y v)
  round-swap {m} x y v =
    homotopyNaturalSq (𝕍.σ x y) (round-pt v) □∙₀⬭
      sym (round-pt-∷ᵛ x (y ∷ᵛ v) ∙ ap (ap (x 𝕍.▸_)) (round-pt-∷ᵛ y v)) □∙₂⬭
      sym (round-pt-∷ᵛ y (x ∷ᵛ v) ∙ ap (ap (y 𝕍.▸_)) (round-pt-∷ᵛ x v)) □∙₃⬭
      (ap (ap SList→Vec//𝔖) (sym (swapRelPath x y v)) ∙ ap (ap (round (suc (suc m)))) (σ//-[] x y v)) □∙₁⬭
      ap (ap (suc (suc m) ,_)) (σ//-[] x y v)

  round-cons : {m : ℕ} (x : A) (v w : FinVec A m) (r : FinVecRel v w)
    → Fixes round round-pt v w r → Fixes round round-pt (x ∷ᵛ v) (x ∷ᵛ w) (∷ᵛ-rel x v w r)
  round-cons {m} x v w r S =
    □-ap (x 𝕍.▸_) S □∙₀⬭
      sym (round-pt-∷ᵛ x v) □∙₂⬭
      sym (round-pt-∷ᵛ x w) □∙₃⬭
      (sym (round-∷// x (eq// {a = v} {w} r)) ∙ ap (ap (round (suc m))) (∷//-eq// x v w r)) □∙₁⬭
      ap (ap (suc m ,_)) (∷//-eq// x v w r)

  perm//-:: : {n : ℕ} (k : Fin n) (σ : Sym n) (u : FinVec A (suc n))
    → perm// {suc n} Sn.[ k ] (σ ▹ u) ∙ perm// {suc n} σ u ≡ perm// {suc n} (k Sn.:: σ) u
  perm//-:: {n} k σ u =
    ⬭₀₁₁₀→⬭ $ △₀₂₂₁→△₁₂₂₀ $
      perm//-· {suc n} Sn.[ k ] σ u □∙₃⬭
        ap (λ e → ap [_] (funExt λ x → ap u (e x)))
          (funExt λ x → FS.isSetFin (x ◂ (k Sn.:: σ)) (x ◂ (k Sn.:: σ)) (𝔖.◂Assoc {suc n} x Sn.[ k ] σ) refl)

  -- f fixes points, swaps and conses
  module _ (f : (m : ℕ) → A ≀ 𝔖Action m → Vec//𝔖 A)
    (pt : {m : ℕ} (v : FinVec A m) → f m [ v ] ≡ (m , [ v ]))
    (fixes-swap : {m : ℕ} (x y : A) (v : FinVec A m)
      → Fixes f pt (x ∷ᵛ y ∷ᵛ v) (y ∷ᵛ x ∷ᵛ v) (swapRel x y v))
    (fixes-∷ : {m : ℕ} (x : A) (v w : FinVec A m) (r : FinVecRel v w)
      → Fixes f pt v w r → Fixes f pt (x ∷ᵛ v) (x ∷ᵛ w) (∷ᵛ-rel x v w r))
    where

    fixes-≡ : (m : ℕ) (σ : ⟨ 𝔖 m ⟩) {u u' : FinVec A m} (e : u ≡ u')
      → Fixes f pt (σ ▹ u) u (permRel {m} σ u) → Fixes f pt (σ ▹ u') u' (permRel {m} σ u')
    fixes-≡ m σ e =
      □-slide $ □worm
        (homotopyNaturalSq pt (ap (σ ▹_) e))
        (□-ap (m ,_) (homotopyNaturalSq (perm// {m} σ) e))
        (homotopyNaturalSq pt e)
        (□-ap (f m) (homotopyNaturalSq (perm// {m} σ) e))

    fixes-τ : {n : ℕ} (k : Fin n) (u : FinVec A (suc n)) → Fixes f pt (Sn.[ k ] ▹ u) u (permRel {suc n} Sn.[ k ] u)
    fixes-τ {zero} (_ , ())
    fixes-τ {suc n} (zero , ϕ) u =
      fixes-≡ (suc (suc n)) Sn.[ 0 ]
        (ap (u 0 ∷ᵛ_) (∷ᵛ-η (u ∘ fsuc)) ∙ ∷ᵛ-η u)
        (hom≡-perm {suc (suc n)} {f = f (suc (suc n))} {f' = suc (suc n) ,_} pt
          {x = u 1 ∷ᵛ u 0 ∷ᵛ (u ∘S fsuc ∘S fsuc)}
          {y = u 0 ∷ᵛ u 1 ∷ᵛ (u ∘S fsuc ∘S fsuc)}
          Sn.[ 0 ]
          (swapRel (u 1) (u 0) (u ∘S fsuc ∘S fsuc) .snd)
          (fixes-swap (u 1) (u 0) (u ∘S fsuc ∘S fsuc)))
    fixes-τ {suc n} (suc k , ϕ) u =
      fixes-≡ (suc (suc n)) Sn.[ suc k , ϕ ]
        (∷ᵛ-η u)
        (hom≡-perm {suc (suc n)} {f = f (suc (suc n))} {f' = suc (suc n) ,_} pt
          {x = u 0 ∷ᵛ (Sn.[ k , ϕ ] ▹ (u ∘ fsuc))}
          {y = u 0 ∷ᵛ (u ∘ fsuc)}
          Sn.[ suc k , ϕ ]
          (∷ᵛ-rel (u 0) (Sn.[ k , ϕ ] ▹ (u ∘ fsuc)) (u ∘ fsuc) (permRel {suc n} Sn.[ k , ϕ ] (u ∘ fsuc)) .snd)
          (fixes-∷ (u 0) (Sn.[ k , ϕ ] ▹ (u ∘ fsuc)) (u ∘ fsuc)
            (permRel {suc n} Sn.[ k , ϕ ] (u ∘ fsuc))
            (fixes-τ (k , ϕ) (u ∘ fsuc))))

    fixes-perm : {n : ℕ} (σ : Sym n) (u : FinVec A (suc n)) → Fixes f pt (σ ▹ u) u (permRel {suc n} σ u)
    fixes-perm {n} =
      SymElimProp.elim (λ σ → (u : FinVec A (suc n)) → Fixes f pt (σ ▹ u) u (permRel {suc n} σ u))
        (λ u →
          ⬭refl₀₁₁₀ (pt u) □∙₃⬭
            ap (ap (f (suc n))) (sym (perm//-nil u)) □∙₁⬭
            ap (ap (suc n ,_)) (sym (perm//-nil u)))
        (λ k {σ} ih u →
          fixes-τ k (σ ▹ u) □∙₂□
            ih u □∙₃⬭
            split (f (suc n)) k σ u □∙₁⬭
            split (suc n ,_) k σ u)
        (λ σ → isPropΠ λ u → isGroupoid→isPropSquare 𝕍.isGpd)
      where
        split : (h : A ≀ 𝔖Action (suc n) → Vec//𝔖 A) (k : Fin n) (σ : Sym n) (u : FinVec A (suc n))
          → ap h (perm// {suc n} Sn.[ k ] (σ ▹ u)) ∙ ap h (perm// {suc n} σ u) ≡ ap h (perm// {suc n} (k Sn.:: σ) u)
        split h k σ u =
          sym (ap-∙ h (perm// {suc n} Sn.[ k ] (σ ▹ u)) (perm// {suc n} σ u)) ∙ ap (ap h) (perm//-:: k σ u)

    fixes-perm𝔖 : (m : ℕ) (σ : ⟨ 𝔖 m ⟩) (w : FinVec A m) → Fixes f pt (σ ▹ w) w (permRel {m} σ w)
    fixes-perm𝔖 zero σ w =
      ⬭refl₀₁₁₀ (pt w) □∙₃⬭
        ap (ap (f zero)) (sym (perm//-tt w)) □∙₁⬭
        ap (ap (zero ,_)) (sym (perm//-tt w))
    fixes-perm𝔖 (suc n) = fixes-perm

    fixes : (m : ℕ) (q : A ≀ 𝔖Action m) → f m q ≡ (m , q)
    fixes m = hom≡ {m} 𝕍.isGpd {f = f m} {f' = m ,_} pt (fixes-perm𝔖 m)

  Vec//𝔖→SList→Vec//𝔖 : (x : Vec//𝔖 A) → SList→Vec//𝔖 (Vec//𝔖→SList x) ≡ x
  Vec//𝔖→SList→Vec//𝔖 (m , q) = fixes round round-pt round-swap round-cons m q

  private
    module _ (a b : A) where
      _ : Vec//𝔖→SList→Vec//𝔖 (2 , [ a ∷ᵛ b ∷ᵛ (λ ()) ]) ≡ round-pt (a ∷ᵛ b ∷ᵛ (λ ()))
      _ = refl

  SList≃Vec//𝔖 : SList A ≃ Vec//𝔖 A
  SList≃Vec//𝔖 =
    isoToEquiv (iso SList→Vec//𝔖 Vec//𝔖→SList Vec//𝔖→SList→Vec//𝔖 SList→Vec//𝔖→SList)
