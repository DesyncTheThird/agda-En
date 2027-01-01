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

  ∷ᵛ-η : {m : ℕ} (v : FinVec A (suc m)) → v 0 ∷ᵛ (v ∘ fsuc) ≡ v
  ∷ᵛ-η v = ⊎-η refl refl

  ∷ᵛ-↑ : {m : ℕ} (x : A) (σ : ⟨ 𝔖 m ⟩) (w : FinVec A m) (y : FS.Fin (suc m))
    → (x ∷ᵛ (σ ▹ w)) y ≡ (↑𝔖 m σ ▹ x ∷ᵛ w) y
  ∷ᵛ-↑ {zero} x σ w fzero = refl
  ∷ᵛ-↑ {suc n} x σ w fzero = ap (x ∷ᵛ w) (sym (!-↑-fzero σ))
  ∷ᵛ-↑ {suc n} x σ w (fsuc y) = ap (x ∷ᵛ w) (sym (!-↑-fsuc σ y))

  ∷ᵛ-rel : {m : ℕ} (x : A) (v w : FinVec A m)
    → FinVecRel v w → FinVecRel {suc m} (x ∷ᵛ v) (x ∷ᵛ w)
  ∷ᵛ-rel {m} x v w (σ , H) .fst = ↑𝔖 m σ
  ∷ᵛ-rel {m} x v w (σ , H) .snd = ap (x ∷ᵛ_) H ∙ funExt (∷ᵛ-↑ x σ w)

  ∷ᵛ-rel-∙ : {m : ℕ} (x : A) (u v w : FinVec A m)
    (r : FinVecRel u v) (s : FinVecRel v w)
    → ∷ᵛ-rel x u w (r ∙ᵛ[ w ] s) ≡ ∷ᵛ-rel x u v r ∙ᵛ[ x ∷ᵛ w ] ∷ᵛ-rel x v w s
  ∷ᵛ-rel-∙ x u v w r s = {!!}

  -- infixr 30 _∷//_

  -- _∷//_ : {m : ℕ} → A → A ≀ 𝔖Action m → A ≀ 𝔖Action (suc m)
  -- _∷//_ {m} x =
  --   GQ.rec (isTransFinVecRel {m})
  --     squash//
  --     (λ v → [ x ∷ᵛ v ])
  --     (λ {v} {w} r → eq// (∷ᵛ-rel x v w r))
  --     (λ {u} {v} {w} r s →
  --       comp// {a = x ∷ᵛ u} {x ∷ᵛ v} {x ∷ᵛ w} (∷ᵛ-rel x u v r) (∷ᵛ-rel x v w s) ▷
  --         ap eq// (sym (∷ᵛ-rel-∙ x u v w r s)))

  -- -- cells at a fixed length

  -- swapRel : {m : ℕ} (x y : A) (v : FinVec A m)
  --   → FinVecRel {suc (suc m)} (x ∷ᵛ y ∷ᵛ v) (y ∷ᵛ x ∷ᵛ v)
  -- swapRel x y v .fst = Sn.[ 0 ]
  -- swapRel x y v .snd fzero = refl
  -- swapRel x y v .snd (fsuc fzero) = refl
  -- swapRel x y v .snd (fsuc (fsuc z)) = refl

  -- opaque
  --   σ// : {m : ℕ} (x y : A) (q : A ≀ 𝔖Action m)
  --     → x ∷// y ∷// q ≡ y ∷// x ∷// q
  --   σ// {m} x y =
  --     GQ.elimSet (isTransFinVecRel {m})
  --       (λ q → squash// (x ∷// y ∷// q) (y ∷// x ∷// q))
  --       (λ v → eq// (swapRel x y v))
  --       (λ r → sorry)

  --   σ²// : {m : ℕ} (x y : A) (q : A ≀ 𝔖Action m) → σ// y x q ≡ sym (σ// x y q)
  --   σ²// {m} x y =
  --     GQ.elimProp (isTransFinVecRel {m})
  --       (λ q → squash//
  --         (y ∷// x ∷// q)
  --         (x ∷// y ∷// q)
  --         (σ// y x q) (sym (σ// x y q)))
  --       (λ v → sorry)

  --   yb// : {m : ℕ} (x y z : A) (q : A ≀ 𝔖Action m)
  --     → Hexagon
  --         (σ// x y (z ∷// q))
  --         (ap (y ∷//_) (σ// x z q))
  --         (σ// y z (x ∷// q))
  --         (ap (z ∷//_) (σ// x y q))
  --         (σ// x z (y ∷// q))
  --         (ap (x ∷//_) (σ// y z q))
  --   yb// {m} x y z =
  --     GQ.elimProp (isTransFinVecRel {m})
  --       (λ _ → isGroupoid→isPropHexagon squash//)
  --       (λ v → sorry)

  -- -- vectors up to the coxeter group are a yang–baxter action

  -- Vec//𝔖YBAct : YBAct A (Vec//𝔖 A)
  -- Vec//𝔖YBAct .YBAct._▸_ x (m , q) = suc m , x ∷// q
  -- Vec//𝔖YBAct .YBAct.σ x y (m , q) = ap (suc (suc m) ,_) (σ// x y q)
  -- Vec//𝔖YBAct .YBAct.σ² x y (m , q) = ap (ap (suc (suc m) ,_)) (σ²// x y q)
  -- Vec//𝔖YBAct .YBAct.yb x y z (m , q) = ⬡-ap (suc (suc (suc m)) ,_) (yb// x y z q)
  -- Vec//𝔖YBAct .YBAct.isGpd = isGroupoidΣ (isSet→isGroupoid isSetℕ) λ _ → squash//

  -- nil// : Vec//𝔖 A
  -- nil// = zero , [ (λ ()) ]

  -- private
  --   module V = Free Vec//𝔖YBAct
  --   module SL = Free (SListYBAct {A = A})

  -- SList→Vec//𝔖 : SList A → Vec//𝔖 A
  -- SList→Vec//𝔖 xs = YBAct▸*._▸*_ Vec//𝔖YBAct xs nil//

  -- -- vectors to lists is a hom

  -- permute-↑ : {n : ℕ} (x : A) (σ : Sym n) (w : FinVec A (suc n))
  --   → Triangle₀₁₂₀
  --       (ap (x ::_) (permute σ w))
  --       (FinVec→SList≡ (∷ᵛ-↑ {suc n} x σ w))
  --       (permute (↑𝔖 (suc n) σ) (x ∷ᵛ w))
  -- permute-↑ x σ w = sorry

  -- Vec//𝔖→SListHom : YBActHom Vec//𝔖YBAct SListYBAct Vec//𝔖→SList
  -- Vec//𝔖→SListHom .-▸ x (m , q) =
  --   GQ.elimSet (isTransFinVecRel {m})
  --     {B = λ q → Vec//𝔖→SList (suc m , x ∷// q) ≡ x :: Vec//𝔖→SList (m , q)}
  --     (λ q → is-groupoid (Vec//𝔖→SList (suc m , x ∷// q)) (x :: Vec//𝔖→SList (m , q)))
  --     (λ v → refl)
  --     (λ r → sorry)
  --     q
  -- Vec//𝔖→SListHom .-σ x y (m , q) = sorry

  -- SList→Vec//𝔖→SList : (xs : SList A) → Vec//𝔖→SList (SList→Vec//𝔖 xs) ≡ xs
  -- SList→Vec//𝔖→SList xs i =
  --   SL.♭-path
  --     {g = Vec//𝔖→SList ∘ SList→Vec//𝔖 , compYBActHom (V.▸*-hom nil//) Vec//𝔖→SListHom}
  --     {h = idfun (SList A) , idYBActHom SListYBAct}
  --     (λ _ _ → nil) i .fst xs

  -- -- homs out of vectors are determined at nil

  -- module _ {ℓ'} {C : Type ℓ'} {C* : YBAct A C} {f g : Vec//𝔖 A → C}
  --   (f* : YBActHom Vec//𝔖YBAct C* f) (g* : YBActHom Vec//𝔖YBAct C* g) (fg : f nil// ≡ g nil//) where

  --   private
  --     module C = YBAct C*

  --   agree : {m : ℕ} (v : FinVec A m) → f (m , [ v ]) ≡ g (m , [ v ])
  --   agree {zero} v = sorry
  --   agree {suc m} v = sorry

  --   agree-τ : {n : ℕ} (k : Fin n) (u : FinVec A (suc n))
  --     → Square (agree (u ∘ τ k)) (agree u)
  --         (λ i → f (suc n , perm// {suc n} Sn.[ k ] u i))
  --         (λ i → g (suc n , perm// {suc n} Sn.[ k ] u i))
  --   agree-τ k u = sorry

  --   agree-perm : {n : ℕ} (σ : Sym n) (u : FinVec A (suc n))
  --     → Square (agree (σ ▹ u)) (agree u)
  --         (λ i → f (suc n , perm// {suc n} σ u i))
  --         (λ i → g (suc n , perm// {suc n} σ u i))
  --   agree-perm σ u = sorry

  --   agree-rel : (m : ℕ) {v w : FinVec A m} (r : FinVecRel v w)
  --     → Square (agree v) (agree w) (λ i → f (m , eq// r i)) (λ i → g (m , eq// r i))
  --   agree-rel m r = sorry

  --   Vec//𝔖-hom≡ : (x : Vec//𝔖 A) → f x ≡ g x
  --   Vec//𝔖-hom≡ (m , q) =
  --     GQ.elimSet (isTransFinVecRel {m})
  --       {B = λ q → f (m , q) ≡ g (m , q)}
  --       (λ q → C.isGpd (f (m , q)) (g (m , q)))
  --       agree
  --       (agree-rel m)
  --       q

  -- Vec//𝔖→SList→Vec//𝔖 : (x : Vec//𝔖 A) → SList→Vec//𝔖 (Vec//𝔖→SList x) ≡ x
  -- Vec//𝔖→SList→Vec//𝔖 =
  --   Vec//𝔖-hom≡ (compYBActHom Vec//𝔖→SListHom (V.▸*-hom nil//)) (idYBActHom Vec//𝔖YBAct) refl

  -- SList≃Vec//𝔖 : SList A ≃ Vec//𝔖 A
  -- SList≃Vec//𝔖 =
  --   isoToEquiv (iso SList→Vec//𝔖 Vec//𝔖→SList Vec//𝔖→SList→Vec//𝔖 SList→Vec//𝔖→SList)
