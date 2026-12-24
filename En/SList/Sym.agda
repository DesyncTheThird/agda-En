module En.SList.Sym where

open import En.Prelude hiding ( _·_ )
open FN hiding ( fzero ; fsuc )
open FS using ( fzero ; fsuc )
import Cubical.Data.Sum as ⊎
import Cubical.Data.Empty as ⊥
open import Cubical.HITs.GroupoidQuotients as GQ using ( _//_ ; [_] ; squash// )
open import Cubical.Algebra.Group.Base using ( GroupStr )
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using ( module GroupTheory )
open import En.SList.Base
open import En.SList.1Cells using ( swap-nat )
open import En.YB.Base
open import En.YB.Hom
open import En.Sn.Base hiding ( nil ; _::_ ; [_] )
open import En.Sn.Properties
open import En.Sn.Presentation using ( ↑Hom ; fzero-comm-↑↑ )
open import En.Sn.Permutation
open import En.GroupAction.Base
open import En.GroupAction.Properties
open import En.GroupoidQuotients.Properties

-- vectors up to the coxeter groups acting on positions

Vec//𝔖 : Type ℓ → Type ℓ
Vec//𝔖 A = Σ[ m ∈ ℕ ] A ≀ 𝔖Action m

-- shifting positions past a new first position

↑𝔖 : (m : ℕ) → GroupHom (𝔖 m) (𝔖 (suc m))
↑𝔖 zero = (λ _ → Sym.nil) , makeIsGroupHom λ _ _ → refl
↑𝔖 (suc n) = ↑Hom

mul⟨_⟩ : (m : ℕ) → ⟨ 𝔖 m ⟩ → ⟨ 𝔖 m ⟩ → ⟨ 𝔖 m ⟩
mul⟨ m ⟩ = GroupStr._·_ (𝔖 m .snd)

inv⟨_⟩ : (m : ℕ) → ⟨ 𝔖 m ⟩ → ⟨ 𝔖 m ⟩
inv⟨ m ⟩ = GroupStr.inv (𝔖 m .snd)

π : (m : ℕ) → ⟨ 𝔖 m ⟩ → FS.Fin m → FS.Fin m
π m g = –> (𝔖→AutHom m .fst g)

liftPos : {m : ℕ} → (FS.Fin m → FS.Fin m) → FS.Fin (suc m) → FS.Fin (suc m)
liftPos g = ⊎.rec (λ _ → fzero) (λ k → fsuc (g k))

π-↑ : (m : ℕ) (g : ⟨ 𝔖 m ⟩) (j : FS.Fin (suc m)) → π (suc m) (↑𝔖 m .fst g) j ≡ liftPos (π m g) j
π-↑ zero g fzero = refl
π-↑ zero g (fsuc ())
π-↑ (suc n) σ fzero = Sym→Aut-↑-inl σ
π-↑ (suc n) σ (fsuc k) = Sym→Aut-↑-inr σ k

π⁻¹ : (m : ℕ) → ⟨ 𝔖 m ⟩ → FS.Fin m → FS.Fin m
π⁻¹ m g = π m (inv⟨ m ⟩ g)

π⁻¹-↑ : (m : ℕ) (g : ⟨ 𝔖 m ⟩) (j : FS.Fin (suc m)) → π⁻¹ (suc m) (↑𝔖 m .fst g) j ≡ liftPos (π⁻¹ m g) j
π⁻¹-↑ m g j = (λ i → π (suc m) (IsGroupHom.presinv (↑𝔖 m .snd) g (~ i)) j) ∙ π-↑ m (inv⟨ m ⟩ g) j

liftPos≡ : {m : ℕ} {f f' : FS.Fin m → FS.Fin m}
  → ((k : FS.Fin m) → f k ≡ f' k) → (j : FS.Fin (suc m)) → liftPos f j ≡ liftPos f' j
liftPos≡ H fzero = refl
liftPos≡ H (fsuc k) = ap fsuc (H k)

-- shifting twice, and the first generator

↑↑𝔖 : (m : ℕ) → GroupHom (𝔖 m) (𝔖 (suc (suc m)))
↑↑𝔖 m = compGroupHom (↑𝔖 m) (↑𝔖 (suc m))

s₀ : {m : ℕ} → ⟨ 𝔖 (suc (suc m)) ⟩
s₀ = (0 , tt) Sym.:: Sym.nil

↑↑-comm : (m : ℕ) (g : ⟨ 𝔖 m ⟩) → mul⟨ suc (suc m) ⟩ (↑↑𝔖 m .fst g) s₀ ≡ mul⟨ suc (suc m) ⟩ s₀ (↑↑𝔖 m .fst g)
↑↑-comm zero g = refl
↑↑-comm (suc n) σ = fzero-comm-↑↑ σ

module _ {A : Type ℓ} where

  -- vectors as lists

  FinVec→SList : {n : ℕ} → (FS.Fin n → A) → SList A
  FinVec→SList {zero} v = nil
  FinVec→SList {suc n} v = v fzero :: FinVec→SList (v ∘ fsuc)

  -- relabelling positions

  relabel : {m : ℕ} {g h : FS.Fin m → FS.Fin m} (v : FS.Fin m → A) → g ≡ h → FinVec→SList (v ∘ g) ≡ FinVec→SList (v ∘ h)
  relabel v = ap (λ g → FinVec→SList (v ∘ g))

  relabel-uniq : {m : ℕ} {g h : FS.Fin m → FS.Fin m} (v : FS.Fin m → A) (e e' : g ≡ h) → relabel v e ≡ relabel v e'
  relabel-uniq v e e' = ap (relabel v) (isSetΠ (λ _ → FS.isSetFin) _ _ e e')

  -- generators act by swaps

  swapAt : {n : ℕ} (k : Fin n) (u : FS.Fin (suc n) → A) → FinVec→SList u ≡ FinVec→SList (u ∘ τ {n} k)
  swapAt {zero} (_ , ())
  swapAt {suc n} (zero , _) u = swap (u fzero) (u (fsuc fzero)) (FinVec→SList (u ∘S fsuc ∘S fsuc))
  swapAt {suc n} (suc k , φ) u = ap (u fzero ::_) (swapAt {n} (k , φ) (u ∘ fsuc))

  swapAt-cancel : {n : ℕ} (k : Fin n) (u : FS.Fin (suc n) → A)
    → swapAt k u ∙ swapAt k (u ∘ τ k) ≡ sym (relabel u (funExt (τInvol k)))
  swapAt-cancel {zero} (_ , ())
  swapAt-cancel {suc n} (zero , φ) u =
    swap x y xs ∙ swap y x xs
      ≡⟨ ap (_∙ swap y x xs) (swap² x y xs) ⟩
    sym (swap y x xs) ∙ swap y x xs
      ≡⟨ lCancel (swap y x xs) ⟩
    sym (relabel u (funExt (τInvol (zero , φ))))
      ∎
    where
      x = u fzero
      y = u (fsuc fzero)
      xs = FinVec→SList (u ∘S fsuc ∘S fsuc)
  swapAt-cancel {suc n} (suc k , φ) u =
    ap (x ::_) (swapAt (k , φ) v) ∙ ap (x ::_) (swapAt (k , φ) (v ∘ τ (k , φ)))
      ≡⟨ sym (ap-∙ (x ::_) (swapAt (k , φ) v) (swapAt (k , φ) (v ∘ τ (k , φ)))) ⟩
    ap (x ::_) (swapAt (k , φ) v ∙ swapAt (k , φ) (v ∘ τ (k , φ)))
      ≡⟨ ap (ap (x ::_)) (swapAt-cancel (k , φ) v) ⟩
    sym (relabel u (funExt (τInvol (suc k , φ))))
      ∎
    where
      x = u fzero
      v = u ∘ fsuc

  swapAt-comm : {n : ℕ} (k l : Fin n) (ψ : suc (k .fst) <ᵗ l .fst) (u : FS.Fin (suc n) → A)
    → swapAt k u ∙ swapAt l (u ∘ τ k)
    ≡ (swapAt l u ∙ swapAt k (u ∘ τ l)) ∙ sym (relabel u (funExt (τComm k l ψ)))
  swapAt-comm {zero} (_ , ())
  swapAt-comm {suc n} (zero , _) (zero , _) ()
  swapAt-comm {suc n} (zero , _) (suc zero , _) ()
  swapAt-comm {suc zero} (zero , _) (suc (suc l) , ()) ψ u
  swapAt-comm {suc (suc n)} (zero , φ₁) (suc (suc l) , φ₂) ψ u =
    swap x y xs ∙ ap (λ zs → y :: x :: zs) (swapAt (l , φ₂) v)
      ≡⟨ swap-nat x y (swapAt (l , φ₂) v) ⟩
    ap (λ zs → x :: y :: zs) (swapAt (l , φ₂) v) ∙ swap x y ys
      ≡⟨ rUnit _ ⟩
    (ap (λ zs → x :: y :: zs) (swapAt (l , φ₂) v) ∙ swap x y ys) ∙ sym (relabel u (funExt c))
      ≡⟨ ap₂ _∙_ refl (ap sym (relabel-uniq u (funExt c) (funExt (τComm (zero , φ₁) (suc (suc l) , φ₂) ψ)))) ⟩
    (ap (λ zs → x :: y :: zs) (swapAt (l , φ₂) v) ∙ swap x y ys) ∙ sym (relabel u (funExt (τComm (zero , φ₁) (suc (suc l) , φ₂) ψ)))
      ∎
    where
      x = u fzero
      y = u (fsuc fzero)
      v = u ∘S fsuc ∘S fsuc
      xs = FinVec→SList v
      ys = FinVec→SList (v ∘ τ (l , φ₂))
      c : (w : FS.Fin (suc (suc (suc n)))) → τ (zero , φ₁) (τ (suc (suc l) , φ₂) w) ≡ τ (suc (suc l) , φ₂) (τ (zero , φ₁) w)
      c fzero = refl
      c (fsuc fzero) = refl
      c (fsuc (fsuc w)) = refl
  swapAt-comm {suc n} (suc k , _) (zero , _) ()
  swapAt-comm {suc n} (suc k , φ₁) (suc l , φ₂) ψ u =
    ap (x ::_) (swapAt (k , φ₁) v) ∙ ap (x ::_) (swapAt (l , φ₂) (v ∘ τ (k , φ₁)))
      ≡⟨ sym (ap-∙ (x ::_) (swapAt (k , φ₁) v) (swapAt (l , φ₂) (v ∘ τ (k , φ₁)))) ⟩
    ap (x ::_) (swapAt (k , φ₁) v ∙ swapAt (l , φ₂) (v ∘ τ (k , φ₁)))
      ≡⟨ ap (ap (x ::_)) (swapAt-comm (k , φ₁) (l , φ₂) ψ v) ⟩
    ap (x ::_) ((swapAt (l , φ₂) v ∙ swapAt (k , φ₁) (v ∘ τ (l , φ₂))) ∙ sym (relabel v (funExt (τComm (k , φ₁) (l , φ₂) ψ))))
      ≡⟨ ap-∙ (x ::_) _ _ ∙ ap₂ _∙_ (ap-∙ (x ::_) _ _) refl ⟩
    (ap (x ::_) (swapAt (l , φ₂) v) ∙ ap (x ::_) (swapAt (k , φ₁) (v ∘ τ (l , φ₂)))) ∙ sym (relabel u (funExt c))
      ≡⟨ ap₂ _∙_ refl (ap sym (relabel-uniq u (funExt c) (funExt (τComm (suc k , φ₁) (suc l , φ₂) ψ)))) ⟩
    (ap (x ::_) (swapAt (l , φ₂) v) ∙ ap (x ::_) (swapAt (k , φ₁) (v ∘ τ (l , φ₂)))) ∙ sym (relabel u (funExt (τComm (suc k , φ₁) (suc l , φ₂) ψ)))
      ∎
    where
      x = u fzero
      v = u ∘ fsuc
      c : (w : FS.Fin (suc (suc n))) → τ (suc k , φ₁) (τ (suc l , φ₂) w) ≡ τ (suc l , φ₂) (τ (suc k , φ₁) w)
      c fzero = refl
      c (fsuc w) = ap fsuc (τComm (k , φ₁) (l , φ₂) ψ w)

  swapAt-braid : {n : ℕ} (k l : Fin n) (δ : suc (k .fst) ≡ l .fst) (u : FS.Fin (suc n) → A)
    → swapAt l u ∙ swapAt k (u ∘ τ l) ∙ swapAt l (u ∘ τ l ∘ τ k)
    ≡ (swapAt k u ∙ swapAt l (u ∘ τ k) ∙ swapAt k (u ∘ τ k ∘ τ l)) ∙ sym (relabel u (funExt (τBraid k l δ)))
  swapAt-braid {zero} (_ , ())
  swapAt-braid {suc n} (zero , _) (zero , _) δ = ⊥.rec (snotz δ)
  swapAt-braid {suc n} (zero , _) (suc (suc l) , _) δ = ⊥.rec (znots (injSuc δ))
  swapAt-braid {suc zero} (zero , _) (suc zero , ()) δ u
  swapAt-braid {suc (suc n)} (zero , φ₁) (suc zero , φ₂) δ u =
    ap (x ::_) (swap y z xs) ∙ swap x z (y :: xs) ∙ ap (z ::_) (swap x y xs)
      ≡⟨ sym (Hexagon→compPath (SList-hexagon x y z xs)) ⟩
    swap x y (z :: xs) ∙ ap (y ::_) (swap x z xs) ∙ swap y z (x :: xs)
      ≡⟨ rUnit _ ⟩
    (swap x y (z :: xs) ∙ ap (y ::_) (swap x z xs) ∙ swap y z (x :: xs)) ∙ sym (relabel u (funExt c))
      ≡⟨ ap₂ _∙_ refl (ap sym (relabel-uniq u (funExt c) (funExt (τBraid (zero , φ₁) (suc zero , φ₂) δ)))) ⟩
    (swap x y (z :: xs) ∙ ap (y ::_) (swap x z xs) ∙ swap y z (x :: xs)) ∙ sym (relabel u (funExt (τBraid (zero , φ₁) (suc zero , φ₂) δ)))
      ∎
    where
      x = u fzero
      y = u (fsuc fzero)
      z = u (fsuc (fsuc fzero))
      xs = FinVec→SList (u ∘S fsuc ∘S fsuc ∘S fsuc)
      c : (w : FS.Fin (suc (suc (suc n)))) → τ (suc zero , φ₂) (τ (zero , φ₁) (τ (suc zero , φ₂) w)) ≡ τ (zero , φ₁) (τ (suc zero , φ₂) (τ (zero , φ₁) w))
      c fzero = refl
      c (fsuc fzero) = refl
      c (fsuc (fsuc fzero)) = refl
      c (fsuc (fsuc (fsuc w))) = refl
  swapAt-braid {suc n} (suc k , _) (zero , _) δ = ⊥.rec (snotz δ)
  swapAt-braid {suc n} (suc k , φ₁) (suc l , φ₂) δ u =
    ap (x ::_) (swapAt (l , φ₂) v) ∙ ap (x ::_) (swapAt (k , φ₁) (v ∘ τ (l , φ₂))) ∙ ap (x ::_) (swapAt (l , φ₂) (v ∘ τ (l , φ₂) ∘ τ (k , φ₁)))
      ≡⟨ sym (ap-∙ (x ::_) _ _ ∙ ap₂ _∙_ refl (ap-∙ (x ::_) _ _)) ⟩
    ap (x ::_) (swapAt (l , φ₂) v ∙ swapAt (k , φ₁) (v ∘ τ (l , φ₂)) ∙ swapAt (l , φ₂) (v ∘ τ (l , φ₂) ∘ τ (k , φ₁)))
      ≡⟨ ap (ap (x ::_)) (swapAt-braid (k , φ₁) (l , φ₂) (injSuc δ) v) ⟩
    ap (x ::_) ((swapAt (k , φ₁) v ∙ swapAt (l , φ₂) (v ∘ τ (k , φ₁)) ∙ swapAt (k , φ₁) (v ∘ τ (k , φ₁) ∘ τ (l , φ₂))) ∙ sym (relabel v (funExt (τBraid (k , φ₁) (l , φ₂) (injSuc δ)))))
      ≡⟨ ap-∙ (x ::_) _ _ ∙ ap₂ _∙_ (ap-∙ (x ::_) _ _ ∙ ap₂ _∙_ refl (ap-∙ (x ::_) _ _)) refl ⟩
    (ap (x ::_) (swapAt (k , φ₁) v) ∙ ap (x ::_) (swapAt (l , φ₂) (v ∘ τ (k , φ₁))) ∙ ap (x ::_) (swapAt (k , φ₁) (v ∘ τ (k , φ₁) ∘ τ (l , φ₂)))) ∙ sym (relabel u (funExt c))
      ≡⟨ ap₂ _∙_ refl (ap sym (relabel-uniq u (funExt c) (funExt (τBraid (suc k , φ₁) (suc l , φ₂) δ)))) ⟩
    (ap (x ::_) (swapAt (k , φ₁) v) ∙ ap (x ::_) (swapAt (l , φ₂) (v ∘ τ (k , φ₁))) ∙ ap (x ::_) (swapAt (k , φ₁) (v ∘ τ (k , φ₁) ∘ τ (l , φ₂)))) ∙ sym (relabel u (funExt (τBraid (suc k , φ₁) (suc l , φ₂) δ)))
      ∎
    where
      x = u fzero
      v = u ∘ fsuc
      c : (w : FS.Fin (suc (suc n))) → τ (suc l , φ₂) (τ (suc k , φ₁) (τ (suc l , φ₂) w)) ≡ τ (suc k , φ₁) (τ (suc l , φ₂) (τ (suc k , φ₁) w))
      c fzero = refl
      c (fsuc w) = ap fsuc (τBraid (k , φ₁) (l , φ₂) (injSuc δ) w)

  -- paths over relabellings, up to a pointwise relabelling

  relabel→PathP : {m : ℕ} {g h : FS.Fin m → FS.Fin m} (v : FS.Fin m → A) (e e' : g ≡ h)
    {x : SList A} {p : x ≡ FinVec→SList (v ∘ g)} {q : x ≡ FinVec→SList (v ∘ h)}
    → p ≡ q ∙ sym (relabel v e')
    → PathP (λ i → x ≡ relabel v e i) p q
  relabel→PathP v e e' {q = q} pq =
    (pq ∙ ap (λ r → q ∙ sym r) (relabel-uniq v e' e)) ◁ symP (compPath-filler q (sym (relabel v e)))

  PathP→relabel : {m : ℕ} {g h : FS.Fin m → FS.Fin m} (v : FS.Fin m → A) (e e' : g ≡ h)
    {x : SList A} {p : x ≡ FinVec→SList (v ∘ g)} {q : x ≡ FinVec→SList (v ∘ h)}
    → PathP (λ i → x ≡ relabel v e i) p q
    → p ≡ q ∙ sym (relabel v e')
  PathP→relabel v e e' {q = q} P =
    PathP→compPathR P ∙ sym (lUnit _) ∙ ap (λ r → q ∙ sym r) (relabel-uniq v e e')

  -- swaps are natural in relabellings

  swapAt-relabel : {n : ℕ} (k : Fin n) {g h : FS.Fin (suc n) → FS.Fin (suc n)} (v : FS.Fin (suc n) → A) (e : g ≡ h)
    → sym (relabel v e) ∙ swapAt k (v ∘ g) ≡ swapAt k (v ∘ h) ∙ sym (relabel v (ap (_∘ τ k) e))
  swapAt-relabel k v e = sym (homotopyNatural (λ g → swapAt k (v ∘ g)) (sym e))

  -- words act by paths

  permute : {n : ℕ} (σ : Sym n) (v : FS.Fin (suc n) → A) → FinVec→SList v ≡ FinVec→SList (v ∘ –> (Sym→Aut σ))
  permute {n} =
    SymElimSet.elim P
      (λ v → refl)
      _::*_
      cancel*
      comm*
      braid*
      (λ σ → isSetΠ λ v → is-groupoid _ _)
    where
      P : Sym n → Type ℓ
      P σ = (v : FS.Fin (suc n) → A) → FinVec→SList v ≡ FinVec→SList (v ∘ –> (Sym→Aut σ))

      _::*_ : (k : Fin n) {σ : Sym n} → P σ → P (k Sym.:: σ)
      _::*_ k {σ} f v = f v ∙ swapAt k (v ∘ –> (Sym→Aut σ))

      cancel* : (k : Fin n) {σ : Sym n} (f : P σ) → PathP (λ i → P (cancel k σ i)) (_::*_ k {k Sym.:: σ} (_::*_ k {σ} f)) f
      cancel* k {σ} f i v = relabel→PathP v (λ j → –> (Sym→Aut (cancel k σ j))) e' pq i
        where
          ρ : FS.Fin (suc n) → FS.Fin (suc n)
          ρ = –> (Sym→Aut σ)
          e' : ρ ∘ τ k ∘ τ k ≡ ρ
          e' = funExt λ x → ap ρ (τInvol k x)
          pq : (f v ∙ swapAt k (v ∘ ρ)) ∙ swapAt k (v ∘ ρ ∘ τ k) ≡ f v ∙ sym (relabel v e')
          pq =
            (f v ∙ swapAt k (v ∘ ρ)) ∙ swapAt k (v ∘ ρ ∘ τ k)
              ≡⟨ sym (assoc _ _ _) ⟩
            f v ∙ (swapAt k (v ∘ ρ) ∙ swapAt k (v ∘ ρ ∘ τ k))
              ≡⟨ ap (f v ∙_) (swapAt-cancel k (v ∘ ρ)) ⟩
            f v ∙ sym (relabel v e')
              ∎

      comm* : (k l : Fin n) (ψ : suc (k .fst) <ᵗ l .fst) {σ : Sym n} (f : P σ)
        → PathP (λ i → P (comm k l ψ σ i))
            (_::*_ l {k Sym.:: σ} (_::*_ k {σ} f))
            (_::*_ k {l Sym.:: σ} (_::*_ l {σ} f))
      comm* k l ψ {σ} f i v = relabel→PathP v (λ j → –> (Sym→Aut (comm k l ψ σ j))) e' pq i
        where
          ρ : FS.Fin (suc n) → FS.Fin (suc n)
          ρ = –> (Sym→Aut σ)
          e' : ρ ∘ τ k ∘ τ l ≡ ρ ∘ τ l ∘ τ k
          e' = funExt λ x → ap ρ (τComm k l ψ x)
          s : FinVec→SList (v ∘ ρ ∘ τ l ∘ τ k) ≡ FinVec→SList (v ∘ ρ ∘ τ k ∘ τ l)
          s = sym (relabel v e')
          pq : (f v ∙ swapAt k (v ∘ ρ)) ∙ swapAt l (v ∘ ρ ∘ τ k)
             ≡ ((f v ∙ swapAt l (v ∘ ρ)) ∙ swapAt k (v ∘ ρ ∘ τ l)) ∙ s
          pq =
            (f v ∙ swapAt k (v ∘ ρ)) ∙ swapAt l (v ∘ ρ ∘ τ k)
              ≡⟨ sym (assoc _ _ _) ⟩
            f v ∙ (swapAt k (v ∘ ρ) ∙ swapAt l (v ∘ ρ ∘ τ k))
              ≡⟨ ap (f v ∙_) (swapAt-comm k l ψ (v ∘ ρ)) ⟩
            f v ∙ ((swapAt l (v ∘ ρ) ∙ swapAt k (v ∘ ρ ∘ τ l)) ∙ s)
              ≡⟨ assoc _ _ _ ∙ ap (_∙ s) (assoc _ _ _) ⟩
            ((f v ∙ swapAt l (v ∘ ρ)) ∙ swapAt k (v ∘ ρ ∘ τ l)) ∙ s
              ∎

      braid* : (k l : Fin n) (δ : suc (k .fst) ≡ l .fst) {σ : Sym n} (f : P σ)
        → PathP (λ i → P (braid k l δ σ i))
            (_::*_ l {k Sym.:: l Sym.:: σ} (_::*_ k {l Sym.:: σ} (_::*_ l {σ} f)))
            (_::*_ k {l Sym.:: k Sym.:: σ} (_::*_ l {k Sym.:: σ} (_::*_ k {σ} f)))
      braid* k l δ {σ} f i v = relabel→PathP v (λ j → –> (Sym→Aut (braid k l δ σ j))) e' pq i
        where
          ρ : FS.Fin (suc n) → FS.Fin (suc n)
          ρ = –> (Sym→Aut σ)
          e' : ρ ∘ τ l ∘ τ k ∘ τ l ≡ ρ ∘ τ k ∘ τ l ∘ τ k
          e' = funExt λ x → ap ρ (τBraid k l δ x)
          s : FinVec→SList (v ∘ ρ ∘ τ k ∘ τ l ∘ τ k) ≡ FinVec→SList (v ∘ ρ ∘ τ l ∘ τ k ∘ τ l)
          s = sym (relabel v e')
          pq : ((f v ∙ swapAt l (v ∘ ρ)) ∙ swapAt k (v ∘ ρ ∘ τ l)) ∙ swapAt l (v ∘ ρ ∘ τ l ∘ τ k)
             ≡ (((f v ∙ swapAt k (v ∘ ρ)) ∙ swapAt l (v ∘ ρ ∘ τ k)) ∙ swapAt k (v ∘ ρ ∘ τ k ∘ τ l)) ∙ s
          pq =
            ((f v ∙ swapAt l (v ∘ ρ)) ∙ swapAt k (v ∘ ρ ∘ τ l)) ∙ swapAt l (v ∘ ρ ∘ τ l ∘ τ k)
              ≡⟨ sym (assoc _ _ _) ∙ sym (assoc _ _ _) ⟩
            f v ∙ (swapAt l (v ∘ ρ) ∙ swapAt k (v ∘ ρ ∘ τ l) ∙ swapAt l (v ∘ ρ ∘ τ l ∘ τ k))
              ≡⟨ ap (f v ∙_) (swapAt-braid k l δ (v ∘ ρ)) ⟩
            f v ∙ ((swapAt k (v ∘ ρ) ∙ swapAt l (v ∘ ρ ∘ τ k) ∙ swapAt k (v ∘ ρ ∘ τ k ∘ τ l)) ∙ s)
              ≡⟨ assoc _ _ _ ∙ ap (_∙ s) (assoc _ _ _ ∙ assoc _ _ _) ⟩
            (((f v ∙ swapAt k (v ∘ ρ)) ∙ swapAt l (v ∘ ρ ∘ τ k)) ∙ swapAt k (v ∘ ρ ∘ τ k ∘ τ l)) ∙ s
              ∎

  permute-nat : {n : ℕ} (σ : Sym n) {v w : FS.Fin (suc n) → A} (l : v ≡ w)
    → permute σ v ∙ ap FinVec→SList (ap (_∘ –> (Sym→Aut σ)) l) ≡ ap FinVec→SList l ∙ permute σ w
  permute-nat σ = homotopyNatural (permute σ)

  permute-++ : {n : ℕ} (σ ρ : Sym n) (v : FS.Fin (suc n) → A)
    → PathP (λ i → FinVec→SList v ≡ FinVec→SList (v ∘ –> (IsGroupHom.pres· (Sym→AutHom .snd) σ ρ i)))
        (permute (σ ++ ρ) v) (permute ρ v ∙ permute σ (v ∘ –> (Sym→Aut ρ)))
  permute-++ {n} σ ρ v = relabel→PathP v (e σ) (e σ) (f σ v)
    where
      perm : FS.Fin (suc n) → FS.Fin (suc n)
      perm = –> (Sym→Aut ρ)
      e : (σ : Sym n) → –> (Sym→Aut (σ ++ ρ)) ≡ perm ∘ –> (Sym→Aut σ)
      e σ i = –> (IsGroupHom.pres· (Sym→AutHom .snd) σ ρ i)
      P : Sym n → Type ℓ
      P σ = (v : FS.Fin (suc n) → A) → permute (σ ++ ρ) v ≡ (permute ρ v ∙ permute σ (v ∘ perm)) ∙ sym (relabel v (e σ))
      nil* : P Sym.nil
      nil* v =
        permute (Sym.nil ++ ρ) v
          ≡⟨ rUnit _ ⟩
        permute ρ v ∙ refl
          ≡⟨ ap (permute ρ v ∙_) (ap sym (relabel-uniq v refl (e Sym.nil)) ∙ lUnit _) ⟩
        permute ρ v ∙ (permute Sym.nil (v ∘ perm) ∙ sym (relabel v (e Sym.nil)))
          ≡⟨ assoc _ _ _ ⟩
        (permute ρ v ∙ permute Sym.nil (v ∘ perm)) ∙ sym (relabel v (e Sym.nil))
          ∎
      _::*_ : (k : Fin n) {σ : Sym n} → P σ → P (k Sym.:: σ)
      _::*_ k {σ} ih v =
        permute (σ ++ ρ) v ∙ swapAt k (v ∘ –> (Sym→Aut (σ ++ ρ)))
          ≡⟨ ap (_∙ swapAt k (v ∘ –> (Sym→Aut (σ ++ ρ)))) (ih v) ⟩
        ((permute ρ v ∙ permute σ (v ∘ perm)) ∙ s) ∙ swapAt k (v ∘ –> (Sym→Aut (σ ++ ρ)))
          ≡⟨ sym (assoc _ _ _) ⟩
        (permute ρ v ∙ permute σ (v ∘ perm)) ∙ (s ∙ swapAt k (v ∘ –> (Sym→Aut (σ ++ ρ))))
          ≡⟨ ap ((permute ρ v ∙ permute σ (v ∘ perm)) ∙_) (swapAt-relabel k v (e σ)) ⟩
        (permute ρ v ∙ permute σ (v ∘ perm)) ∙ (w ∙ t)
          ≡⟨ assoc _ w t ∙ ap (_∙ t) (sym (assoc (permute ρ v) (permute σ (v ∘ perm)) w)) ⟩
        (permute ρ v ∙ (permute σ (v ∘ perm) ∙ w)) ∙ t
          ≡⟨ refl ⟩
        (permute ρ v ∙ permute (k Sym.:: σ) (v ∘ perm)) ∙ t
          ≡⟨ ap₂ _∙_ refl (ap sym (relabel-uniq v (ap (_∘ τ k) (e σ)) (e (k Sym.:: σ)))) ⟩
        (permute ρ v ∙ permute (k Sym.:: σ) (v ∘ perm)) ∙ sym (relabel v (e (k Sym.:: σ)))
          ∎
        where
          s : FinVec→SList (v ∘ perm ∘ –> (Sym→Aut σ)) ≡ FinVec→SList (v ∘ –> (Sym→Aut (σ ++ ρ)))
          s = sym (relabel v (e σ))
          t : FinVec→SList (v ∘ perm ∘ –> (Sym→Aut σ) ∘ τ k) ≡ FinVec→SList (v ∘ –> (Sym→Aut (σ ++ ρ)) ∘ τ k)
          t = sym (relabel v (ap (_∘ τ k) (e σ)))
          w : FinVec→SList (v ∘ perm ∘ –> (Sym→Aut σ)) ≡ FinVec→SList (v ∘ perm ∘ –> (Sym→Aut σ) ∘ τ k)
          w = swapAt k (v ∘ perm ∘ –> (Sym→Aut σ))
      f : (σ : Sym n) → P σ
      f = SymElimProp.elim P nil* _::*_ (λ σ → isPropΠ λ v → is-groupoid _ _ _ _)

  -- vectors up to the coxeter group as lists

  FinVecRel→Path : (m : ℕ) {v w : FS.Fin m → A} → WreathRel (𝔖Action m) A v w → FinVec→SList v ≡ FinVec→SList w
  FinVecRel→Path zero _ = refl
  FinVecRel→Path (suc n) {v} (σ , l) = permute (rev σ) v ∙ ap FinVec→SList l

  -- permute respects the associator of the action

  permute-▹Assoc : {n : ℕ} (σ σ' : Sym n) (u : FS.Fin (suc n) → A)
    → permute (rev (σ ++ σ')) u ∙ ap FinVec→SList (▹Assoc (preCompAction (𝔖Action (suc n)) A) u σ σ')
    ≡ permute (rev σ) u ∙ permute (rev σ') (u ∘ –> (Sym→Aut (rev σ)))
  permute-▹Assoc {n} σ σ' u =
    permute (rev (σ ++ σ')) u ∙ R
      ≡⟨ ap (_∙ R) (PathP→relabel u (e₁ ∙ e₂) E T) ⟩
    (P ∙ sym R) ∙ R
      ≡⟨ sym (assoc P (sym R) R) ∙ ap (P ∙_) (lCancel R) ∙ sym (rUnit P) ⟩
    P
      ∎
    where
      B : (FS.Fin (suc n) → FS.Fin (suc n)) → Type ℓ
      B g = FinVec→SList u ≡ FinVec→SList (u ∘ g)
      q : rev (σ ++ σ') ≡ rev σ' ++ rev σ
      module SymG = GroupTheory (CoxeterGroup n)
      q = SymG.invDistr σ σ'
      e₁ = ap (λ τ → –> (Sym→Aut τ)) q
      e₂ = ap –> (IsGroupHom.pres· (Sym→AutHom .snd) (rev σ') (rev σ))
      E = ▹Assoc (preCompAction (𝔖Action (suc n)) (FS.Fin (suc n))) (idfun _) σ σ'
      R = relabel u E
      P = permute (rev σ) u ∙ permute (rev σ') (u ∘ –> (Sym→Aut (rev σ)))
      T = compPathP' {B = B} {p = e₁} {q = e₂} (λ i → permute (q i) u) (permute-++ (rev σ') (rev σ) u)

  FinVecRel→Path-comp : (m : ℕ) {u v w : FS.Fin m → A}
    (r : WreathRel (𝔖Action m) A u v) (s : WreathRel (𝔖Action m) A v w)
    → Square
        (FinVecRel→Path m {u} {v} r)
        (FinVecRel→Path m {u} {w} (isTransActionRel (preCompAction (𝔖Action m) A) u v w r s))
        refl
        (FinVecRel→Path m {v} {w} s)
  FinVecRel→Path-comp zero _ _ = refl
  FinVecRel→Path-comp (suc n) {u} {v} {w} (σ , l) (σ' , l') = compPath→Square (sym (lUnit _) ∙ γ)
    where
      F : (FS.Fin (suc n) → A) → SList A
      F = FinVec→SList
      α = ▹Assoc (preCompAction (𝔖Action (suc n)) A) u σ σ'
      β = ap (_∘ –> (Sym→Aut (rev σ'))) l
      p₀ = permute (rev (σ ++ σ')) u
      p₁ = permute (rev σ) u
      p₂ = permute (rev σ') (u ∘ –> (Sym→Aut (rev σ)))
      p₃ = permute (rev σ') v
      γ =
        p₀ ∙ ap F (α ∙ β ∙ l' ∙ refl)
          ≡⟨ ap (λ r → p₀ ∙ ap F (α ∙ β ∙ r)) (sym (rUnit l')) ⟩
        p₀ ∙ ap F (α ∙ β ∙ l')
          ≡⟨ ap (p₀ ∙_) (ap-∙ F α (β ∙ l') ∙ ap (ap F α ∙_) (ap-∙ F β l')) ⟩
        p₀ ∙ ap F α ∙ ap F β ∙ ap F l'
          ≡⟨ assoc p₀ (ap F α) (ap F β ∙ ap F l') ∙ ap (_∙ (ap F β ∙ ap F l')) (permute-▹Assoc σ σ' u) ⟩
        (p₁ ∙ p₂) ∙ ap F β ∙ ap F l'
          ≡⟨ sym (assoc p₁ p₂ (ap F β ∙ ap F l')) ∙ ap (p₁ ∙_) (assoc p₂ (ap F β) (ap F l')) ⟩
        p₁ ∙ (p₂ ∙ ap F β) ∙ ap F l'
          ≡⟨ ap (λ z → p₁ ∙ z ∙ ap F l') (permute-nat (rev σ') l) ⟩
        p₁ ∙ (ap F l ∙ p₃) ∙ ap F l'
          ≡⟨ ap (p₁ ∙_) (sym (assoc (ap F l) p₃ (ap F l'))) ∙ assoc p₁ (ap F l) (p₃ ∙ ap F l') ⟩
        (p₁ ∙ ap F l) ∙ p₃ ∙ ap F l'
          ∎

  Vec//𝔖→SList : Vec//𝔖 A → SList A
  Vec//𝔖→SList (m , v) =
    GQ.rec (isTransActionRel (preCompAction (𝔖Action m) A))
      is-groupoid
      FinVec→SList
      (FinVecRel→Path m)
      (FinVecRel→Path-comp m)
      v


  -- cons for Vec

  infixr 5 _∷_

  _∷_ : {m : ℕ} → A → (FS.Fin m → A) → FS.Fin (suc m) → A
  x ∷ v = ⊎.rec (λ _ → x) v

  -- vectors with 𝔖 acting by precomposition

  𝔖Vec : (m : ℕ) → Action (𝔖 m) (FS.Fin m → A)
  𝔖Vec m = preCompAction (𝔖Action m) A

  -- consing is equivariant along ↑𝔖

  cons▹-pt : (m : ℕ) (x : A) (v : FS.Fin m → A) (g : ⟨ 𝔖 m ⟩) (j : FS.Fin (suc m))
    → ((x ∷ v) ▹⟨ 𝔖Vec (suc m) ⟩ ↑𝔖 m .fst g) j ≡ (x ∷ (v ▹⟨ 𝔖Vec m ⟩ g)) j
  cons▹-pt m x v g fzero = ap (x ∷ v) (π⁻¹-↑ m g fzero)
  cons▹-pt m x v g (fsuc k) = ap (x ∷ v) (π⁻¹-↑ m g (fsuc k))

  cons▹ : (m : ℕ) (x : A) (v : FS.Fin m → A) (g : ⟨ 𝔖 m ⟩)
    → (x ∷ v) ▹⟨ 𝔖Vec (suc m) ⟩ ↑𝔖 m .fst g ≡ x ∷ (v ▹⟨ 𝔖Vec m ⟩ g)
  cons▹ m x v g = funExt (cons▹-pt m x v g)

  -- coherence of cons▹ with the associators, pointwise on positions

  module _ (m : ℕ) (x : A) (u : FS.Fin m → A) (g g' : ⟨ 𝔖 m ⟩) where

    private
      W = x ∷ u
      gg' = mul⟨ m ⟩ g g'
      ↑g = ↑𝔖 m .fst g
      ↑g' = ↑𝔖 m .fst g'
      ρ = π⁻¹ m g
      ρ' = π⁻¹ m g'
      π⁺ = π⁻¹ (suc m)
      pres↑ = IsGroupHom.pres· (↑𝔖 m .snd) g g'
      end = λ (j : FS.Fin (suc m)) → liftPos ρ (liftPos ρ' j)
      E = ▹Assoc (preCompAction (𝔖Action m) (FS.Fin m)) (idfun _) g g'
      E' = ▹Assoc (preCompAction (𝔖Action (suc m)) (FS.Fin (suc m))) (idfun _) ↑g ↑g'
      -- positions, left side
      α : (j : FS.Fin (suc m)) → π⁺ (↑𝔖 m .fst gg') j ≡ liftPos (π⁻¹ m gg') j
      α = π⁻¹-↑ m gg'
      β : (j : FS.Fin (suc m)) → liftPos (π⁻¹ m gg') j ≡ end j
      β fzero = refl
      β (fsuc k) i = fsuc (E i k)
      -- positions, right side
      γ : (j : FS.Fin (suc m)) → π⁺ (mul⟨ suc m ⟩ ↑g ↑g') j ≡ π⁺ ↑g (π⁺ ↑g' j)
      γ j i = E' i j
      δ₁ : (j : FS.Fin (suc m)) → π⁺ ↑g (π⁺ ↑g' j) ≡ π⁺ ↑g (liftPos ρ' j)
      δ₁ j = ap (π⁺ ↑g) (π⁻¹-↑ m g' j)
      δ₂ : (j : FS.Fin (suc m)) → π⁺ ↑g (liftPos ρ' j) ≡ end j
      δ₂ j = π⁻¹-↑ m g (liftPos ρ' j)
      -- positions form a set
      sq : (j : FS.Fin (suc m)) → PathP (λ i → π⁺ (pres↑ i) j ≡ end j) (α j ∙ β j) (γ j ∙ δ₁ j ∙ δ₂ j)
      sq j = isProp→PathP (λ i → FS.isSetFin _ _) _ _
      -- each position, given the stuck part as ap W of δ₁ and δ₂
      coh : (j : FS.Fin (suc m)) {X : W (π⁺ ↑g (π⁺ ↑g' j)) ≡ W (end j)}
        → X ≡ ap W (δ₁ j) ∙ ap W (δ₂ j)
        → PathP (λ i → W (π⁺ (pres↑ i) j) ≡ W (end j))
            (ap W (α j) ∙ ap W (β j)) (ap W (γ j) ∙ X)
      coh j ν =
        sym (ap-∙ W (α j) (β j))
        ◁ (λ i → ap W (sq j i))
        ▷ sym (ap-∙3 W (γ j) (δ₁ j) (δ₂ j)) ∙ ap (ap W (γ j) ∙_) (sym ν)
      -- naturality of cons▹ at a stuck position
      N : (j : FS.Fin (suc m)) → _
      N j = homotopyNatural (cons▹-pt m x u g) (π⁻¹-↑ m g' j)

    cons▹Assoc : h▹Assoc-at (↑𝔖 m) (𝔖Vec m) (𝔖Vec (suc m)) (x ∷_) (cons▹ m x) u g g'
    cons▹Assoc i k fzero = coh fzero (N fzero) i k
    cons▹Assoc i k (fsuc j) = coh (fsuc j) (N (fsuc j)) i k

  consVec//𝔖 : (m : ℕ) → A → A ≀ 𝔖Action m → A ≀ 𝔖Action (suc m)
  consVec//𝔖 m x = ActionGroupoid→ (↑𝔖 m) (𝔖Vec m) (𝔖Vec (suc m)) (x ∷_) (cons▹ m x) (cons▹Assoc m x)

  -- consing on relations

  consRel : (m : ℕ) (x : A) {v w : FS.Fin m → A}
    → ActionRel (𝔖Vec m) v w → ActionRel (𝔖Vec (suc m)) (x ∷ v) (x ∷ w)
  consRel m x = ActionRel→ (↑𝔖 m) (𝔖Vec m) (𝔖Vec (suc m)) (x ∷_) (cons▹ m x)

  cons²Rel : (m : ℕ) (x y : A) {v w : FS.Fin m → A} → ActionRel (𝔖Vec m) v w
    → ActionRel (𝔖Vec (suc (suc m))) (x ∷ y ∷ v) (x ∷ y ∷ w)
  cons²Rel m x y {v} {w} r = consRel (suc m) x {y ∷ v} {y ∷ w} (consRel m y {v} {w} r)

  cons²▹ : (m : ℕ) (x y : A) (v : FS.Fin m → A) (g : ⟨ 𝔖 m ⟩)
    → (x ∷ y ∷ v) ▹⟨ 𝔖Vec (suc (suc m)) ⟩ ↑↑𝔖 m .fst g ≡ x ∷ y ∷ (v ▹⟨ 𝔖Vec m ⟩ g)
  cons²▹ m x y =
    ∘h (𝔖Vec m) (𝔖Vec (suc m)) (𝔖Vec (suc (suc m))) (↑𝔖 m) (↑𝔖 (suc m))
      (y ∷_) (x ∷_) (cons▹ m y) (cons▹ (suc m) x)

  cons²-∘ : (m : ℕ) (x y : A) {v w : FS.Fin m → A} (r : ActionRel (𝔖Vec m) v w)
    → cons²Rel m x y {v} {w} r
    ≡ ActionRel→ (↑↑𝔖 m) (𝔖Vec m) (𝔖Vec (suc (suc m))) ((x ∷_) ∘ (y ∷_)) (cons²▹ m x y) r
  cons²-∘ m x y r =
    ActionRel→-∘ (𝔖Vec m) (𝔖Vec (suc m)) (𝔖Vec (suc (suc m))) (↑𝔖 m) (↑𝔖 (suc m))
      (y ∷_) (x ∷_) (cons▹ m y) (cons▹ (suc m) x) r

  -- loops of positions are trivial

  kill : {n : ℕ} (T : FS.Fin n → A) {a : FS.Fin n} (e : a ≡ a) → ap T e ≡ refl
  kill T e i j = T (FS.isSetFin _ _ e refl i j)

  flat : {n : ℕ} (T : FS.Fin n → A) {b : FS.Fin n} (l : b ≡ b) → PathP (λ i → T (l i) ≡ T b) refl refl
  flat T {b} l i j = T (isProp→PathP {B = λ i → l i ≡ b} (λ i → FS.isSetFin (l i) b) refl refl i j)

  -- the identity relation

  idRel : {m : ℕ} (V : FS.Fin (suc (suc m)) → A) → ActionRel (𝔖Vec (suc (suc m))) V V
  idRel V = Sym.nil , refl

  idRel-idem : {m : ℕ} (V : FS.Fin (suc (suc m)) → A)
    → isTransActionRel (𝔖Vec (suc (suc m))) V V V (idRel V) (idRel V) ≡ idRel V
  idRel-idem {m} V = ΣPathP (refl , λ i → funExt λ j → (kill V (E j) ⊙ refl ⊙ refl ⊙ refl) i)
    where
      Pos = preCompAction (𝔖Action (suc (suc m))) (FS.Fin (suc (suc m)))
      E : (j : FS.Fin (suc (suc m))) → j ≡ j
      E j i = ▹Assoc Pos (idfun _) Sym.nil Sym.nil i j

  -- swapping the first two entries

  swap-pt : (m : ℕ) (x y : A) (v : FS.Fin m → A) (j : FS.Fin (suc (suc m)))
    → ((x ∷ y ∷ v) ▹⟨ 𝔖Vec (suc (suc m)) ⟩ s₀) j ≡ (y ∷ x ∷ v) j
  swap-pt m x y v fzero = refl
  swap-pt m x y v (fsuc fzero) = refl
  swap-pt m x y v (fsuc (fsuc _)) = refl

  swapRel : (m : ℕ) (x y : A) (v : FS.Fin m → A)
    → ActionRel (𝔖Vec (suc (suc m))) (x ∷ y ∷ v) (y ∷ x ∷ v)
  swapRel m x y v = s₀ , funExt (swap-pt m x y v)

  -- swapping is natural, pointwise on positions

  module _ (m : ℕ) (x y : A) (v : FS.Fin m → A) (g : ⟨ 𝔖 m ⟩) where

    private
      n = suc (suc m)
      W₁ = x ∷ y ∷ v
      W₂ = y ∷ x ∷ v
      ↑g = ↑𝔖 m .fst g
      ψg = ↑↑𝔖 m .fst g
      q = π⁻¹ n s₀
      lift² = λ (j : FS.Fin n) → liftPos (liftPos (π⁻¹ m g)) j
      Pos = preCompAction (𝔖Action n) (FS.Fin n)
      E₁ : (j : FS.Fin n) → π⁻¹ n (mul⟨ n ⟩ ψg s₀) j ≡ π⁻¹ n ψg (q j)
      E₁ j i = ▹Assoc Pos (idfun _) ψg s₀ i j
      E₂ : (j : FS.Fin n) → π⁻¹ n (mul⟨ n ⟩ s₀ ψg) j ≡ q (π⁻¹ n ψg j)
      E₂ j i = ▹Assoc Pos (idfun _) s₀ ψg i j
      δ₁ : (j : FS.Fin n) → π⁻¹ n ψg j ≡ liftPos (π⁻¹ (suc m) ↑g) j
      δ₁ = π⁻¹-↑ (suc m) ↑g
      δ₂ : (j : FS.Fin n) → liftPos (π⁻¹ (suc m) ↑g) j ≡ lift² j
      δ₂ = liftPos≡ (π⁻¹-↑ m g)
      κ : (j : FS.Fin n) → q (lift² j) ≡ lift² (q j)
      κ fzero = refl
      κ (fsuc fzero) = refl
      κ (fsuc (fsuc k)) = refl
      -- positions form a set
      sq : (j : FS.Fin n)
        → PathP (λ i → π⁻¹ n (↑↑-comm m g i) j ≡ lift² (q j))
            (E₁ j ∙ δ₁ (q j) ∙ δ₂ (q j)) (E₂ j ∙ ap q (δ₁ j ∙ δ₂ j) ∙ κ j)
      sq j = isProp→PathP (λ i → FS.isSetFin _ _) _ _
      -- each position, given the stuck part as ap W₁ of positions
      coh : (j : FS.Fin n) {X : W₁ (q (π⁻¹ n ψg j)) ≡ W₁ (lift² (q j))}
        → X ≡ ap W₁ (ap q (δ₁ j ∙ δ₂ j)) ∙ ap W₁ (κ j)
        → PathP (λ i → W₁ (π⁻¹ n (↑↑-comm m g i) j) ≡ W₁ (lift² (q j)))
            (ap W₁ (E₁ j) ∙ (ap W₁ (δ₁ (q j)) ∙ ap W₁ (δ₂ (q j))) ∙ refl) (ap W₁ (E₂ j) ∙ X)
      coh j ν =
        (ap (ap W₁ (E₁ j) ∙_) (sym (rUnit (ap W₁ (δ₁ (q j)) ∙ ap W₁ (δ₂ (q j)))))
          ∙ ap-∙3 W₁ (E₁ j) (δ₁ (q j)) (δ₂ (q j)))
        ◁ (λ i → ap W₁ (sq j i))
        ▷ (sym (ap-∙3 W₁ (E₂ j) (ap q (δ₁ j ∙ δ₂ j)) (κ j)) ∙ ap (ap W₁ (E₂ j) ∙_) (sym ν))
      -- naturality of swap-pt at a stuck position
      N : (j : FS.Fin n) → swap-pt m x y v (π⁻¹ n ψg j) ∙ ap W₂ (δ₁ j) ∙ ap W₂ (δ₂ j)
        ≡ ap (λ k → W₁ (q k)) (δ₁ j ∙ δ₂ j) ∙ swap-pt m x y v (lift² j)
      N j =
        ap (swap-pt m x y v (π⁻¹ n ψg j) ∙_) (sym (ap-∙ W₂ (δ₁ j) (δ₂ j)))
        ∙ homotopyNatural (swap-pt m x y v) (δ₁ j ∙ δ₂ j)

    swap▹ : ε▹-at (𝔖Vec m) (𝔖Vec n) (↑↑𝔖 m) (↑↑𝔖 m) ((x ∷_) ∘ (y ∷_)) ((y ∷_) ∘ (x ∷_))
      (cons²▹ m x y) (cons²▹ m y x) s₀ (λ v → funExt (swap-pt m x y v)) (↑↑-comm m) v g
    swap▹ i k j@fzero = coh j (N j) i k
    swap▹ i k j@(fsuc fzero) = coh j (N j) i k
    swap▹ i k j@(fsuc (fsuc _)) = coh j (N j) i k

  swapRel-nat : (m : ℕ) (x y : A) {v w : FS.Fin m → A} (r : ActionRel (𝔖Vec m) v w)
    → isTransActionRel (𝔖Vec (suc (suc m))) (x ∷ y ∷ v) (x ∷ y ∷ w)
        (y ∷ x ∷ w) (cons²Rel m x y {v} {w} r) (swapRel m x y w)
    ≡ isTransActionRel (𝔖Vec (suc (suc m))) (x ∷ y ∷ v) (y ∷ x ∷ v)
        (y ∷ x ∷ w) (swapRel m x y v) (cons²Rel m y x {v} {w} r)
  swapRel-nat m x y {v} {w} r =
    ap (λ t → Rt XYv XYw YXw t (swapRel m x y w)) (cons²-∘ m x y r)
    ∙ ActionRel-nat (𝔖Vec m) (𝔖Vec (suc (suc m))) (↑↑𝔖 m) (↑↑𝔖 m)
        ((x ∷_) ∘ (y ∷_)) ((y ∷_) ∘ (x ∷_)) (cons²▹ m x y) (cons²▹ m y x)
        s₀ (λ v → funExt (swap-pt m x y v)) (↑↑-comm m) (swap▹ m x y) r
    ∙ ap (Rt XYv YXv YXw (swapRel m x y v)) (sym (cons²-∘ m y x r))
    where
      Rt = isTransActionRel (𝔖Vec (suc (suc m)))
      XYv = x ∷ y ∷ v
      XYw = x ∷ y ∷ w
      YXv = y ∷ x ∷ v
      YXw = y ∷ x ∷ w

  -- swapping squares to the identity

  swap²Rel : (m : ℕ) (x y : A) (v : FS.Fin m → A)
    → isTransActionRel (𝔖Vec (suc (suc m))) (x ∷ y ∷ v) (y ∷ x ∷ v)
        (x ∷ y ∷ v) (swapRel m x y v) (swapRel m y x v)
    ≡ idRel (x ∷ y ∷ v)
  swap²Rel m x y v = ΣPathP (cancel (0 , tt) Sym.nil , λ i → funExt λ j → Q j i)
    where
      n = suc (suc m)
      V = x ∷ y ∷ v
      Pos = preCompAction (𝔖Action n) (FS.Fin n)
      E : (j : FS.Fin n) → π⁻¹ n (mul⟨ n ⟩ s₀ s₀) j ≡ π⁻¹ n s₀ (π⁻¹ n s₀ j)
      E j i = ▹Assoc Pos (idfun _) s₀ s₀ i j
      l : (j : FS.Fin n) → π⁻¹ n (mul⟨ n ⟩ s₀ s₀) j ≡ π⁻¹ n Sym.nil j
      l j i = π⁻¹ n (cancel (0 , tt) Sym.nil i) j
      Q : (j : FS.Fin n) → PathP (λ i → V (l j i) ≡ V j)
        (λ k → isTransActionRel (𝔖Vec n) V (y ∷ x ∷ v) V (swapRel m x y v) (swapRel m y x v) .snd k j) refl
      Q j@fzero = (kill V (E j) ⊙ refl ⊙ refl ⊙ refl) ◁ flat V (l j)
      Q j@(fsuc fzero) = (kill V (E j) ⊙ refl ⊙ refl ⊙ refl) ◁ flat V (l j)
      Q j@(fsuc (fsuc k)) = (kill V (E j) ⊙ refl ⊙ refl ⊙ refl) ◁ flat V (l j)

  -- swapping satisfies yang–baxter

  consSwapRel : (m : ℕ) (z x y : A) (v : FS.Fin m → A)
    → ActionRel (𝔖Vec (suc (suc (suc m))))
        (z ∷ x ∷ y ∷ v) (z ∷ y ∷ x ∷ v)
  consSwapRel m z x y v = consRel (suc (suc m)) z {x ∷ y ∷ v} {y ∷ x ∷ v} (swapRel m x y v)

  module _ (m : ℕ) (x y z : A) (v : FS.Fin m → A) where

    private
      n = suc (suc (suc m))
      Rt = isTransActionRel (𝔖Vec n)
      XYZ = x ∷ y ∷ z ∷ v
      YXZ = y ∷ x ∷ z ∷ v
      YZX = y ∷ z ∷ x ∷ v
      XZY = x ∷ z ∷ y ∷ v
      ZXY = z ∷ x ∷ y ∷ v
      ZYX = z ∷ y ∷ x ∷ v
      a = swapRel (suc m) x y (z ∷ v)
      b = consSwapRel m y x z v
      c = swapRel (suc m) y z (x ∷ v)
      d = consSwapRel m x y z v
      e = swapRel (suc m) x z (y ∷ v)
      f = consSwapRel m z x y v
      G = (FS.Fin n → A) // Rt
      E : (X Y : FS.Fin n → A) → ActionRel (𝔖Vec n) X Y → Path G [ X ] [ Y ]
      E X Y = GQ.eq// {Rt = Rt} {X} {Y}

    ybRel : Rt XYZ YXZ ZYX a (Rt YXZ YZX ZYX b c) ≡ Rt XYZ XZY ZYX d (Rt XZY ZXY ZYX e f)
    ybRel = ΣPathP (sym (braid (0 , tt) (1 , tt) refl Sym.nil) , λ i → funExt λ j → Y j i)
      where
        s₁ = ↑𝔖 (suc (suc m)) .fst s₀
        s₀₁ = mul⟨ n ⟩ s₀ s₁
        s₁₀ = mul⟨ n ⟩ s₁ s₀
        Pos = preCompAction (𝔖Action n) (FS.Fin n)
        Eα : (j : FS.Fin n) → π⁻¹ n (mul⟨ n ⟩ s₀ s₁₀) j ≡ π⁻¹ n s₀ (π⁻¹ n s₁₀ j)
        Eα j i = ▹Assoc Pos (idfun _) s₀ s₁₀ i j
        Eβ : (j : FS.Fin n) → π⁻¹ n s₁₀ j ≡ π⁻¹ n s₁ (π⁻¹ n s₀ j)
        Eβ j i = ▹Assoc Pos (idfun _) s₁ s₀ i j
        Eγ : (j : FS.Fin n) → π⁻¹ n (mul⟨ n ⟩ s₁ s₀₁) j ≡ π⁻¹ n s₁ (π⁻¹ n s₀₁ j)
        Eγ j i = ▹Assoc Pos (idfun _) s₁ s₀₁ i j
        Eδ : (j : FS.Fin n) → π⁻¹ n s₀₁ j ≡ π⁻¹ n s₀ (π⁻¹ n s₁ j)
        Eδ j i = ▹Assoc Pos (idfun _) s₀ s₁ i j
        C : (j : FS.Fin n) → π⁻¹ n s₁ j ≡ liftPos (π⁻¹ (suc (suc m)) s₀) j
        C = π⁻¹-↑ (suc (suc m)) s₀
        l : (j : FS.Fin n) → π⁻¹ n (mul⟨ n ⟩ s₀ s₁₀) j ≡ π⁻¹ n (mul⟨ n ⟩ s₁ s₀₁) j
        l j i = π⁻¹ n (braid (0 , tt) (1 , tt) refl Sym.nil (~ i)) j
        -- the two sides, with every loop trivial
        κL : {p₀ : A} {P Q R : p₀ ≡ p₀} → P ≡ refl → Q ≡ refl → R ≡ refl
          → P ∙ refl ∙ (Q ∙ (R ∙ refl) ∙ refl ∙ refl) ∙ refl ≡ refl
        κL κ₁ κ₂ κ₃ = κ₁ ⊙ refl ⊙ (κ₂ ⊙ (κ₃ ⊙ refl) ⊙ refl ⊙ refl) ⊙ refl
        κR : {p₀ : A} {P Q R S : p₀ ≡ p₀} → P ≡ refl → Q ≡ refl → R ≡ refl → S ≡ refl
          → P ∙ (Q ∙ refl) ∙ (R ∙ refl ∙ (S ∙ refl) ∙ refl) ∙ refl ≡ refl
        κR κ₁ κ₂ κ₃ κ₄ = κ₁ ⊙ (κ₂ ⊙ refl) ⊙ (κ₃ ⊙ refl ⊙ (κ₄ ⊙ refl) ⊙ refl) ⊙ refl
        Y : (j : FS.Fin n) → PathP (λ i → XYZ (l j i) ≡ ZYX j)
          (λ k → Rt XYZ YXZ ZYX a (Rt YXZ YZX ZYX b c) .snd k j)
          (λ k → Rt XYZ XZY ZYX d (Rt XZY ZXY ZYX e f) .snd k j)
        Y j@fzero =
          κL (kill XYZ (Eα j)) (kill YXZ (Eβ j)) (kill YXZ (C (π⁻¹ n s₀ j)))
          ◁ flat XYZ (l j)
          ▷ sym (κR (kill XYZ (Eγ j)) (kill XYZ (C (π⁻¹ n s₀₁ j))) (kill XZY (Eδ j)) (kill ZXY (C j)))
        Y j@(fsuc fzero) =
          κL (kill XYZ (Eα j)) (kill YXZ (Eβ j)) (kill YXZ (C (π⁻¹ n s₀ j)))
          ◁ flat XYZ (l j)
          ▷ sym (κR (kill XYZ (Eγ j)) (kill XYZ (C (π⁻¹ n s₀₁ j))) (kill XZY (Eδ j)) (kill ZXY (C j)))
        Y j@(fsuc (fsuc fzero)) =
          κL (kill XYZ (Eα j)) (kill YXZ (Eβ j)) (kill YXZ (C (π⁻¹ n s₀ j)))
          ◁ flat XYZ (l j)
          ▷ sym (κR (kill XYZ (Eγ j)) (kill XYZ (C (π⁻¹ n s₀₁ j))) (kill XZY (Eδ j)) (kill ZXY (C j)))
        Y j@(fsuc (fsuc (fsuc k))) =
          κL (kill XYZ (Eα j)) (kill YXZ (Eβ j)) (kill YXZ (C (π⁻¹ n s₀ j)))
          ◁ flat XYZ (l j)
          ▷ sym (κR (kill XYZ (Eγ j)) (kill XYZ (C (π⁻¹ n s₀₁ j))) (kill XZY (Eδ j)) (kill ZXY (C j)))

    ybEq : E XYZ YXZ a ∙ E YXZ YZX b ∙ E YZX ZYX c ≡ E XYZ XZY d ∙ E XZY ZXY e ∙ E ZXY ZYX f
    ybEq = L ∙ ap (E XYZ ZYX) ybRel ∙ sym R
      where
        L : E XYZ YXZ a ∙ E YXZ YZX b ∙ E YZX ZYX c ≡ E XYZ ZYX (Rt XYZ YXZ ZYX a (Rt YXZ YZX ZYX b c))
        L =
          ap (λ (q : Path G [ YXZ ] [ ZYX ]) → E XYZ YXZ a ∙ q) (eq//∙ Rt {YXZ} {YZX} {ZYX} b c)
          ∙ eq//∙ Rt {XYZ} {YXZ} {ZYX} a (Rt YXZ YZX ZYX b c)
        R : E XYZ XZY d ∙ E XZY ZXY e ∙ E ZXY ZYX f ≡ E XYZ ZYX (Rt XYZ XZY ZYX d (Rt XZY ZXY ZYX e f))
        R =
          ap (λ (q : Path G [ XZY ] [ ZYX ]) → E XYZ XZY d ∙ q) (eq//∙ Rt {XZY} {ZXY} {ZYX} e f)
          ∙ eq//∙ Rt {XYZ} {XZY} {ZYX} d (Rt XZY ZXY ZYX e f)

  -- swap lists act on vectors up to 𝔖

  swapVec//𝔖 : (m : ℕ) (x y : A) (o : A ≀ 𝔖Action m)
    → consVec//𝔖 (suc m) x (consVec//𝔖 m y o) ≡ consVec//𝔖 (suc m) y (consVec//𝔖 m x o)
  swapVec//𝔖 m x y =
    GQ.elimSet (isTransActionRel (𝔖Vec m))
      (λ _ → squash// _ _)
      (λ v → GQ.eq// (swapRel m x y v))
      (λ {v} {w} r → eq//-square (isTransActionRel (𝔖Vec (suc (suc m))))
        (swapRel m x y v) (swapRel m x y w)
        (cons²Rel m x y {v} {w} r) (cons²Rel m y x {v} {w} r)
        (swapRel-nat m x y r))

  swap²Vec//𝔖 : (m : ℕ) (x y : A) (o : A ≀ 𝔖Action m)
    → swapVec//𝔖 m x y o ≡ sym (swapVec//𝔖 m y x o)
  swap²Vec//𝔖 m x y =
    GQ.elimProp (isTransActionRel (𝔖Vec m))
      (λ _ → squash// _ _ _ _)
      (λ v → compPath≡refl→≡sym
        (eq//∙ Rt (swapRel m x y v) (swapRel m y x v)
        ∙ ap GQ.eq// (swap²Rel m x y v)
        ∙ eq//-idem Rt (idRel _) (idRel-idem _)))
    where Rt = isTransActionRel (𝔖Vec (suc (suc m)))

  ⬡₌Vec//𝔖 : (m : ℕ) (x y z : A) (o : A ≀ 𝔖Action m)
    → consVec//𝔖 (suc (suc m)) x (consVec//𝔖 (suc m) y (consVec//𝔖 m z o))
    ≡ consVec//𝔖 (suc (suc m)) z (consVec//𝔖 (suc m) y (consVec//𝔖 m x o))
  ⬡₌Vec//𝔖 m x y z o =
    swapVec//𝔖 (suc m) x y (consVec//𝔖 m z o)
    ∙ ap (consVec//𝔖 (suc (suc m)) y) (swapVec//𝔖 m x z o)
    ∙ swapVec//𝔖 (suc m) y z (consVec//𝔖 m x o)

  ybVec//𝔖 : (m : ℕ) (x y z : A) (o : A ≀ 𝔖Action m)
    → ⬡₌Vec//𝔖 m x y z o
    ≡ ap (consVec//𝔖 (suc (suc m)) x) (swapVec//𝔖 m y z o)
      ∙ swapVec//𝔖 (suc m) x z (consVec//𝔖 m y o)
      ∙ ap (consVec//𝔖 (suc (suc m)) z) (swapVec//𝔖 m x y o)
  ybVec//𝔖 m x y z =
    GQ.elimProp (isTransActionRel (𝔖Vec m)) (λ _ → squash// _ _ _ _) (ybEq m x y z)

  hexVec//𝔖 : (m : ℕ) (x y z : A) (o : A ≀ 𝔖Action m)
    → Hexagon
        (swapVec//𝔖 (suc m) x y (consVec//𝔖 m z o))
        (ap (consVec//𝔖 (suc (suc m)) y) (swapVec//𝔖 m x z o))
        (swapVec//𝔖 (suc m) y z (consVec//𝔖 m x o))
        (ap (consVec//𝔖 (suc (suc m)) x) (swapVec//𝔖 m y z o))
        (swapVec//𝔖 (suc m) x z (consVec//𝔖 m y o))
        (ap (consVec//𝔖 (suc (suc m)) z) (swapVec//𝔖 m x y o))
  hexVec//𝔖 m x y z o = compPath→Hexagon (ybVec//𝔖 m x y z o)

  -- vectors up to 𝔖 are an action

  Vec//𝔖YBAct : YBAct A (Vec//𝔖 A)
  Vec//𝔖YBAct .YBAct._▸_ x (m , o) = suc m , consVec//𝔖 m x o
  Vec//𝔖YBAct .YBAct.σ x y (m , o) i = suc (suc m) , swapVec//𝔖 m x y o i
  Vec//𝔖YBAct .YBAct.σ² x y (m , o) i j = suc (suc m) , swap²Vec//𝔖 m x y o i j
  Vec//𝔖YBAct .YBAct.yb x y z (m , o) =
    hexagon
      (λ i → suc (suc (suc m)) , hexVec//𝔖 m x y z o .Hexagon.⬡₌ i)
      (λ i j → suc (suc (suc m)) , hexVec//𝔖 m x y z o .Hexagon.⬡₁ i j)
      (λ i j → suc (suc (suc m)) , hexVec//𝔖 m x y z o .Hexagon.⬡₂ i j)
  Vec//𝔖YBAct .YBAct.isGpd = isGroupoidΣ (isSet→isGroupoid isSetℕ) λ _ → squash//

  SList→Vec//𝔖 : SList A → Vec//𝔖 A
  SList→Vec//𝔖 xs = _⊳_ Vec//𝔖YBAct xs (zero , [ (λ ()) ])

  -- vectors to lists is equivariant

  Vec//𝔖→SList-hom : YBActHom Vec//𝔖YBAct SListYBAct Vec//𝔖→SList
  Vec//𝔖→SList-hom = sorry
    -- TODO: Vec//𝔖→SList is equivariant
    --  -▸: permute (↑ σ) (x ∷ v) ≡ ap (x ::_) (permute σ v), by GQ.elimSet
    --  -σ: permute s₀ is swap, by GQ.elimProp

  SList→Vec//𝔖→SList : (xs : SList A) → Vec//𝔖→SList (SList→Vec//𝔖 xs) ≡ xs
  SList→Vec//𝔖→SList = sorry
    -- TODO: round trip SList→Vec//𝔖→SList
    --  YBActHom-uniq: Vec//𝔖→SList ∘ SList→Vec//𝔖 and idfun are pointed homs out of SListYBAct

  Vec//𝔖→SList→Vec//𝔖 : (x : Vec//𝔖 A) → SList→Vec//𝔖 (Vec//𝔖→SList x) ≡ x
  Vec//𝔖→SList→Vec//𝔖 = sorry
    -- TODO: round trip Vec//𝔖→SList→Vec//𝔖
    --  SList→Vec//𝔖 ∘ Vec//𝔖→SList is the identity; by GQ.elimSet and SymElimProp
    --  relation case via -⊳ of ⊳-hom for Vec//𝔖YBAct

  SList≃Vec//𝔖 : SList A ≃ Vec//𝔖 A
  SList≃Vec//𝔖 = isoToEquiv (iso SList→Vec//𝔖 Vec//𝔖→SList Vec//𝔖→SList→Vec//𝔖 SList→Vec//𝔖→SList)
