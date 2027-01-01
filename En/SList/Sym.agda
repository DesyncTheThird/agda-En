module En.SList.Sym where

open import En.Prelude hiding ( _·_ )
open FN hiding ( fzero ; fsuc ; FinVec )
open FS using ( fzero ; fsuc )
import Cubical.Data.Sum as ⊎
import Cubical.Data.Empty as ⊥
open import Cubical.HITs.GroupoidQuotients as GQ using ( _//_ ; [_] ; eq// ; comp// ; squash// )
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import En.SList.Base
open import En.Sn.Base hiding ( nil ; _::_ ; [_] )
open import En.Sn.Properties
open import Cubical.Algebra.Group.MorphismProperties using ( makeIsGroupHom )
import En.Sn.Base as Sn
open import En.Sn.Permutation
open import En.Sn.Presentation using ( ↑ ; ↑Hom )
open import En.GroupAction.Base
open import En.GroupoidQuotients.Properties using ( eq//-idem )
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

private
  module 𝔖 {m : ℕ} where
    open GroupStr (𝔖 m .snd) public
    open Action (𝔖Action m) public

  open 𝔖 using ( _◂_ )

-- shift up

↑𝔖Hom : (m : ℕ) → GroupHom (𝔖 m) (𝔖 (suc m))
↑𝔖Hom zero .fst _ = Sym.nil
↑𝔖Hom zero .snd = makeIsGroupHom λ _ _ → refl
↑𝔖Hom (suc n) = ↑Hom

↑𝔖 : (m : ℕ) → ⟨ 𝔖 m ⟩ → ⟨ 𝔖 (suc m) ⟩
↑𝔖 m = ↑𝔖Hom m .fst

↑↑-comm : {n : ℕ} (σ : Sym n) → 0 Sym.:: ↑ (↑ σ) ≡ ↑ (↑ σ) ++ Sn.[ 0 ]
↑↑-comm σ = sorry

module _ {A : Type ℓ} where

  -- vectors as lists

  FinVec→SList : {n : ℕ} → FinVec A n → SList A
  FinVec→SList {zero} v = nil
  FinVec→SList {suc n} v = v 0 :: FinVec→SList (v ∘ fsuc)

  -- pointwise equal vectors are equal lists

  FinVec→SList≡ : {m : ℕ} {v w : FinVec A m}
    → ((x : FS.Fin m) → v x ≡ w x) → FinVec→SList v ≡ FinVec→SList w
  FinVec→SList≡ H = ap FinVec→SList (funExt H)

  FinVec→SList≡-∙ : {m : ℕ} {u v w : FinVec A m}
    (H : (x : FS.Fin m) → u x ≡ v x) (H' : (x : FS.Fin m) → v x ≡ w x)
    → FinVec→SList≡ (λ x → H x ∙ H' x) ≡ FinVec→SList≡ H ∙ FinVec→SList≡ H'
  FinVec→SList≡-∙ H H' = ap-∙ FinVec→SList (funExt H) (funExt H')

  -- generators act by swaps

  swapAt : {n : ℕ} (k : Fin n) (u : FinVec A (suc n)) → FinVec→SList u ≡ FinVec→SList (u ∘ τ {n} k)
  swapAt {zero} (_ , ())
  swapAt {suc n} (zero , _) u = swap (u 0) (u 1) (FinVec→SList (u ∘S fsuc ∘S fsuc))
  swapAt {suc n} (suc k , φ) u = ap (u 0 ::_) (swapAt {n} (k , φ) (u ∘ fsuc))

  swapAt-cancel : {n : ℕ} (k : Fin n) (u : FinVec A (suc n))
    → Triangle₀₁₂₀
        (swapAt k u ∙ swapAt k (u ∘ τ k))
        (FinVec→SList≡ (λ x → ap u (τInvol k x)))
        refl
  swapAt-cancel {zero} (_ , ())
  swapAt-cancel {suc n} (zero , _) u =
    △₀₁₂₀→△∙ (□-inv (swap x y xs) refl □∙₁⬭ sym (swap² x y xs))
    where
      x = u 0
      y = u 1
      xs = FinVec→SList (u ∘S fsuc ∘S fsuc)
  swapAt-cancel {suc n} (suc k , φ) u =
    □-ap (u 0 ::_) (swapAt-cancel (k , φ) (u ∘ fsuc)) □∙₀⬭
      ap-∙ (u 0 ::_) (swapAt (k , φ) (u ∘ fsuc)) (swapAt (k , φ) (u ∘ fsuc ∘ τ (k , φ)))

  swapAt-comm : {n : ℕ} (k l : Fin n) (ψ : suc (k .fst) <ᵗ l .fst) (u : FinVec A (suc n))
    → Triangle₀₁₂₀
        (swapAt k u ∙ swapAt l (u ∘ τ k))
        (FinVec→SList≡ (λ x → ap u (τComm k l ψ x)))
        (swapAt l u ∙ swapAt k (u ∘ τ l))
  swapAt-comm {zero} (_ , ())
  swapAt-comm {suc n} (zero , _) (zero , _) ()
  swapAt-comm {suc n} (zero , _) (suc zero , _) ()
  swapAt-comm {suc zero} (zero , _) (suc (suc l) , ()) ψ u
  swapAt-comm {suc (suc n)} (zero , _) (suc (suc l) , φ₂) ψ u =
    homotopyNatural (swap (u 0) (u 1)) (swapAt (l , φ₂) (u ∘S fsuc ∘S fsuc))
  swapAt-comm {suc n} (suc k , _) (zero , _) ()
  swapAt-comm {suc (suc n)} (suc k , φ₁) (suc l , φ₂) ψ u =
    □-ap (u 0 ::_) (swapAt-comm (k , φ₁) (l , φ₂) ψ (u ∘ fsuc)) □∙₀⬭
      ap-∙ (u 0 ::_) (swapAt (k , φ₁) (u ∘ fsuc))
        (swapAt (l , φ₂) (u ∘ fsuc ∘ τ (k , φ₁))) □∙₂⬭
      ap-∙ (u 0 ::_) (swapAt (l , φ₂) (u ∘ fsuc))
        (swapAt (k , φ₁) (u ∘ fsuc ∘ τ (l , φ₂)))

  swapAt-braid : {n : ℕ} (k l : Fin n) (δ : suc (k .fst) ≡ l .fst) (u : FinVec A (suc n))
    → Triangle₀₁₂₀
        (swapAt l u ∙ swapAt k (u ∘ τ l) ∙ swapAt l (u ∘ τ l ∘ τ k))
        (FinVec→SList≡ (λ x → ap u (τBraid k l δ x)))
        (swapAt k u ∙ swapAt l (u ∘ τ k) ∙ swapAt k (u ∘ τ k ∘ τ l))
  swapAt-braid {zero} (_ , ())
  swapAt-braid {suc n} (zero , _) (zero , _) δ = ⊥.rec (snotz δ)
  swapAt-braid {suc n} (zero , _) (suc (suc l) , _) δ = ⊥.rec (znots (injSuc δ))
  swapAt-braid {suc zero} (zero , _) (suc zero , ()) δ u
  swapAt-braid {suc (suc n)} (zero , _) (suc zero , _) δ u =
    sym (⬡→⬡∙
      (SList-hexagon (u 0) (u 1) (u 2) (FinVec→SList (u ∘S fsuc ∘S fsuc ∘S fsuc))))
  swapAt-braid {suc n} (suc k , _) (zero , _) δ = ⊥.rec (snotz δ)
  swapAt-braid {suc n} (suc k , φ₁) (suc l , φ₂) δ u =
    □-ap (x ::_) (swapAt-braid (k , φ₁) (l , φ₂) (injSuc δ) (u ∘ fsuc)) □∙₀⬭
      ap-∙³ (swapAt (l , φ₂) (u ∘ fsuc)) (swapAt (k , φ₁) (u ∘ fsuc ∘ τ (l , φ₂)))
        (swapAt (l , φ₂) (u ∘ fsuc ∘ τ (l , φ₂) ∘ τ (k , φ₁))) □∙₂⬭
      ap-∙³ (swapAt (k , φ₁) (u ∘ fsuc)) (swapAt (l , φ₂) (u ∘ fsuc ∘ τ (k , φ₁)))
        (swapAt (k , φ₁) (u ∘ fsuc ∘ τ (k , φ₁) ∘ τ (l , φ₂)))
    where
      x = u 0
      ap-∙³ : {a b c d : SList A} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
        → ap (x ::_) (p ∙ q ∙ r) ≡ ap (x ::_) p ∙ ap (x ::_) q ∙ ap (x ::_) r
      ap-∙³ p q r = ap-∙ (x ::_) p (q ∙ r) ∙ ap (ap (x ::_) p ∙_) (ap-∙ (x ::_) q r)

  -- relabellings are unique

  reindex : {m : ℕ} {g h : FS.Fin m → FS.Fin m} (v : FinVec A m) (e e' : g ≡ h)
    {x : SList A} {p : x ≡ FinVec→SList (v ∘ g)} {q : x ≡ FinVec→SList (v ∘ h)}
    → Triangle₀₁₂₀ p (λ i → FinVec→SList (v ∘ e i)) q
    → Triangle₀₁₂₀ p (λ i → FinVec→SList (v ∘ e' i)) q
  reindex {g = g} {h} v e e' {x} {p} {q} =
    tpt (λ e → Triangle₀₁₂₀ p (λ i → FinVec→SList (v ∘ e i)) q)
      (isSetΠ (λ _ → FS.isSetFin) g h e e')

  -- words act by paths

  opaque
    permute : {n : ℕ} (σ : Sym n) (v : FinVec A (suc n))
      → FinVec→SList v ≡ FinVec→SList (v ∘ –> (Sym→Aut σ))
    permute {n} =
      SymElimSet.elim P (λ v → refl) (λ k {σ} f v → f v ∙ swapAt k (v ∘ –> (Sym→Aut σ)))
        (λ k {σ} f i v →
          let w = v ∘ –> (Sym→Aut σ) in
          reindex v
            (λ j x → –> (Sym→Aut σ) (τInvol k x j))
            (λ j → –> (Sym→Aut (cancel k σ j)))
            (⬭refl₀₁₁₀ (f v) □∙₁□ swapAt-cancel k w □∙₀⬭
              assoc (f v) (swapAt k w) (swapAt k (w ∘ τ k)) □∙₂⬭
              sym (rUnit (f v)))
            i)
        (λ k l ψ {σ} f i v →
          let w = v ∘ –> (Sym→Aut σ) in
          reindex v
            (λ j x → –> (Sym→Aut σ) (τComm k l ψ x j))
            (λ j → –> (Sym→Aut (comm k l ψ σ j)))
            (⬭refl₀₁₁₀ (f v) □∙₁□ swapAt-comm k l ψ w □∙₀⬭
              assoc (f v) (swapAt k w) (swapAt l (w ∘ τ k)) □∙₂⬭
              assoc (f v) (swapAt l w) (swapAt k (w ∘ τ l)))
            i)
        (λ k l δ {σ} f i v →
          let w = v ∘ –> (Sym→Aut σ)
              p₁ = swapAt l w
              p₂ = swapAt k (w ∘ τ l)
              p₃ = swapAt l (w ∘ τ l ∘ τ k)
              q₁ = swapAt k w
              q₂ = swapAt l (w ∘ τ k)
              q₃ = swapAt k (w ∘ τ k ∘ τ l)
          in
          reindex v
            (λ j x → –> (Sym→Aut σ) (τBraid k l δ x j))
            (λ j → –> (Sym→Aut (braid k l δ σ j)))
            (⬭refl₀₁₁₀ (f v) □∙₁□ swapAt-braid k l δ w □∙₀⬭
              (assoc (f v) p₁ (p₂ ∙ p₃) ∙ assoc (f v ∙ p₁) p₂ p₃) □∙₂⬭
              (assoc (f v) q₁ (q₂ ∙ q₃) ∙ assoc (f v ∙ q₁) q₂ q₃))
            i)
        (λ σ → isSetΠ λ v → is-groupoid (FinVec→SList v) (FinVec→SList (v ∘ –> (Sym→Aut σ))))
      where
        P : Sym n → Type ℓ
        P σ = (v : FinVec A (suc n)) → FinVec→SList v ≡ FinVec→SList (v ∘ –> (Sym→Aut σ))

  permute-nat : {n : ℕ} (σ : Sym n) {v w : FinVec A (suc n)} (H : (x : FS.Fin (suc n)) → v x ≡ w x)
    → FinVec→SList≡ (H ∘ –> (Sym→Aut σ)) ∙ sym (permute σ w)
    ≡ sym (permute σ v) ∙ FinVec→SList≡ H
  permute-nat σ H = sym (homotopyNatural (λ v → sym (permute σ v)) (funExt H))

  opaque
    unfolding permute
    permute-++ : {n : ℕ} (σ ρ : Sym n) (v : FinVec A (suc n))
      → Triangle₀₁₂₀
          (permute (σ ++ ρ) v)
          (FinVec→SList≡ (λ x → ap v (𝔖.◂Assoc {suc n} x σ ρ)))
          (permute ρ v ∙ permute σ (v ∘ –> (Sym→Aut ρ)))
    permute-++ {n} σ ρ v =
      SymElimProp.elim T
        (reindex v refl (e Sym.nil) (rUnit (permute ρ v)))
        (λ k {σ} ih → reindex v (λ i → e σ i ∘ τ k) (e (k Sym.:: σ))
          (ih □∙₁□ (λ i → swapAt k (v ∘ e σ i)) □∙₂⬭
            sym (assoc (permute ρ v) (permute σ (v ∘ –> (Sym→Aut ρ)))
              (swapAt k (v ∘ –> (Sym→Aut ρ) ∘ –> (Sym→Aut σ))))))
        (λ σ → isOfHLevelPathP' 1
          (is-groupoid (FinVec→SList v) (FinVec→SList (v ∘ –> (Sym→Aut ρ) ∘ –> (Sym→Aut σ))))
          (permute (σ ++ ρ) v) (permute ρ v ∙ permute σ (v ∘ –> (Sym→Aut ρ))))
        σ
      where
        e : (σ : Sym n) → –> (Sym→Aut (σ ++ ρ)) ≡ –> (Sym→Aut ρ) ∘ –> (Sym→Aut σ)
        e σ i x = 𝔖.◂Assoc {suc n} x σ ρ i

        T : Sym n → Type ℓ
        T σ =
          Triangle₀₁₂₀
            (permute (σ ++ ρ) v)
            (λ i → FinVec→SList (v ∘ e σ i))
            (permute ρ v ∙ permute σ (v ∘ –> (Sym→Aut ρ)))

  -- vectors up to the coxeter group as lists

  FinVecRel : {m : ℕ} → FinVec A m → FinVec A m → Type ℓ
  FinVecRel {m} = WreathRel (𝔖Action m) A

  isTransFinVecRel : {m : ℕ} → BinaryRelation.isTrans (FinVecRel {m})
  isTransFinVecRel {m} = isTransWreathRel (𝔖Action m) A

  FinVecRel→Path : (m : ℕ) {v w : FinVec A m}
    → FinVecRel v w → FinVec→SList v ≡ FinVec→SList w
  FinVecRel→Path zero _ = refl
  FinVecRel→Path (suc n) {w = w} (σ , H) = FinVec→SList≡ H ∙ sym (permute σ w)

  FinVecRel→Path-comp : (m : ℕ) {u v w : FinVec A m}
    (r : FinVecRel u v) (s : FinVecRel v w)
    → Triangle₀₁₂₀
        (FinVecRel→Path m {u} {v} r)
        (FinVecRel→Path m {v} {w} s)
        (FinVecRel→Path m {u} {w} (isTransFinVecRel {m} u v w r s))
  FinVecRel→Path-comp zero _ _ = refl
  FinVecRel→Path-comp (suc n) {u} {v} {w} (σ , H) (σ' , H') = △∙→△₀₁₂₀ (sym γ)
    where
      L = FinVec→SList≡
      α = λ (x : FS.Fin (suc n)) → 𝔖.◂Assoc {suc n} x σ σ'
      w' = w ∘ –> (Sym→Aut σ') ∘ –> (Sym→Aut σ)
      β = λ (x : FS.Fin (suc n)) → H' (–> (Sym→Aut σ) x)
      p₁ = permute σ v
      p₂ = permute σ (w ∘ –> (Sym→Aut σ'))
      p₃ = permute σ' w
      γ =
        FinVec→SList≡ {w = λ x → w (α x i0)} (λ x → H x ∙ β x ∙ sym (ap w (α x)))
          ∙ sym (permute (σ ++ σ') w)
          ≡⟨ (λ i →
              FinVec→SList≡ {w = λ x → w (α x i)} (λ x → H x ∙ β x ∙ λ j → w (α x (i ∨ ~ j)))
                ∙ sym (permute-++ σ σ' w i)) ⟩
        FinVec→SList≡ {w = w'} (λ x → H x ∙ β x ∙ refl) ∙ sym (p₃ ∙ p₂)
          ≡⟨ ap₂ _∙_
              (ap (FinVec→SList≡ {w = w'}) (funExt λ x → ap (H x ∙_) (sym (rUnit (β x))))
                ∙ FinVec→SList≡-∙ {w = w'} H β)
              (sym-∙ p₃ p₂) ⟩
        (L H ∙ L β) ∙ sym p₂ ∙ sym p₃
          ≡⟨ sym (assoc (L H) (L β) (sym p₂ ∙ sym p₃))
            ∙ ap (L H ∙_)
                (assoc (L β) (sym p₂) (sym p₃)
                  ∙ ap (_∙ sym p₃) (permute-nat σ H')
                  ∙ sym (assoc (sym p₁) (L H') (sym p₃)))
            ∙ assoc (L H) (sym p₁) (L H' ∙ sym p₃) ⟩
        (L H ∙ sym p₁) ∙ L H' ∙ sym p₃
          ∎

  Vec//𝔖→SList : Vec//𝔖 A → SList A
  Vec//𝔖→SList (m , v) =
    GQ.rec (isTransFinVecRel {m})
      is-groupoid
      FinVec→SList
      (FinVecRel→Path m)
      (FinVecRel→Path-comp m)
      v

  -- permutations as paths

  perm// : {m : ℕ} (σ : ⟨ 𝔖 m ⟩) (w : FinVec A m)
    → Path (A ≀ 𝔖Action m) [ (λ x → w (x ◂ σ)) ] [ w ]
  perm// σ w = eq// (σ , λ _ → refl)

  perm//-≡ : {m : ℕ} {σ ρ : ⟨ 𝔖 m ⟩} (p : σ ≡ ρ) (w : FinVec A m)
    → Triangle₀₂₂₁ (λ i → [ (λ x → w (x ◂ p i)) ]) (perm// ρ w) (perm// σ w)
  perm//-≡ p w i = perm// (p i) w

  eq//-split : {m : ℕ} {v w : FinVec A m} (σ : ⟨ 𝔖 m ⟩) (H : (x : FS.Fin m) → v x ≡ w (x ◂ σ))
    → Triangle₀₂₂₁ (λ i → [ (λ x → H x i) ]) (perm// σ w) (eq// (σ , H))
  eq//-split σ H i = eq// (σ , λ x j → H x (i ∨ j))

  perm//-nil : {n : ℕ} (w : FinVec A (suc n)) → perm// {suc n} Sym.nil w ≡ refl
  perm//-nil {n} w =
    eq//-idem {Rt = isTransFinVecRel {suc n}} (Sn.nil , λ _ → refl)
      (ΣPathP (refl , funExt H≡))
    where
      H≡ : (x : FS.Fin (suc n)) → refl ∙ refl ∙ ap w (sym (𝔖.◂Assoc {suc n} x Sn.nil Sn.nil)) ≡ refl
      H≡ x =
        refl ∙ refl ∙ ap w (sym α)
          ≡⟨ sym (lUnit (refl ∙ ap w (sym α))) ⟩
        refl ∙ ap w (sym α)
          ≡⟨ sym (lUnit (ap w (sym α))) ⟩
        ap w (sym α)
          ≡⟨ ap (ap w ∘ sym) (sym (rUnit refl)) ⟩
        refl
          ∎
        where
          α = ◂Assoc (𝔖Action (suc n)) x Sn.nil Sn.nil

  perm//-· : {m : ℕ} (σ ρ : ⟨ 𝔖 m ⟩) (w : FinVec A m)
    → Triangle₀₂₂₁ (λ i → [ (λ x → w (◂Assoc (𝔖Action m) x σ ρ i)) ])
        (perm// σ (λ x → w (x ◂ ρ)) ∙ perm// ρ w) (perm// (𝔖._·_ m σ ρ) w)
  perm//-· σ ρ w = sorry

  -- cons

  -- consVec : {m : ℕ} → A → FinVec A m → FinVec A (suc m)
  -- consVec x v = ⊎.rec (λ _ → x) v

  -- consVec-η : {m : ℕ} (v : FinVec A (suc m)) → consVec (v 0) (v ∘ fsuc) ≡ v
  -- consVec-η v = sorry

  -- consVec-↑ : {m : ℕ} (x : A) (σ : ⟨ 𝔖 m ⟩) (w : FinVec A m) (y : FS.Fin (suc m))
  --   → consVec x (λ z → w (z ◂ σ)) y ≡ consVec x w (y ◂ ↑𝔖 m σ)
  -- consVec-↑ x σ w y = sorry

  -- consRel : {m : ℕ} (x : A) (v w : FinVec A m)
  --   → WreathRel (𝔖Action m) A v w → WreathRel (𝔖Action (suc m)) A (consVec x v) (consVec x w)
  -- consRel {m} x v w (σ , H) .fst = ↑𝔖 m σ
  -- consRel {m} x v w (σ , H) .snd y = sorry

  -- consRel-∙ : {m : ℕ} (x : A) (u v w : FinVec A m)
  --   (r : WreathRel (𝔖Action m) A u v) (s : WreathRel (𝔖Action m) A v w)
  --   → consRel x u w (isTransWreathRel (𝔖Action m) A u v w r s)
  --   ≡ isTransWreathRel (𝔖Action (suc m)) A (consVec x u) (consVec x v) (consVec x w)
  --       (consRel x u v r) (consRel x v w s)
  -- consRel-∙ x u v w r s = sorry

  -- consVec//𝔖 : (m : ℕ) → A → A ≀ 𝔖Action m → A ≀ 𝔖Action (suc m)
  -- consVec//𝔖 m x =
  --   GQ.rec (isTransWreathRel (𝔖Action m) A)
  --     squash//
  --     (λ v → [ consVec x v ])
  --     (λ {v} {w} r → eq// (consRel x v w r))
  --     (λ {u} {v} {w} r s →
  --       comp// {a = consVec x u} {consVec x v} {consVec x w} (consRel x u v r) (consRel x v w s) ▷
  --         ap eq// (sym (consRel-∙ x u v w r s)))

  -- -- cells at a fixed length

  -- swapRel : {m : ℕ} (x y : A) (v : FinVec A m)
  --   → WreathRel (𝔖Action (suc (suc m))) A (consVec x (consVec y v)) (consVec y (consVec x v))
  -- swapRel x y v .fst = Sn.[ 0 ]
  -- swapRel x y v .snd fzero = refl
  -- swapRel x y v .snd (fsuc fzero) = refl
  -- swapRel x y v .snd (fsuc (fsuc z)) = refl

  -- opaque
  --   σ// : {m : ℕ} (x y : A) (q : A ≀ 𝔖Action m)
  --     → consVec//𝔖 (suc m) x (consVec//𝔖 m y q) ≡ consVec//𝔖 (suc m) y (consVec//𝔖 m x q)
  --   σ// {m} x y =
  --     GQ.elimSet (isTransWreathRel (𝔖Action m) A)
  --       (λ q → squash//
  --         (consVec//𝔖 (suc m) x (consVec//𝔖 m y q))
  --         (consVec//𝔖 (suc m) y (consVec//𝔖 m x q)))
  --       (λ v → eq// (swapRel x y v))
  --       (λ r → sorry)

  --   σ²// : {m : ℕ} (x y : A) (q : A ≀ 𝔖Action m) → σ// y x q ≡ sym (σ// x y q)
  --   σ²// {m} x y =
  --     GQ.elimProp (isTransWreathRel (𝔖Action m) A)
  --       (λ q → squash//
  --         (consVec//𝔖 (suc m) y (consVec//𝔖 m x q))
  --         (consVec//𝔖 (suc m) x (consVec//𝔖 m y q))
  --         (σ// y x q) (sym (σ// x y q)))
  --       (λ v → sorry)

  --   yb// : {m : ℕ} (x y z : A) (q : A ≀ 𝔖Action m)
  --     → Hexagon
  --         (σ// x y (consVec//𝔖 m z q))
  --         (ap (consVec//𝔖 (suc (suc m)) y) (σ// x z q))
  --         (σ// y z (consVec//𝔖 m x q))
  --         (ap (consVec//𝔖 (suc (suc m)) z) (σ// x y q))
  --         (σ// x z (consVec//𝔖 m y q))
  --         (ap (consVec//𝔖 (suc (suc m)) x) (σ// y z q))
  --   yb// {m} x y z =
  --     GQ.elimProp (isTransWreathRel (𝔖Action m) A)
  --       (λ _ → isGroupoid→isPropHexagon squash//)
  --       (λ v → sorry)

  -- -- vectors up to the coxeter group are a yang–baxter action

  -- Vec//𝔖YBAct : YBAct A (Vec//𝔖 A)
  -- Vec//𝔖YBAct .YBAct._▸_ x (m , q) = suc m , consVec//𝔖 m x q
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
  --       (FinVec→SList≡ (consVec-↑ {suc n} x σ w))
  --       (permute (↑𝔖 (suc n) σ) (consVec x w))
  -- permute-↑ x σ w = sorry

  -- Vec//𝔖→SListHom : YBActHom Vec//𝔖YBAct SListYBAct Vec//𝔖→SList
  -- Vec//𝔖→SListHom .-▸ x (m , q) =
  --   GQ.elimSet (isTransWreathRel (𝔖Action m) A)
  --     {B = λ q → Vec//𝔖→SList (suc m , consVec//𝔖 m x q) ≡ x :: Vec//𝔖→SList (m , q)}
  --     (λ q → is-groupoid (Vec//𝔖→SList (suc m , consVec//𝔖 m x q)) (x :: Vec//𝔖→SList (m , q)))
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
  --     → Square (agree (u ∘ –> (Sym→Aut σ))) (agree u)
  --         (λ i → f (suc n , perm// {suc n} σ u i))
  --         (λ i → g (suc n , perm// {suc n} σ u i))
  --   agree-perm σ u = sorry

  --   agree-rel : (m : ℕ) {v w : FinVec A m} (r : WreathRel (𝔖Action m) A v w)
  --     → Square (agree v) (agree w) (λ i → f (m , eq// r i)) (λ i → g (m , eq// r i))
  --   agree-rel m r = sorry

  --   Vec//𝔖-hom≡ : (x : Vec//𝔖 A) → f x ≡ g x
  --   Vec//𝔖-hom≡ (m , q) =
  --     GQ.elimSet (isTransWreathRel (𝔖Action m) A)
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
