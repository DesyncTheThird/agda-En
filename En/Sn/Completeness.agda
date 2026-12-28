module En.Sn.Completeness where

open import En.Prelude
open import Cubical.Data.Sum using ( isEmbedding-inr )
open import Cubical.Functions.Embedding using ( isEmbedding→Inj )
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Functions.Embedding
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.SymmetricGroup
open import En.Prelude.Except
open import En.BAut.Base
open import En.UFin
open import En.LehmerCode
open import En.Sn.Base
open import En.Sn.Properties
open import En.Sn.Presentation
open import En.Sn.Permutation
open import En.Sn.Stairs
open FS using ( fzero ; fsuc )

private
  variable
    n : ℕ

fsuc-inj : (m o : FS.Fin n) → fsuc m ≡ fsuc o → m ≡ o
fsuc-inj = isEmbedding→Inj (isEmbedding-inr {A = Unit})

-- words with the same permutation are equal

factor-↑ : (σ : Sym (suc n)) → σ ! 0 ≡ 0 → ∥ Σ[ ρ ∈ Sym n ] σ ≡ ↑ ρ ∥₁
factor-↑ {n} σ ϕ =
  PT.map
    (λ (ρ , ψ) → ρ , ψ ∙ ap (↑ ρ ++_) (ap enum ϕ) ∙ ++-unit-r (↑ ρ))
    (factorise σ 0)

faithful : (σ : Sym n) → (∀ (m : FS.Fin (suc n)) → σ ! m ≡ m) → σ ≡ nil
faithful {zero} σ H =
  sym (isContrSym0 .snd σ)
faithful {suc n} σ H =
  PT.rec
    (trunc σ nil)
    (λ (ρ , ϕ) → ϕ ∙ ap ↑ (faithful ρ (λ m → fsuc-inj (ρ ! m) m (
      fsuc (ρ ! m) ≡⟨ sym (!-↑-fsuc ρ m) ⟩
      ↑ ρ ! fsuc m ≡⟨ sym (ap (λ σ → σ ! (fsuc m)) ϕ) ⟩
      σ ! fsuc m ≡⟨ H (fsuc m) ⟩
      fsuc m ∎))))
    (factor-↑ σ (H 0))

!-inj : (σ ρ : Sym n) → (∀ (m : FS.Fin (suc n)) → σ ! m ≡ ρ ! m) → σ ≡ ρ
!-inj {n} σ ρ H =
  σ                    ≡⟨ sym (++-unit-r σ) ⟩
  σ ++ nil             ≡⟨ ap (σ ++_) (sym (++-revl ρ)) ⟩
  σ ++ (rev ρ ++ ρ)    ≡⟨ ++-assoc σ (rev ρ) ρ ⟩
  (σ ++ rev ρ) ++ ρ    ≡⟨ ap (_++ ρ) (faithful (σ ++ rev ρ) ϕ) ⟩
  nil ++ ρ             ≡⟨ refl ⟩
  ρ ∎
  where
    ϕ : ∀ (m : FS.Fin (suc n)) → (σ ++ rev ρ) ! m ≡ m
    ϕ m =
      (σ ++ rev ρ) ! m ≡⟨ !-++ σ (rev ρ) m ⟩
      rev ρ ! σ ! m    ≡⟨ ap (rev ρ !_) (H m) ⟩
      rev ρ ! ρ ! m    ≡⟨ sym (!-++ ρ (rev ρ) m) ⟩
      (ρ ++ rev ρ) ! m ≡⟨ ap (λ σ → σ ! m) (++-revr ρ) ⟩
      nil ! m          ≡⟨ refl ⟩
      m ∎

-- every permutation has a word

Aut↓ : Aut (FS.Fin (suc n)) → Aut (FS.Fin n)
Aut↓ e = punchOutEquiv 0 ⁻¹ₑ ∙ₑ ∖-cong e 0 ∙ₑ punchOutEquiv (–> e 0)

word : Aut (FS.Fin (suc n)) → Sym n
word {zero} e = nil
word {suc n} e = ↑ (word (Aut↓ e)) ++ 0 ↗ (–> e 0)

private
  _ : word (Sym→Aut {2} [ 0 ⨾ 1 ⨾ 0 ]) ≡ [ 1 ⨾ 0 ⨾ 1 ]
  _ = refl

  _ : word (Sym→Aut {2} [ 1 ⨾ 0 ⨾ 1 ]) ≡ [ 1 ⨾ 0 ⨾ 1 ]
  _ = refl

private
  _ : _↗_ {9} 0 4 ! fsuc 5 ≡ 6
  _ = refl

  _ : punchIn {9} 4 5 ≡ 6
  _ = refl

!-↗-fsuc : (m : FS.Fin (suc n)) (o : FS.Fin n)
  → 0 ↗ m ! fsuc o ≡ punchIn m o
!-↗-fsuc fzero o = refl
!-↗-fsuc {suc n} (fsuc m) fzero =
  0 ↗ fsuc m ! fsuc fzero   ≡⟨ !-↑-fzero (0 ↗ m) ⟩
  fzero                     ≡⟨ refl ⟩
  punchIn (fsuc m) fzero ∎
!-↗-fsuc {suc n} (fsuc m) (fsuc o) =
  ↑ (0 ↗ m) ! fsuc (fsuc o) ≡⟨ !-↑-fsuc (0 ↗ m) (fsuc o) ⟩
  fsuc (0 ↗ m ! fsuc o)     ≡⟨ ap fsuc (!-↗-fsuc m o) ⟩
  fsuc (punchIn m o) ∎

!-word : (e : Aut (FS.Fin (suc n))) (m : FS.Fin (suc n)) → word e ! m ≡ –> e m
!-word {zero} e m =
  ap (λ e → –> e m) (isContrAutFin1 .snd e)

!-word {suc n} e fzero =
  (↑ ρ ++ 0 ↗ (–> e 0)) ! 0 ≡⟨ !-++ (↑ ρ) (0 ↗ –> e 0) 0 ⟩
  (0 ↗ (–> e 0)) ! ↑ ρ ! 0 ≡⟨ ap (0 ↗ –> e 0 !_) (!-↑-fzero ρ) ⟩
  (0 ↗ (–> e 0)) ! 0 ≡⟨ !-enum (–> e 0) ⟩
  –> e 0 ∎
  where ρ = word (Aut↓ e)

!-word {suc n} e (fsuc m) =
  (↑ ρ ++ 0 ↗ (–> e 0)) ! fsuc m
    ≡⟨ !-++ (↑ ρ) (0 ↗ –> e 0) (fsuc m) ⟩
  (0 ↗ (–> e 0)) ! ↑ ρ ! fsuc m
    ≡⟨ ap ((0 ↗ (–> e 0)) !_) (!-↑-fsuc ρ m) ⟩
  (0 ↗ (–> e 0)) ! fsuc (ρ ! m)
    ≡⟨ !-↗-fsuc (–> e 0) (ρ ! m) ⟩
  punchIn (–> e 0) (ρ ! m)
    ≡⟨ ap (punchIn (–> e 0)) ρ-! ⟩
  punchIn (–> e 0) (–> (Aut↓ e) m)
    ≡⟨ refl ⟩
  punchIn (–> e 0) (–> (punchOutEquiv 0 ⁻¹ₑ ∙ₑ ∖-cong e 0 ∙ₑ punchOutEquiv (–> e 0)) m)
    ≡⟨ refl ⟩
  punchIn (–> e 0) ((–> (∖-cong e 0 ∙ₑ punchOutEquiv (–> e 0)) ∘ –> (punchOutEquiv 0 ⁻¹ₑ)) m)
    ≡⟨ refl ⟩
  punchIn (–> e 0) ((–> (punchOutEquiv (–> e 0)) ∘ –> (∖-cong e 0) ∘ –> (punchOutEquiv 0 ⁻¹ₑ)) m)
    ≡⟨ refl ⟩
  punchIn (–> e 0) (–> (punchOutEquiv (–> e 0)) (–> (∖-cong e 0) (–> (punchOutEquiv 0 ⁻¹ₑ) m)))
    ≡⟨ refl ⟩
  punchIn (–> e 0) (–> (punchOutEquiv (–> e 0)) (–> (∖-cong e 0) (punchIn 0 m , punchIn-≢ 0 m)))
    ≡⟨ refl ⟩
  punchIn (–> e 0) (–> (punchOutEquiv (–> e 0)) ((–> e (punchIn 0 m)) , ψ))
    ≡⟨ refl ⟩
  punchIn (–> e 0) (punchOut (–> e 0) (–> e (punchIn 0 m)) ψ)
    ≡⟨ punchIn∘Out (–> e 0) (–> e (punchIn 0 m)) ψ ⟩
  –> e (punchIn 0 m)
    ≡⟨ refl ⟩
  –> e (fsuc m) ∎
  where
    ψ : ¬ –> e 0 ≡ –> e (punchIn 0 m)
    ψ ϕ = punchIn-≢ 0 m (isEmbedding→Inj (isEquiv→isEmbedding (e .snd)) 0 (punchIn 0 m) ϕ)
    ρ = word (Aut↓ e)
    ρ-! : ρ ! m ≡ –> (Aut↓ e) m
    ρ-! = !-word (Aut↓ e) m

Sym≃Aut : Sym n ≃ Aut (FS.Fin (suc n))
Sym≃Aut = isoToEquiv (iso Sym→Aut word (λ π → equivEq (funExt (!-word π))) (λ σ → !-inj (word (Sym→Aut σ)) σ (!-word (Sym→Aut σ))))

Cox≃Aut : GroupEquiv (CoxeterGroup n) (FinSymGroup (suc n))
Cox≃Aut .fst = Sym≃Aut
Cox≃Aut .snd = Sym→AutHom .snd

𝔖≃Aut : GroupEquiv (𝔖 n) (FinSymGroup n)
𝔖≃Aut {zero} .fst = isoToEquiv (iso (λ _ → idEquiv _) (λ _ → tt) (λ x → isContrAutFin0 .snd x) λ x → isContrUnit .snd x)
𝔖≃Aut {zero} .snd .IsGroupHom.pres· x y = equivEq refl
𝔖≃Aut {zero} .snd .IsGroupHom.pres1 = refl
𝔖≃Aut {zero} .snd .IsGroupHom.presinv x = equivEq refl
𝔖≃Aut {suc n} = Cox≃Aut {n}

-- the elusive 𝔫𝔣
𝔫𝔣 : Sym n → Sym n
𝔫𝔣 = (<– Sym≃Aut) ∘ (–> Sym≃Aut)

private
  _ : 𝔫𝔣 {9} [ 1 ⨾ 4 ⨾ 6 ⨾ 7 ⨾ 4 ⨾ 1 ] ≡ [ 6 ⨾ 7 ]
  _ = refl
