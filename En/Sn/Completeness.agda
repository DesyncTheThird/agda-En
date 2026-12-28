module En.Sn.Completeness where

open import En.Prelude
open import Cubical.Data.Sum using ( isEmbedding-inr )
open import Cubical.Data.Unit using ( Unit )
open import Cubical.Functions.Embedding using ( isEmbedding→Inj )
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.SymmetricGroup
open import En.Prelude.Except
open import En.BAut.Base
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
      fsuc (ρ ! m) ≡⟨ sorry ⟩
      ↑ ρ ! fsuc m ≡⟨ sorry ⟩
      σ ! fsuc m ≡⟨ sorry ⟩
      fsuc m ∎))))
    (factor-↑ σ (H 0))

!-inj : (σ ρ : Sym n) → (∀ (m : FS.Fin (suc n)) → σ ! m ≡ ρ ! m) → σ ≡ ρ
!-inj {n} σ ρ H =
  σ ≡⟨ sorry ⟩
  σ ++ nil ≡⟨ sorry ⟩
  σ ++ (rev ρ ++ ρ) ≡⟨ sorry ⟩
  (σ ++ rev ρ) ++ ρ ≡⟨ sorry ⟩
  ρ ∎
  where
    ϕ : ∀ (m : FS.Fin (suc n)) → (σ ++ rev ρ) ! m ≡ m
    ϕ m =
      (σ ++ rev ρ) ! m ≡⟨ sorry ⟩
      rev ρ ! σ ! m ≡⟨ sorry ⟩
      rev ρ ! ρ ! m ≡⟨ sorry ⟩
      (ρ ++ rev ρ) ! m ≡⟨ sorry ⟩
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

!-↗-fsuc : (m : FS.Fin (suc n)) (o : FS.Fin n) → 0 ↗ m ! fsuc o ≡ punchIn m o
!-↗-fsuc fzero o = sorry
!-↗-fsuc {suc n} (fsuc m) fzero = sorry
!-↗-fsuc {suc n} (fsuc m) (fsuc o) =
  ↑ (0 ↗ m) ! fsuc (fsuc o) ≡⟨ sorry ⟩
  fsuc (0 ↗ m ! fsuc o) ≡⟨ sorry ⟩
  fsuc (punchIn m o) ∎

!-word : (e : Aut (FS.Fin (suc n))) (m : FS.Fin (suc n)) → word e ! m ≡ –> e m
!-word {zero} e m = sorry
!-word {suc n} e fzero =
  (↑ (word (Aut↓ e)) ++ 0 ↗ (–> e 0)) ! 0 ≡⟨ sorry ⟩
  –> e 0 ∎
!-word {suc n} e (fsuc m) =
  (↑ (word (Aut↓ e)) ++ 0 ↗ (–> e 0)) ! fsuc m ≡⟨ sorry ⟩
  punchIn (–> e 0) (–> (Aut↓ e) m) ≡⟨ sorry ⟩
  –> e (fsuc m) ∎

Sym≃Aut : GroupEquiv (CoxeterGroup n) (FinSymGroup (suc n))
Sym≃Aut .fst = isoToEquiv (iso Sym→Aut word
  (λ e → equivEq (funExt (!-word e)))
  (λ σ → !-inj (word (Sym→Aut σ)) σ (!-word (Sym→Aut σ))))
Sym≃Aut .snd = Sym→AutHom .snd
