module En.Sn.Stairs where

open import En.Prelude
open import En.Sn.Base
open import En.Sn.Presentation
open import En.Sn.Permutation
open FN
open import Cubical.Data.Nat.Order.Inductive using ( <ᵗsucm )
open import Cubical.HITs.PropositionalTruncation as ST using ( ∥_∥₁ ; ∣_∣₁ ; squash₁ )



open FS using (fzero ; fsuc ; finj)

module _ (n : ℕ) where

  enum : (k : FN.Fin n) → Sym n
  enum (zero , ϕ) = nil
  enum (suc k , ϕ) = enum (k , ψ) ++ [ k , ψ ] where ψ = <ᵗ-trans {k} {suc k} {n} (<ᵗsucm {k}) ϕ



infix 4 _↗_
_↗_ : {n : ℕ} (m : FS.Fin (suc n)) → (k : ℕ) → Sym ((suc n) + k)
_↗_ {n} fzero k = enum ((suc n) + k) (k , <ᵗ-+ {k} {n})
_↗_ {suc n} (FS.fsuc m) k = ↑ (_↗_ {n} m k)


apZero : {n : ℕ} → (σ : Sym n) → FS.Fin (suc n)
apZero σ = (–> (Sym→Aut σ)) FS.fzero

residue : {n : ℕ} → (m : FS.Fin (suc n)) → (k : sorry) → Sym sorry
residue = sorry

calc-ρ : {n : ℕ} → Sym (suc n) → ∥ Sym n ∥₁
calc-ρ {n} σ = sorry
  -- SymElimProp.elim
  --   (λ _ → ∥ Sym n ∥₁)
  --   ∣ nil ∣₁
  --   (λ { (0 , ϕ)     ρ' → ρ'
  --     ; (suc k , ϕ) ρ' → {!!}})
  --   (λ _ → squash₁)
  --   σ


  -- factorise : {n : ℕ} → (σ : Sym (suc n)) → Σ (Sym n) λ ρ → σ ≡ ↑ ρ ++ sorry -- {!0 ↗ (apZero σ .fst)!}
  -- factorise = sorry
