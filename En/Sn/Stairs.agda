module En.Sn.Stairs where

open import En.Prelude
open import Cubical.Data.Sum using (inl ; inr)
open import Cubical.HITs.PropositionalTruncation as PT using ( ∥_∥₁ )
open import En.GroupAction.Base using ( ◂Assoc )
open import En.Sn.Base
open import En.Sn.Properties
open import En.Sn.Presentation
open import En.Sn.Permutation
open FN hiding ( fzero ; fsuc )
open FS using ( fzero ; fsuc )

private
  variable
    n : ℕ

-- apply a word on a point

infixr 25 _!_
_!_ : Sym n → FS.Fin (suc n) → FS.Fin (suc n)
σ ! m = –> (Sym→Aut σ) m

!-++ : (σ ρ : Sym n) (m : FS.Fin (suc n)) → (σ ++ ρ) ! m ≡ ρ ! σ ! m
!-++ {n} σ ρ m = ◂Assoc (𝔖Action (suc n)) m σ ρ

!-↑-fzero : (σ : Sym n) → ↑ σ ! fzero ≡ fzero
!-↑-fzero =
  SymElimProp.elim (λ σ → ↑ σ ! fzero ≡ fzero)
    refl
    (λ k {σ} ϕ → ϕ)
    (λ σ → FS.isSetFin (↑ σ ! fzero) fzero)

!-↑-fsuc : (σ : Sym n) (m : FS.Fin (suc n)) → ↑ σ ! fsuc m ≡ fsuc (σ ! m)
!-↑-fsuc = sorry -- TODO: do more induction

-- stairs from 0

enum : FS.Fin (suc n) → Sym n
enum fzero = nil
enum {suc n} (fsuc m) = FN.fzero :: ↑ (enum m)

!-enum : (m : FS.Fin (suc n)) → enum m ! fzero ≡ m
!-enum fzero = refl
!-enum {suc n} (fsuc m) = !-↑-fsuc (enum m) fzero ∙ ap fsuc (!-enum m)

-- climb up from m to o

infix 40 _↗_ _↙_
_↗_ : FS.Fin (suc n) → FS.Fin (suc n) → Sym n
fzero ↗ m = enum m
fsuc m ↗ fzero = nil
_↗_ {suc n} (fsuc m) (fsuc o) = ↑ (m ↗ o)

-- climb down from m to o

_↙_ : FS.Fin (suc n) → FS.Fin (suc n) → Sym n
m ↙ o = rev (o ↗ m)

-- climb up or down

walk : FS.Fin (suc n) → FS.Fin (suc n) → Sym n
walk m o = m ↗ o ++ m ↙ o

private
  _ : _↗_ {3} 0 3 ≡ [ 0 ⨾ 1 ⨾ 2 ]
  _ = refl

  _ : _↙_ {3} 3 1 ≡ [ 2 ⨾ 1 ]
  _ = refl

  _ : walk {3} 1 3 ≡ [ 1 ⨾ 2 ]
  _ = refl

  _ : walk {3} 3 1 ≡ [ 2 ⨾ 1 ]
  _ = refl

  _ : _↗_ {3} 0 3 ! 0 ≡ 3
  _ = refl

!-walk : (m o : FS.Fin (suc n)) → walk m o ! m ≡ o
!-walk = sorry -- TODO

↗-refl : (m : FS.Fin (suc n)) → m ↗ m ≡ nil
↗-refl fzero = refl
↗-refl {suc n} (fsuc m) = ap ↑ (↗-refl m)

walk-via-fzero : (m o : FS.Fin (suc n)) → m ↙ fzero ++ fzero ↗ o ≡ walk m o
walk-via-fzero = sorry -- TODO

residual : Fin (suc n) → FS.Fin (suc (suc n)) → Sym n
residual = sorry -- TODO
