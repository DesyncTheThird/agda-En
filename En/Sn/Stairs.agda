module En.Sn.Stairs where

open import En.Prelude
open import Cubical.Data.Sum using (inl ; inr)
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Morphisms
open import En.GroupAction.Right.Base using ( ◂Assoc )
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

!-τ : (k : Fin n) (m : FS.Fin (suc n)) → [ k ] ! m ≡ τ k m
!-τ _ _ = refl

private
  ρ01 ρ10 : Sym 1
  ρ01 = nil
  ρ10 = [ 0 ]

  σ012 σ102 σ120 σ021 σ201 σ210 : Sym 2
  σ012 = nil
  σ102 = [ 0 ]
  σ120 = [ 0 ⨾ 1 ]
  σ021 = [ 1 ]
  σ201 = [ 1 ⨾ 0 ]
  σ210 = [ 1 ⨾ 0 ⨾ 1 ]

  _ : σ120 ! 0 ≡ 2
  _ = refl

  _ : σ120 ! 1 ≡ 0
  _ = refl

  _ : σ120 ! 2 ≡ 1
  _ = refl

!-++ : (σ ρ : Sym n) (m : FS.Fin (suc n)) → (σ ++ ρ) ! m ≡ ρ ! σ ! m
!-++ {n} σ ρ m = ◂Assoc (𝔖Action (suc n)) m σ ρ

!-↑-fzero : (σ : Sym n) → ↑ σ ! 0 ≡ 0
!-↑-fzero =
  SymElimProp.elim (λ σ → ↑ σ ! 0 ≡ 0)
    refl
    (λ k {σ} ϕ → ϕ)
    (λ σ → FS.isSetFin (↑ σ ! 0) 0)

!-↑-fsuc : (σ : Sym n) (m : FS.Fin (suc n)) → ↑ σ ! fsuc m ≡ fsuc (σ ! m)
!-↑-fsuc {n} =
  SymElimProp.elim (λ (σ : Sym n) → (m : FS.Fin (suc n)) → ↑ σ ! fsuc m ≡ fsuc (σ ! m))
    (λ m → refl)
    (λ k {σ} H m → H (τ k m))
    (λ σ → isPropΠ (λ m → FS.isSetFin (↑ σ ! fsuc m) (fsuc (σ ! m))))

-- stairs from 0

enum : FS.Fin (suc n) → Sym n
enum fzero = nil
enum {suc n} (fsuc m) = 0 :: ↑ (enum m)

!-enum : (m : FS.Fin (suc n)) → enum m ! 0 ≡ m
!-enum fzero = refl
!-enum {suc n} (fsuc m) = !-↑-fsuc (enum m) 0 ∙ ap fsuc (!-enum m)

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

  _ : 0 ↗ 0 ≡ σ012
  _ = refl

  _ : 0 ↗ 1 ≡ σ102
  _ = refl

  _ : 0 ↗ 2 ≡ σ120
  _ = refl

  _ : 1 ↗ 2 ≡ σ021
  _ = refl

  _ : 2 ↙ 0 ≡ σ201
  _ = refl

↑-++ : (σ ρ : Sym n) → ↑ (σ ++ ρ) ≡ ↑ σ ++ ↑ ρ
↑-++ = IsGroupHom.pres· (↑Hom .snd)

↑-rev : (σ : Sym n) → ↑ (rev σ) ≡ rev (↑ σ)
↑-rev = IsGroupHom.presinv (↑Hom .snd)

↗-refl : (m : FS.Fin (suc n)) → m ↗ m ≡ nil
↗-refl fzero = refl
↗-refl {suc n} (fsuc m) = ap ↑ (↗-refl m)

walk-fsuc : (m o : FS.Fin (suc n)) → walk (fsuc m) (fsuc o) ≡ ↑ (walk m o)
walk-fsuc m o =
    ↑ (m ↗ o) ++ rev (↑ (o ↗ m))
  ≡⟨ ap (↑ (m ↗ o) ++_) (sym (↑-rev (o ↗ m))) ⟩
    ↑ (m ↗ o) ++ ↑ (m ↙ o)
  ≡⟨ sym (↑-++ (m ↗ o) (m ↙ o)) ⟩
    ↑ (walk m o)
  ∎

↙-↗ : (m o : FS.Fin (suc n)) → m ↙ 0 ++ 0 ↗ o ≡ walk m o
↙-↗ fzero fzero = refl
↙-↗ fzero (fsuc o) = sym (++-unit-r (0 ↗ fsuc o))
↙-↗ (fsuc m) fzero = ++-unit-r (fsuc m ↙ 0)
↙-↗ {suc n} (fsuc m) (fsuc o) =
    (rev (↑ (0 ↗ m)) ++ [ 0 ]) ++ 0 :: ↑ (0 ↗ o)
  ≡⟨ sym (++-assoc (rev (↑ (0 ↗ m))) [ 0 ] (0 :: ↑ (0 ↗ o))) ⟩
    rev (↑ (0 ↗ m)) ++ 0 :: 0 :: ↑ (0 ↗ o)
  ≡⟨ ap (rev (↑ (0 ↗ m)) ++_) (cancel 0 (↑ (0 ↗ o))) ⟩
    rev (↑ (0 ↗ m)) ++ ↑ (0 ↗ o)
  ≡⟨ ap (_++ ↑ (0 ↗ o)) (sym (↑-rev (0 ↗ m))) ⟩
    ↑ (m ↙ 0) ++ ↑ (0 ↗ o)
  ≡⟨ sym (↑-++ (m ↙ 0) (0 ↗ o)) ⟩
    ↑ (m ↙ 0 ++ 0 ↗ o)
  ≡⟨ ap ↑ (↙-↗ m o) ⟩
    ↑ (walk m o)
  ≡⟨ sym (walk-fsuc m o) ⟩
    walk (fsuc m) (fsuc o)
  ∎

!-↙-fzero : (m : FS.Fin (suc n)) → m ↙ 0 ! m ≡ 0
!-↙-fzero m =
    m ↙ 0 ! m
  ≡⟨ ap (m ↙ 0 !_) (sym (!-enum m)) ⟩
    m ↙ 0 ! 0 ↗ m ! 0
  ≡⟨ sym (!-++ (0 ↗ m) (m ↙ 0) 0) ⟩
    (0 ↗ m ++ m ↙ 0) ! 0
  ≡⟨ ap (λ σ → σ ! 0) (++-revr (0 ↗ m)) ⟩
    0
  ∎

!-walk : (m o : FS.Fin (suc n)) → walk m o ! m ≡ o
!-walk m o =
    walk m o ! m
  ≡⟨ ap (λ σ → σ ! m) (sym (↙-↗ m o)) ⟩
    (m ↙ 0 ++ 0 ↗ o) ! m
  ≡⟨ !-++ (m ↙ 0) (0 ↗ o) m ⟩
    0 ↗ o ! m ↙ 0 ! m
  ≡⟨ ap (0 ↗ o !_) (!-↙-fzero m) ⟩
    0 ↗ o ! 0
  ≡⟨ !-enum o ⟩
    o
  ∎

fzero-comm-↑↑ : (σ : Sym n) (ρ : Sym (suc (suc n)))
  → 0 :: (↑ (↑ σ) ++ ρ) ≡ ↑ (↑ σ) ++ 0 :: ρ
fzero-comm-↑↑ σ ρ =
  SymElimProp.elim
    (λ σ → 0 :: (↑ (↑ σ) ++ ρ) ≡ ↑ (↑ σ) ++ (0 :: ρ))
    refl
    (λ k {σ} ϕ →
       0 :: ↑ (↑ (k :: σ)) ++ ρ
      ≡⟨ refl ⟩
        0 :: FN.fsuc (FN.fsuc k) :: ↑ (↑ σ) ++ ρ
      ≡⟨ sym (comm 0 (FN.fsuc (FN.fsuc k)) tt (↑ (↑ σ) ++ ρ)) ⟩
        FN.fsuc (FN.fsuc k) :: 0 :: ↑ (↑ σ) ++ ρ
      ≡⟨ ap (FN.fsuc (FN.fsuc k) ::_) ϕ ⟩
        FN.fsuc (FN.fsuc k) :: ↑ (↑ σ) ++ 0 :: ρ
      ≡⟨ refl ⟩
        ↑ (↑ (k :: σ)) ++ 0 :: ρ
    ∎)
    (λ σ → trunc (0 :: (↑ (↑ σ) ++ ρ)) (↑ (↑ σ) ++ 0 :: ρ))
    σ

residual : (k : Fin (suc n)) → (m : FS.Fin (suc (suc n))) → Sym n
residual (zero , ϕ) fzero = nil
residual (zero , ϕ) (fsuc fzero) = nil
residual {suc n} (zero , ϕ) (fsuc (fsuc m)) = [ 0 ]
residual {suc n} (suc k , ϕ) fzero = [ (k , ϕ) ]
residual {suc n} (suc k , ϕ) (fsuc m) = ↑ (residual (k , ϕ) m)

↗-snoc : (k : Fin (suc n)) (m : FS.Fin (suc (suc n)))
  → 0 ↗ m ::ʳ k ≡ ↑ (residual k m) ++ 0 ↗ τ k m
↗-snoc (zero , ϕ) fzero = refl ::≡ refl
↗-snoc (zero , ϕ) (fsuc fzero) = cancel 0 nil
↗-snoc {suc n} (zero , ϕ) (fsuc (fsuc m)) =
    0 ↗ fsuc (fsuc m) ::ʳ (zero , ϕ)
  ≡⟨ refl ⟩
    0 :: 1 :: ↑ (↑ (0 ↗ m)) ++ [ 0 ]
  ≡⟨ ap (λ σ → 0 :: 1 :: σ) (sym (fzero-comm-↑↑ (0 ↗ m) nil)) ⟩
    0 :: 1 :: 0 :: (↑ (↑ (0 ↗ m)) ++ nil)
  ≡⟨ ap (λ σ → 0 :: 1 :: 0 :: σ) (++-unit-r (↑ (↑ (0 ↗ m)))) ⟩
    0 :: 1 :: 0 :: ↑ (↑ (0 ↗ m))
  ≡⟨ sym (braid 0 1 refl (↑ (↑ (0 ↗ m)))) ⟩
    1 :: 0 :: 1 :: ↑ (↑ (0 ↗ m))
  ≡⟨ refl ⟩
    ↑ (residual (zero , ϕ) (fsuc (fsuc m))) ++ 0 ↗ τ (zero , ϕ) (fsuc (fsuc m))
  ∎
↗-snoc {suc n} (suc k , ϕ) fzero = refl
↗-snoc {suc n} (suc k , ϕ) (fsuc m) =
    0 ↗ fsuc m ::ʳ (suc k , ϕ)
  ≡⟨ refl ⟩
    0 :: ↑ (0 ↗ m) ++ [ (suc k , ϕ) ]
  ≡⟨ ap (0 ::_) (sym (↑-++ (0 ↗ m) [ (k , ϕ) ])) ⟩
    0 :: ↑ (0 ↗ m ++ [ (k , ϕ) ])
  ≡⟨ ap (λ σ → 0 :: ↑ σ) (↗-snoc (k , ϕ) m) ⟩
    0 :: ↑ (↑ (residual (k , ϕ) m) ++ 0 ↗ τ (k , ϕ) m)
  ≡⟨ ap (0 ::_) (↑-++ (↑ (residual (k , ϕ) m)) (0 ↗ τ (k , ϕ) m)) ⟩
    0 :: ↑ (↑ (residual (k , ϕ) m)) ++ ↑ (0 ↗ τ (k , ϕ) m)
  ≡⟨ fzero-comm-↑↑ (residual (k , ϕ) m) (↑ (0 ↗ τ (k , ϕ) m)) ⟩
    ↑ (↑ (residual (k , ϕ) m)) ++ 0 :: ↑ (0 ↗ τ (k , ϕ) m)
  ≡⟨ refl ⟩
    ↑ (residual (suc k , ϕ) (fsuc m)) ++ 0 ↗ τ (suc k , ϕ) (fsuc m)
  ∎

private
  _ : _↗_ {2} 0 0 ::ʳ 0 ≡ ↑ ρ01 ++ 0 ↗ 1
  _ = ↗-snoc 0 0

  _ : _↗_ {2} 0 1 ::ʳ 0 ≡ ↑ ρ01 ++ 0 ↗ 0
  _ = ↗-snoc 0 1

  _ : _↗_ {2} 0 2 ::ʳ 0 ≡ ↑ ρ10 ++ 0 ↗ 2
  _ = ↗-snoc 0 2

  _ : _↗_ {2} 0 0 ::ʳ 1 ≡ ↑ ρ10 ++ 0 ↗ 0
  _ = ↗-snoc 1 0

  _ : _↗_ {2} 0 1 ::ʳ 1 ≡ ↑ ρ01 ++ 0 ↗ 2
  _ = ↗-snoc 1 1

  _ : _↗_ {2} 0 2 ::ʳ 1 ≡ ↑ ρ01 ++ 0 ↗ 1
  _ = ↗-snoc 1 2

private
  _ : σ012 ≡ ↑ ρ01 ++ 0 ↗ (σ012 ! 0)
  _ = refl

  _ : σ102 ≡ ↑ ρ01 ++ 0 ↗ (σ102 ! 0)
  _ = refl

  _ : σ120 ≡ ↑ ρ01 ++ 0 ↗ (σ120 ! 0)
  _ = refl

  _ : σ021 ≡ ↑ ρ10 ++ 0 ↗ (σ021 ! 0)
  _ = refl

  _ : σ201 ≡ ↑ ρ10 ++ 0 ↗ (σ201 ! 0)
  _ = refl

  _ : σ210 ≡ ↑ ρ10 ++ 0 ↗ (σ210 ! 0)
  _ = refl

-- factorise

Factor : Sym (suc n) → FS.Fin (suc (suc n)) → Type
Factor {n} σ m = Σ[ ρ ∈ Sym n ] 0 ↗ m ++ σ ≡ ↑ ρ ++ 0 ↗ (σ ! m)

factor-nil : (m : FS.Fin (suc (suc n))) → Factor nil m
factor-nil m = nil , ++-unit-r (0 ↗ m)

factor-cons : (k : Fin (suc n)) (m : FS.Fin (suc (suc n))) {σ : Sym (suc n)}
  → Factor σ (τ k m) → Factor (k :: σ) m
factor-cons k m {σ} (ρ , ϕ) = residual k m ++ ρ , (
    0 ↗ m ++ k :: σ
  ≡⟨ ++-assoc (0 ↗ m) [ k ] σ ⟩
    (0 ↗ m ::ʳ k) ++ σ
  ≡⟨ ap (_++ σ) (↗-snoc k m) ⟩
    (↑ (residual k m) ++ 0 ↗ τ k m) ++ σ
  ≡⟨ sym (++-assoc (↑ (residual k m)) (0 ↗ τ k m) σ) ⟩
    ↑ (residual k m) ++ (0 ↗ τ k m ++ σ)
  ≡⟨ ap (↑ (residual k m) ++_) ϕ ⟩
    ↑ (residual k m) ++ (↑ ρ ++ 0 ↗ (σ ! τ k m))
  ≡⟨ ++-assoc (↑ (residual k m)) (↑ ρ) (0 ↗ (σ ! τ k m)) ⟩
    (↑ (residual k m) ++ ↑ ρ) ++ 0 ↗ (σ ! τ k m)
  ≡⟨ ap (_++ 0 ↗ (σ ! τ k m)) (sym (↑-++ (residual k m) ρ)) ⟩
    ↑ (residual k m ++ ρ) ++ 0 ↗ (k :: σ ! m)
  ∎)

private
  _ : factor-cons 0 0 (factor-cons 1 1 (factor-cons 0 2 (factor-nil 2))) .fst ≡ ρ10
  _ = refl

factorise : (σ : Sym (suc n)) (m : FS.Fin (suc (suc n))) → ∥ Factor σ m ∥₁
factorise =
  SymElimProp.elim (λ σ → (m : FS.Fin _) → ∥ Factor σ m ∥₁)
    (λ m → ∣ factor-nil m ∣₁)
    (λ k H m → PT.map (factor-cons k m) (H (τ k m)))
    (λ σ → isPropΠ (λ m → squash₁))
