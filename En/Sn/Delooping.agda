module En.Sn.Delooping where

open import En.Prelude hiding ( _·_ )
open FN
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Connected
open import Cubical.HITs.Truncation as Trunc using ( ∣_∣ₕ ; isOfHLevelTrunc )
open import Cubical.HITs.PropositionalTruncation as PT using ( ∥_∥₁ ; ∣_∣₁ )
open import Cubical.HITs.EilenbergMacLane1 as EM hiding ( elim ; rec )
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import En.Prelude.Group
open import En.GroupPresentation
open import En.HigherGroup
open import En.Sn.Base
open import En.Sn.Properties
open import En.Sn.Presentation renaming ( module Univ to SymUniv )

private
  variable
    n : ℕ

-- coxeter presentation of the delooping of the symmetric group on suc n points

data BSym (n : ℕ) : Type where
  base : BSym n
  loop : Fin n → base ≡ base
  cancel : (k : Fin n) → loop k ≡ sym (loop k)
  comm : (k l : Fin n) → suc (k .fst) <ᵗ l .fst → Square (loop l) (loop l) (loop k) (loop k)
  braid₌ : (k l : Fin n) → suc (k .fst) ≡ l .fst → base ≡ base
  braid₁ : (k l : Fin n) (p : suc (k .fst) ≡ l .fst) → Square (sym (loop k)) (loop k) (loop l) (braid₌ k l p)
  braid₂ : (k l : Fin n) (p : suc (k .fst) ≡ l .fst) → Square (loop l) (sym (loop l)) (braid₌ k l p) (loop k)
  trunc : isGroupoid (BSym n)

module BSymElim {ℓ} {n : ℕ} (P : BSym n → Type ℓ)
  (base* : P base)
  (loop* : (k : Fin n) → PathP (λ i → P (loop k i)) base* base*)
  (cancel* : (k : Fin n)
    → SquareP (λ i j → P (cancel k i j)) (loop* k) (symP (loop* k)) refl refl)
  (comm* : (k l : Fin n) (p : suc (k .fst) <ᵗ l .fst)
    → SquareP (λ i j → P (comm k l p i j)) (loop* l) (loop* l) (loop* k) (loop* k))
  (braid₌* : (k l : Fin n) (p : suc (k .fst) ≡ l .fst)
    → PathP (λ i → P (braid₌ k l p i)) base* base*)
  (braid₁* : (k l : Fin n) (p : suc (k .fst) ≡ l .fst)
    → SquareP (λ i j → P (braid₁ k l p i j)) (symP (loop* k)) (loop* k) (loop* l) (braid₌* k l p))
  (braid₂* : (k l : Fin n) (p : suc (k .fst) ≡ l .fst)
    → SquareP (λ i j → P (braid₂ k l p i j)) (loop* l) (symP (loop* l)) (braid₌* k l p) (loop* k))
  (isGroupoid* : (z : BSym n) → isGroupoid (P z))
  where

  elim : (z : BSym n) → P z
  elim base = base*
  elim (loop k i) = loop* k i
  elim (cancel k i j) = cancel* k i j
  elim (comm k l p i j) = comm* k l p i j
  elim (braid₌ k l p i) = braid₌* k l p i
  elim (braid₁ k l p i j) = braid₁* k l p i j
  elim (braid₂ k l p i j) = braid₂* k l p i j
  elim (trunc x y p q r s i j k) =
    isGroupoid→CubeP (λ i j k → P (trunc x y p q r s i j k))
      (λ j k → elim (r j k)) (λ j k → elim (s j k)) (λ i k → elim (p k)) (λ i k → elim (q k))
      (λ i j → elim x) (λ i j → elim y) (isGroupoid* y) i j k

module BSymRec {ℓ} {n : ℕ} {H : Type ℓ} (isGroupoidH : isGroupoid H)
  (base* : H)
  (loop* : Fin n → base* ≡ base*)
  (cancel* : (k : Fin n) → loop* k ≡ sym (loop* k))
  (comm* : (k l : Fin n) → suc (k .fst) <ᵗ l .fst → Square (loop* l) (loop* l) (loop* k) (loop* k))
  (braid₌* : (k l : Fin n) → suc (k .fst) ≡ l .fst → base* ≡ base*)
  (braid₁* : (k l : Fin n) (p : suc (k .fst) ≡ l .fst)
    → Square (sym (loop* k)) (loop* k) (loop* l) (braid₌* k l p))
  (braid₂* : (k l : Fin n) (p : suc (k .fst) ≡ l .fst)
    → Square (loop* l) (sym (loop* l)) (braid₌* k l p) (loop* k))
  where

  rec : BSym n → H
  rec =
    BSymElim.elim (λ _ → H)
      base*
      loop*
      cancel*
      comm*
      braid₌*
      braid₁*
      braid₂*
      (λ _ → isGroupoidH)

module BSymElimSet {ℓ} {n : ℕ} (P : BSym n → Type ℓ)
  (base* : P base)
  (loop* : (k : Fin n) → PathP (λ i → P (loop k i)) base* base*)
  (isSet* : (z : BSym n) → isSet (P z))
  where

  elim : (z : BSym n) → P z
  elim =
    BSymElim.elim P
      base*
      loop*
      (λ k → isSet→SquareP (λ i j → isSet* (cancel k i j)) _ _ _ _)
      (λ k l p → isSet→SquareP (λ i j → isSet* (comm k l p i j)) _ _ _ _)
      (λ k l p i →
        comp (λ j → P (braid₁ k l p i j))
          (λ { j (i = i0) → loop* k (~ j)
             ; j (i = i1) → loop* k j })
          (loop* l i))
      (λ k l p → isSet→SquareP (λ i j → isSet* (braid₁ k l p i j)) _ _ _ _)
      (λ k l p → isSet→SquareP (λ i j → isSet* (braid₂ k l p i j)) _ _ _ _)
      (λ z → isSet→isGroupoid (isSet* z))

module BSymElimProp {ℓ} {n : ℕ} (P : BSym n → Type ℓ)
  (base* : P base)
  (isProp* : (z : BSym n) → isProp (P z))
  where

  elim : (z : BSym n) → P z
  elim =
    BSymElim.elim P
      base*
      (λ k → isProp→PathP (λ i → isProp* (loop k i)) _ _)
      (λ k → isProp→SquareP (λ i j → isProp* (cancel k i j)) _ _ _ _)
      (λ k l p → isProp→SquareP (λ i j → isProp* (comm k l p i j)) _ _ _ _)
      (λ k l p → isProp→PathP (λ i → isProp* (braid₌ k l p i)) _ _)
      (λ k l p → isProp→SquareP (λ i j → isProp* (braid₁ k l p i j)) _ _ _ _)
      (λ k l p → isProp→SquareP (λ i j → isProp* (braid₂ k l p i j)) _ _ _ _)
      (λ z → isOfHLevelSuc 2 (isProp→isSet (isProp* z)))

-- the concrete coxeter group

isConnectedBSym : isConnected 2 (BSym n)
isConnectedBSym = ∣ base ∣ₕ , Trunc.elim (λ _ → isOfHLevelSuc 1 (isOfHLevelTrunc 2 _ _))
  (BSymElimProp.elim (λ z → ∣ base ∣ₕ ≡ ∣ z ∣ₕ) refl (λ _ → isOfHLevelTrunc 2 _ _))

isPathConnectedBSym : (z : BSym n) → ∥ base ≡ z ∥₁
isPathConnectedBSym = BSymElimProp.elim (λ z → ∥ base ≡ z ∥₁) ∣ refl ∣₁ (λ _ → PT.squash₁)

BSymConcrete : ℕ → ConcreteGroup ℓ-zero
BSymConcrete n .fst .B = BSym n
BSymConcrete n .fst .sh = base
BSymConcrete n .fst .isConnectedB = isConnectedBSym
BSymConcrete n .snd = trunc

-- models the coxeter presentation

loopModel : ConcreteGroup→Group (BSymConcrete n) ⊨ CoxeterPresentation n
loopModel .gen = loop
loopModel .rel (cancel k) = ap (_∙ loop k) (cancel k) ∙ lCancel (loop k)
loopModel .rel (comm k l p) = sym (Square→compPath (comm k l p))
loopModel .rel (braid k l p) = sym (⬡→⬡∙ (hexagon (braid₌ k l p) (braid₁ k l p) (braid₂ k l p)))

module Univ (H : ConcreteGroup ℓ) {n : ℕ} where

  module _ (M : ConcreteGroup→Group H ⊨ CoxeterPresentation n) where

    rec : BSym n → H .fst .B
    rec =
      BSymRec.rec (H .snd)
        (H .fst .sh)
        (M .gen)
        (λ k → compPath≡refl→≡sym (M .rel (cancel k)))
        (λ k l p → compPath→Square (sym (M .rel (comm k l p))))
        (λ k l p → hex k l p .⬡₌)
        (λ k l p → hex k l p .⬡₁)
        (λ k l p → hex k l p .⬡₂)
      where
        open Hexagon
        hex : (k l : Fin n) → suc (k .fst) ≡ l .fst
          → Hexagon (M .gen k) (M .gen l) (M .gen k) (M .gen l) (M .gen k) (M .gen l)
        hex k l p = ⬡∙→⬡ (sym (M .rel (braid k l p)))

  _♯ : ConcreteGroup→Group H ⊨ CoxeterPresentation n → ∞GroupHom (BSymConcrete n .fst) (H .fst)
  (M ♯) .fst = rec M
  (M ♯) .snd = refl

  _♭ : ∞GroupHom (BSymConcrete n .fst) (H .fst) → ConcreteGroup→Group H ⊨ CoxeterPresentation n
  f ♭ = mapModel (ConcreteGroupHom→GroupHom (BSymConcrete n) H f) loopModel

  univ : isEquiv _♭
  univ = sorry
    -- TODO: universal property of BSym (univ)

-- shift up

↑loopModel : ConcreteGroup→Group (BSymConcrete (suc n)) ⊨ CoxeterPresentation n
↑loopModel .gen k = loop (fsuc k)
↑loopModel .rel (cancel k) = loopModel .rel (cancel (fsuc k))
↑loopModel .rel (comm k l p) = loopModel .rel (comm (fsuc k) (fsuc l) p)
↑loopModel .rel (braid k l p) = loopModel .rel (braid (fsuc k) (fsuc l) (ap suc p))

B↑ : ∞GroupHom (BSymConcrete n .fst) (BSymConcrete (suc n) .fst)
B↑ {n} = ↑loopModel ♯
  where open Univ (BSymConcrete (suc n))

-- the delooping is the classifying space of the coxeter group

module _ {n : ℕ} where

  private
    module E = Univ (Group→ConcreteGroup (CoxeterGroup n)) {n}
    module S = SymUniv (ConcreteGroup→Group (BSymConcrete n)) {n}

  wordLoop : GroupHom (CoxeterGroup n) (ConcreteGroup→Group (BSymConcrete n))
  wordLoop = loopModel S.♯

  BSym→EM₁ : BSym n → EM₁ (CoxeterGroup n)
  BSym→EM₁ = (mapModel (GroupEquiv→GroupHom (Group→ConcreteGroup→Group (CoxeterGroup n))) symModel E.♯) .fst

  EM₁→BSym : EM₁ (CoxeterGroup n) → BSym n
  EM₁→BSym = EM.rec' (CoxeterGroup n) trunc base (wordLoop .fst) (IsGroupHom.pres· (wordLoop .snd))

  BSym→EM₁→BSym : (z : BSym n) → EM₁→BSym (BSym→EM₁ z) ≡ z
  BSym→EM₁→BSym =
    BSymElimSet.elim (λ z → EM₁→BSym (BSym→EM₁ z) ≡ z) refl
      (λ k → ∙-fill₀₀₁₂ (loop k) refl)
      (λ _ → trunc _ _)

  BSym→EM₁-wordLoop : (σ : Sym n) → ap BSym→EM₁ (wordLoop .fst σ) ≡ emloop σ
  BSym→EM₁-wordLoop =
    SymElimProp.elim (λ σ → ap BSym→EM₁ (wordLoop .fst σ) ≡ emloop σ)
      (sym (emloop-1g (CoxeterGroup n)))
      (λ k {σ} B → ap-∙-△₀₁₂₀ BSym→EM₁ (loop k) (wordLoop .fst σ) refl B (emcomp [ k ] σ))
      (λ _ → emsquash _ _ _ _)

  EM₁→BSym→EM₁ : (x : EM₁ (CoxeterGroup n)) → BSym→EM₁ (EM₁→BSym x) ≡ x
  EM₁→BSym→EM₁ = EM.elimSet (CoxeterGroup n) (λ _ → emsquash _ _) refl (λ σ → ⬭→⬭₀₀₁₁ (⬭-flip (BSym→EM₁-wordLoop σ)))

  BSym≃EM₁ : BSym n ≃ EM₁ (CoxeterGroup n)
  BSym≃EM₁ = isoToEquiv (iso BSym→EM₁ EM₁→BSym EM₁→BSym→EM₁ BSym→EM₁→BSym)

  -- symmetries of the delooping are the coxeter group

  isEquivWordLoop : isEquiv (wordLoop .fst)
  isEquivWordLoop = tpt isEquiv (funExt path) ((Group→ConcreteGroup→Group (CoxeterGroup n) .fst ∙ₑ invEquiv Ω≃) .snd)
    where
      Ω≃ : (base ≡ base) ≃ (embase ≡ embase)
      Ω≃ = congEquiv BSym≃EM₁
      path : (σ : Sym n) → invEq Ω≃ (emloop σ) ≡ wordLoop .fst σ
      path σ = retEq Ω≃ (wordLoop .fst σ) ⬭∙₀⬭ ap (invEq Ω≃) (BSym→EM₁-wordLoop σ)

  Sym≃ΩBSym : GroupEquiv (CoxeterGroup n) (ConcreteGroup→Group (BSymConcrete n))
  Sym≃ΩBSym .fst = wordLoop .fst , isEquivWordLoop
  Sym≃ΩBSym .snd = wordLoop .snd

  ΩBSym≃Sym : GroupEquiv (ConcreteGroup→Group (BSymConcrete n)) (CoxeterGroup n)
  ΩBSym≃Sym = invGroupEquiv Sym≃ΩBSym

module _ {n : ℕ} (H : ConcreteGroup ℓ) (G : Group ℓ') (e : GroupEquiv (ConcreteGroup→Group H) G)
  (M : G ⊨ CoxeterPresentation n) where

  private
    open SymUniv G using () renaming ( _♯ to _♯ᵍ )

    e⁻ : GroupHom G (ConcreteGroup→Group H)
    e⁻ = GroupEquiv→GroupHom (invGroupEquiv e)

    f : BSym n → H .fst .B
    f = (mapModel e⁻ M ♯) .fst
      where open Univ H

    apHom : GroupHom (ConcreteGroup→Group (BSymConcrete n)) (ConcreteGroup→Group H)
    apHom = ap f , makeIsGroupHom (ap-∙ f)

  ap-♯ : apHom ∘ᵍ wordLoop ≡ e⁻ ∘ᵍ (M ♯ᵍ)
  ap-♯ = generatedHom≡ symModel isGeneratedSym λ k →
    ap f (loop k ∙ refl)
      ≡⟨ ap (ap f) (sym (rUnit (loop k))) ⟩
    e⁻ .fst (M .gen k)
      ≡⟨ ap (e⁻ .fst) (sym (GroupStr.·IdR (G .snd) (M .gen k))) ⟩
    e⁻ .fst ((M ♯ᵍ) .fst [ k ])
      ∎

  isEquiv♯ : ((x : H .fst .B) → ∥ H .fst .sh ≡ x ∥₁) → isEquiv ((M ♯ᵍ) .fst) → isEquiv f
  isEquiv♯ conH isEquivM =
    isEquivAp→isEquiv base f isPathConnectedBSym conH
      (isEquiv[f∘equivFunA≃B]→isEquiv[f] (ap f) (Sym≃ΩBSym .fst)
        (tpt (isEquiv ∘ fst) (sym ap-♯) ((((M ♯ᵍ) .fst , isEquivM) ∙ₑ invEquiv (e .fst)) .snd)))
