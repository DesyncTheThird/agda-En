module En.SList.Concrete where

open import En.Prelude hiding ( _·_ )
open import Cubical.Data.Sum as ⊎ using ( _⊎_ )
open import En.HigherGroup
open import En.SList.Base
open import En.SList.Sym using ( FinVec→SList )
open import En.Sn.Delooping
open import En.Sn.Concrete

-- labellings of shapes of the concrete symmetric groups

Bag𝔖 : Type ℓ → Type ℓ
Bag𝔖 A = Σ[ m ∈ ℕ ] A ≀ El𝔖 m

module _ {A : Type ℓ} where

  isGroupoidBag𝔖 : isGroupoid A → isGroupoid (Bag𝔖 A)
  isGroupoidBag𝔖 isGroupoidA =
    isOfHLevelΣ 3 (isSet→isGroupoid isSetℕ) λ m →
      isOfHLevelΣ 3 (B𝔖 m .snd) λ _ → isOfHLevelΠ 3 λ _ → isGroupoidA

  -- swap list structure

  consᶜ : (m : ℕ) → A → A ≀ El𝔖 m → A ≀ El𝔖 (suc m)
  consᶜ zero a _ = base , λ _ → a
  consᶜ (suc m) a (z , v) = B↑ .fst z , ⊎.rec (λ _ → a) v ∘ transport (El𝔖↑ z)

  infixr 30 _::ᶜ_

  _::ᶜ_ : A → Bag𝔖 A → Bag𝔖 A
  a ::ᶜ (m , u) = suc m , consᶜ m a u

  swapᶜ : (a b : A) (u : Bag𝔖 A) → a ::ᶜ b ::ᶜ u ≡ b ::ᶜ a ::ᶜ u
  swapᶜ = sorry
    -- TODO: swapping heads of concrete lists (swapᶜ)
    --  refl on lengths, then a path over loop fzero in the shape, with labels by El𝔖-loop and El𝔖↑

  swap²ᶜ : (a b : A) (u : Bag𝔖 A) → swapᶜ a b u ≡ sym (swapᶜ b a u)
  swap²ᶜ = sorry
    -- TODO: swapping heads is involutive (swap²ᶜ)
    --  from cancel fzero, with labels in the groupoid A

  ⬡ᶜ : (a b c : A) (u : Bag𝔖 A)
    → Hexagon
        (swapᶜ a b (c ::ᶜ u)) (ap (b ::ᶜ_) (swapᶜ a c u)) (swapᶜ b c (a ::ᶜ u))
        (ap (a ::ᶜ_) (swapᶜ b c u)) (swapᶜ a c (b ::ᶜ u)) (ap (c ::ᶜ_) (swapᶜ a b u))
  ⬡ᶜ = sorry
    -- TODO: hexagon for concrete lists (⬡ᶜ)
    --  from braid fzero (fsuc fzero), with ap (_ ::ᶜ_) going through B↑

  SList→Bag𝔖 : isGroupoid A → SList A → Bag𝔖 A
  SList→Bag𝔖 isGroupoidA =
    SListElim.elim (λ _ → Bag𝔖 A)
      (0 , tt , λ ())
      (λ a u → a ::ᶜ u)
      (λ a b u → swapᶜ a b u)
      (λ a b u → swap²ᶜ a b u)
      (λ a b c u → ⬡ᶜ a b c u .Hexagon.⬡₌)
      (λ a b c u → ⬡ᶜ a b c u .Hexagon.⬡₁)
      (λ a b c u → ⬡ᶜ a b c u .Hexagon.⬡₂)
      (λ _ → isGroupoidBag𝔖 isGroupoidA)

  BSym→SList : (m : ℕ) (z : BSym m) → (El𝔖 (suc m) z → A) → SList A
  BSym→SList m =
    BSymElim.elim P
      FinVec→SList
      loop*
      (λ k → sorry)
      -- TODO: involution case of BSym→SList
      --  swap² at position k
      (λ k l ψ → sorry)
      -- TODO: commuting case of BSym→SList
      --  naturality of swap at the lower position in the tail
      (λ k l δ → braid* k l δ .fst)
      (λ k l δ → braid* k l δ .snd .fst)
      (λ k l δ → braid* k l δ .snd .snd)
      (λ _ → isGroupoidΠ λ _ → is-groupoid)
    where
      P : BSym m → Type ℓ
      P z = (El𝔖 (suc m) z → A) → SList A

      loop* : (k : FN.Fin m) → PathP (λ i → P (loop k i)) FinVec→SList FinVec→SList
      loop* = sorry
        -- TODO: loop case of BSym→SList
        --  swapAt k (En.SList.Sym) as a path over ua (τ≃ k), via El𝔖-loop k

      braid* : (k l : FN.Fin m) (δ : suc (k .fst) ≡ l .fst)
        → Σ[ b ∈ PathP (λ i → P (braid₌ k l δ i)) FinVec→SList FinVec→SList ]
            SquareP (λ i j → P (braid₁ k l δ i j)) (symP (loop* k)) (loop* k) (loop* l) b
          × SquareP (λ i j → P (braid₂ k l δ i j)) (loop* l) (symP (loop* l)) b (loop* k)
      braid* = sorry
        -- TODO: braid case of BSym→SList
        --  hexagon at position k

  Bag𝔖→SList : Bag𝔖 A → SList A
  Bag𝔖→SList (zero , _ , _) = nil
  Bag𝔖→SList (suc m , z , v) = BSym→SList m z v

  -- swap lists are labelled shapes

  SList≃Bag𝔖 : isGroupoid A → SList A ≃ Bag𝔖 A
  SList≃Bag𝔖 isGroupoidA = isoToEquiv i
    where
      open Iso
      i : Iso (SList A) (Bag𝔖 A)
      i .fun = SList→Bag𝔖 isGroupoidA
      i .inv = Bag𝔖→SList
      i .sec = sorry
        -- TODO: labelled shapes round trip (SList≃Bag𝔖)
        --  induction on m; BSymElimProp on the shape, then FinVec→SList computes through _::ᶜ_ and El𝔖↑
      i .ret = sorry
        -- TODO: swap lists round trip (SList≃Bag𝔖)
        --  SListElimSet into paths of the groupoid SList A; nil and cons compute, swap by loop* fzero
