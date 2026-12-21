module En.SList.Monoidal where


open import En.Prelude
open import En.SList.Base
open import En.SList.0Cells
open import En.SList.Properties
open import Cubical.Data.Sum




module _ {A : Type ℓ} {B : Type ℓ'} where
  private module U = Univ A (SList B) (SList* B)
  open U
  bmap : (A → B) → SList A → SList B
  bmap f = ([_] {A = B} ∘ f) ♯

module _ {A : Type ℓ} {B : Type ℓ'} where
  f : A ⊎ B → SList A × SList B
  f x = (rec ([_] {A = A}) (λ _ → nil) x , rec (λ _ → nil) ([_] {A = B}) x)


  private module U = Univ (A ⊎ B) (SList A × SList B) sorry
  open U
  from : SList (A ⊎ B) → SList A × SList B
  from = f ♯

  to : SList A × SList B → SList (A ⊎ B)
  to (x , y) = (bmap inl x) ++ (bmap inr y)
