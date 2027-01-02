module En.HigherGroup.Properties where

open import En.Prelude
open import Cubical.Functions.Embedding
open import Cubical.Functions.Surjection
open import Cubical.Homotopy.Loopspace
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.SymmetricGroup
open import En.Univ
open import En.BAut
open import En.HigherGroup.Base
open import Cubical.HITs.EilenbergMacLane1 as EM
open import Cubical.Homotopy.EilenbergMacLane.Properties as EM
open import Cubical.HITs.Truncation as T
open import Cubical.HITs.PropositionalTruncation as PT

-- change of group

ActionType≃ : {B : Type ℓ} {B' : Type ℓ'} (e : B ≃ B') (X : B' → Type ℓ'')
  → ActionType (X ∘ –> e) ≃ ActionType X
ActionType≃ e X = Σ-cong-equiv-fst e

≀-cong : {A : Type ℓ'''} {B : Type ℓ} {B' : Type ℓ'} (e : B ≃ B') (X : B' → Type ℓ'')
  → A ≀ (X ∘ –> e) ≃ A ≀ X
≀-cong e X = Σ-cong-equiv-fst e

isEquivAp→isEquiv : {X : Type ℓ} {Y : Type ℓ'} (x₀ : X) (f : X → Y)
  → ((x : X) → ∥ x₀ ≡ x ∥₁) → ((y : Y) → ∥ f x₀ ≡ y ∥₁)
  → isEquiv (ap {x = x₀} {y = x₀} f) → isEquiv f
isEquivAp→isEquiv x₀ f conX conY isEquivAp =
  isEmbedding×isSurjection→isEquiv (isEmbeddingf , λ y → PT.map (x₀ ,_) (conY y))
  where
    isEmbeddingf : isEmbedding f
    isEmbeddingf x y =
      PT.rec2 (isPropIsEquiv _) (λ p q → subst2 (λ x y → isEquiv (ap {x = x} {y = y} f)) p q isEquivAp) (conX x) (conX y)

-- abstract groups from concrete

ConcreteGroup→Group : ConcreteGroup ℓ → Group ℓ
ConcreteGroup→Group (G , isGroupoidB) =
  makeGroup {G = Ωᵍ G} refl _∙_ sym (isGroupoidB _ _) assoc (sym ∘ rUnit) (sym ∘ lUnit) rCancel lCancel

ConcreteGroupHom→GroupHom : (G : ConcreteGroup ℓ) (H : ConcreteGroup ℓ')
  → ∞GroupHom (G .fst) (H .fst) → GroupHom (ConcreteGroup→Group G) (ConcreteGroup→Group H)
ConcreteGroupHom→GroupHom G H f .fst = Ω→ f .fst
ConcreteGroupHom→GroupHom G H f .snd = makeIsGroupHom (Ω→pres∙ f)

-- concrete groups from abstract

Group→ConcreteGroup : Group ℓ → ConcreteGroup ℓ
Group→ConcreteGroup G .fst .B = EM₁ G
Group→ConcreteGroup G .fst .sh = embase
Group→ConcreteGroup G .fst .isConnectedB = isConnectedEM₁ G
Group→ConcreteGroup G .snd = emsquash

Group→ConcreteGroup→Group : (G : Group ℓ) → GroupEquiv G (ConcreteGroup→Group (Group→ConcreteGroup G))
Group→ConcreteGroup→Group G .fst = isoToEquiv (invIso (ΩEM₁Iso G))
Group→ConcreteGroup→Group G .snd = makeIsGroupHom (emloop-comp G)

-- loopspace of BAut is symmetric group

ΩBAut≃SymGroup : (T : Type ℓ) (isSetT : isSet T)
  → GroupEquiv (ConcreteGroup→Group (BAutConcrete T isSetT)) (SymGroup T isSetT)
ΩBAut≃SymGroup T isSetT .fst = ΩBAut≃Aut T
ΩBAut≃SymGroup T isSetT .snd = makeIsGroupHom (pathToEquivEl-∙ (BAutUUniv T))
