module En.GroupoidQuotients.Properties where

open import En.Prelude
open import Cubical.Foundations.Equiv.Properties using ( equivAdjointEquiv )
open import Cubical.Functions.Embedding
open import Cubical.Functions.Surjection
open import Cubical.Functions.FunExtEquiv
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.GroupoidQuotients.Base
import Cubical.HITs.GroupoidQuotients as GQ

private
  variable
    ℓA ℓB ℓR : Level

eq//-idem : {A : Type ℓA} {R : A → A → Type ℓR} {Rt : BinaryRelation.isTrans R} {a : A}
  (r : R a a) → Rt a a a r r ≡ r → eq// {Rt = Rt} r ≡ refl
eq//-idem {Rt = Rt} r h = □-uniq₁ (comp// r r □∙₂⬭ ap eq// h) (⬭refl₀₁₁₀ (eq// {Rt = Rt} r))

module _ {A : Type ℓA} {R : A → A → Type ℓR} {Rt : BinaryRelation.isTrans R} where

  private
    infixr 30 _∙ʳ_

    _∙ʳ_ : {a b c : A} → R a b → R b c → R a c
    _∙ʳ_ {a} {b} {c} = Rt a b c

    eq//-∙ : {a b c : A} (r : R a b) (s : R b c) → eq// {Rt = Rt} r ∙ eq// s ≡ eq// (r ∙ʳ s)
    eq//-∙ r s = △₀₁₂₀→△∙ (comp// r s)

  eq//-□ : {a b c d : A} {r : R a b} {s : R b d} {r' : R a c} {s' : R c d}
    → r ∙ʳ s ≡ r' ∙ʳ s' → Square (eq// {Rt = Rt} r) (eq// s') (eq// r') (eq// s)
  eq//-□ {r = r} {s} {r'} {s'} h =
    compPath→Square
      (eq// r' ∙ eq// s'
        ≡⟨ eq//-∙ r' s' ⟩
      eq// (r' ∙ʳ s')
        ≡⟨ ap eq// (sym h) ⟩
      eq// (r ∙ʳ s)
        ≡⟨ sym (eq//-∙ r s) ⟩
      eq// r ∙ eq// s
        ∎)

  eq//-inv : {a b : A} {r : R a b} {s : R b a} {e : R a a}
    → r ∙ʳ s ≡ e → e ∙ʳ e ≡ e → eq// {Rt = Rt} r ≡ sym (eq// s)
  eq//-inv {r = r} {s} {e} h idem =
    compPath≡refl→≡sym
      (eq// r ∙ eq// s
        ≡⟨ eq//-∙ r s ⟩
      eq// (r ∙ʳ s)
        ≡⟨ ap eq// h ⟩
      eq// e
        ≡⟨ eq//-idem e idem ⟩
      refl
        ∎)

  eq//-⬡ : {a b c d e f : A} {p : R a b} {q : R b c} {r : R c d} {s : R e d} {t : R f e} {u : R a f}
    → p ∙ʳ q ∙ʳ r ≡ u ∙ʳ t ∙ʳ s
    → Hexagon (eq// {Rt = Rt} p) (eq// q) (eq// r) (eq// s) (eq// t) (eq// u)
  eq//-⬡ {p = p} {q} {r} {s} {t} {u} h =
    ⬡∙→⬡
      (eq// p ∙ eq// q ∙ eq// r
        ≡⟨ ap (eq// p ∙_) (eq//-∙ q r) ⟩
      eq// p ∙ eq// (q ∙ʳ r)
        ≡⟨ eq//-∙ p (q ∙ʳ r) ⟩
      eq// (p ∙ʳ q ∙ʳ r)
        ≡⟨ ap eq// h ⟩
      eq// (u ∙ʳ t ∙ʳ s)
        ≡⟨ sym (eq//-∙ u (t ∙ʳ s)) ⟩
      eq// u ∙ eq// (t ∙ʳ s)
        ≡⟨ ap (eq// u ∙_) (sym (eq//-∙ t s)) ⟩
      eq// u ∙ eq// t ∙ eq// s
        ∎)

-- effectivity of groupoid quotients

module KernelPair {A : Type ℓA} {B : Type ℓB} {R : A → A → Type ℓR}
  (isTransR : BinaryRelation.isTrans R)
  (isGroupoidB : isGroupoid B)
  (f : A → B)
  (R≃ : {a b : A} → R a b ≃ (f a ≡ f b))
  (R≃-∙ : {a b c : A} (r : R a b) (s : R b c) → –> R≃ (isTransR a b c r s) ≡ –> R≃ r ∙ –> R≃ s)
  where

  private
    path : {a b : A} → R a b → f a ≡ f b
    path = –> R≃

    rel : {a b : A} → f a ≡ f b → R a b
    rel = <– R≃

    rel-∙ : {a b c : A} (q : f a ≡ f b) (s : R b c) → rel (q ∙ path s) ≡ isTransR a b c (rel q) s
    rel-∙ q s =
      rel (q ∙ path s)
        ≡⟨ ap (λ x → rel (x ∙ path s)) (sym (secEq R≃ q)) ⟩
      rel (path (rel q) ∙ path s)
        ≡⟨ ap rel (sym (R≃-∙ (rel q) s)) ⟩
      rel (path (isTransR _ _ _ (rel q) s))
        ≡⟨ retEq R≃ _ ⟩
      isTransR _ _ _ (rel q) s
        ∎

    eq//-∙ : {a b c : A} (q : f a ≡ f b) (s : R b c)
      → PathP (λ j → Path (A // isTransR) [ a ] (eq// s j)) (eq// (rel q)) (eq// (rel (q ∙ path s)))
    eq//-∙ q s = comp// (rel q) s ▷ ap eq// (sym (rel-∙ q s))

  rec// : A // isTransR → B
  rec// = GQ.rec isTransR isGroupoidB f path λ r s → compPath-filler _ _ ▷ sym (R≃-∙ r s)

  encode : (a : A) (y : A // isTransR) → [ a ] ≡ y → f a ≡ rec// y
  encode a y = ap rec//

  decode : (a : A) (y : A // isTransR) → f a ≡ rec// y → [ a ] ≡ y
  decode a =
    GQ.elimSet
      isTransR
      {B = λ y → f a ≡ rec// y → [ a ] ≡ y}
      (λ _ → isSetΠ λ _ → squash// _ _)
      (λ _ q → eq// (rel q))
      (λ s → funExtNonDep λ {q₀} p → eq//-∙ q₀ s ▷ ap (λ q → eq// (rel q)) (△₀₁₂₀→△∙ p))

  decode-refl : (a : A) → decode a [ a ] refl ≡ refl
  decode-refl a =
    eq//-idem (rel refl)
      (sym (rel-∙ refl (rel refl)) ∙ ap rel (sym (lUnit (path (rel refl))) ∙ secEq R≃ refl))

  encodeDecode : (a : A) (y : A // isTransR) (q : f a ≡ rec// y) → encode a y (decode a y q) ≡ q
  encodeDecode a = GQ.elimProp isTransR (λ _ → isPropΠ λ _ → isGroupoidB _ _ _ _) λ _ → secEq R≃

  decodeEncode : (a : A) (y : A // isTransR) (p : [ a ] ≡ y) → decode a y (encode a y p) ≡ p
  decodeEncode a y p =
    decode a y (encode a y p)
      ≡⟨ sym (△₀₁₂₀→△∙ λ i → decode a (p i) (λ j → rec// (p (i ∧ j)))) ⟩
    decode a [ a ] refl ∙ p
      ≡⟨ ap (_∙ p) (decode-refl a) ⟩
    refl ∙ p
      ≡⟨ sym (lUnit p) ⟩
    p
      ∎

  encode≃ : (a : A) (y : A // isTransR) → ([ a ] ≡ y) ≃ (f a ≡ rec// y)
  encode≃ a y = isoToEquiv (iso (encode a y) (decode a y) (encodeDecode a y) (decodeEncode a y))

  effective : (a b : A) → ([ a ] ≡ [ b ]) ≃ R a b
  effective a b = encode≃ a [ b ] ∙ₑ R≃ ⁻¹ₑ

  isEmbeddingRec// : isEmbedding rec//
  isEmbeddingRec// = GQ.elimProp isTransR (λ _ → isPropΠ λ _ → isPropIsEquiv _) λ a y → encode≃ a y .snd

  module _ (isSurjectionF : isSurjection f) where

    isSurjectionRec// : isSurjection rec//
    isSurjectionRec// b = PT.map (λ (a , q) → [ a ] , q) (isSurjectionF b)

    quotSurjectionEquiv : A // isTransR ≃ B
    quotSurjectionEquiv = rec// , isEmbedding×isSurjection→isEquiv (isEmbeddingRec// , isSurjectionRec//)

-- groupoid quotients are functorial in relations

module _ {A : Type ℓA} {R S : A → A → Type ℓR}
  (isTransR : BinaryRelation.isTrans R) (isTransS : BinaryRelation.isTrans S)
  (e : {a b : A} → R a b ≃ S a b)
  (e-trans : {a b c : A} (r : R a b) (s : R b c) → –> e (isTransR a b c r s) ≡ isTransS a b c (–> e r) (–> e s))
  where

  //-cong : A // isTransR ≃ A // isTransS
  //-cong = isoEquiv f g (s , r)
   where
    f : A // isTransR → A // isTransS
    f = GQ.rec isTransR squash// [_] (λ r → eq// (–> e r))
               (λ r r' → tpt (λ - → Square (eq// (–> e r)) (eq// -) refl (eq// (–> e r'))) (e-trans r r' ⁻¹) (comp// (–> e r) (–> e r')))

    g : A // isTransS → A // isTransR
    g = GQ.rec isTransS squash// [_] (λ s → eq// (<– e s))
               (λ s s' → tpt (λ - → Square (eq// (<– e s)) (eq// -) refl (eq// (<– e s'))) (p s s') (comp// (<– e s) (<– e s')))
     where
      p : ∀ {a b c}(s : S a b)(s' : S b c) → isTransR a b c (<– e s) (<– e s') ≡ <– e (isTransS a b c s s')
      p {a} {b} {c} s s' = <– (equivAdjointEquiv e) (e-trans (<– e s) (<– e s')) ∙ ap₂ (λ -₁ -₂ → <– e (isTransS a b c -₁ -₂)) (secEq e s) (secEq e s')

    s : (x : A // isTransS) → f (g x) ≡ x
    s = GQ.elimSet isTransS (λ x → squash// (f (g x)) x) (λ a → refl)
                   (λ s → compPath→Square (rUnit _ ⁻¹ ∙ ap eq// (secEq e s) ∙ lUnit _))

    r : (y : A // isTransR) → g (f y) ≡ y
    r = GQ.elimSet isTransR (λ x → squash// (g (f x)) x) (λ a → refl)
                   (λ s → compPath→Square (rUnit _ ⁻¹ ∙ ap eq// (retEq e s) ∙ lUnit _))
