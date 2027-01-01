module En.Prelude.Pasting where

open import En.Prelude.Ap

open import En.Prelude.Hexagon public

private
  variable
    A : Type ℓ

module _ {a b c : A}{p : a ≡ b}{q : b ≡ c}{r : a ≡ c} where

  Triangle₀₂₂₁→compPath : Triangle₀₂₂₁ p q r → Triangle∙ p q r
  Triangle₀₂₂₁→compPath t = Square→compPath t ∙ sym (rUnit r)

  compPath→Triangle₀₂₂₁ : Triangle∙ p q r → Triangle₀₂₂₁ p q r
  compPath→Triangle₀₂₂₁ e = compPath→Square (e ∙ rUnit r)

  compPath→Triangle₀₁₂₂ : Triangle∙ p q r → Triangle₀₁₂₂ p q r
  compPath→Triangle₀₁₂₂ e = compPath→Square (sym (e ∙ rUnit r))

  Triangle₀₁₂₂→compPath : Triangle₀₁₂₂ p q r → Triangle∙ p q r
  Triangle₀₁₂₂→compPath e = sym (rUnit r ∙ Square→compPath e)

module _ {a b c d : A} {p p' : a ≡ b} {q q' : b ≡ c} {r r' : d ≡ c} {s s' : a ≡ d} where

  opaque

    □≡ : Bigon p p' → Bigon q q' → Bigon r r' → Bigon s s' → Square p r s q → Square p' r' s' q'
    □≡ B₀ B₁ B₂ B₃ = □-slide (□worm (⬭→⬭₀₀₁₁ (⬭-flip B₀)) (⬭→⬭₀₀₁₁ (⬭-flip B₁))
                                   (⬭→⬭₀₀₁₁ (⬭-flip B₂)) (⬭→⬭₀₀₁₁ (⬭-flip B₃)))

    □∙≡ : Bigon p p' → Bigon q q' → Bigon r r' → Bigon s s' → Square∙ p q r s → Square∙ p' q' r' s'
    □∙≡ B₀ B₁ B₂ B₃ = □∙-slide (□worm (⬭→⬭₀₀₁₁ (⬭-flip B₀)) (⬭→⬭₀₀₁₁ (⬭-flip B₁))
                                     (⬭→⬭₀₀₁₁ (⬭-flip B₂)) (⬭→⬭₀₀₁₁ (⬭-flip B₃)))

module _ {a b : A} {p p' q q' : a ≡ b} where

  opaque

    ⬭≡ : Bigon p p' → Bigon q q' → Bigon p q → Bigon p' q'
    ⬭≡ B₀ B₁ = ⬭-slide (⬭worm (⬭→⬭₀₀₁₁ (⬭-flip B₀)) (⬭→⬭₀₀₁₁ (⬭-flip B₁)))

module _ {a b c d e f : A} {p p' : a ≡ b} {q q' : b ≡ c} {r r' : c ≡ d} {s s' : e ≡ d} {t t' : f ≡ e} {u u' : a ≡ f} where

  opaque

    ⬡∙≡ : Bigon p p' → Bigon q q' → Bigon r r' → Bigon s s' → Bigon t t' → Bigon u u'
      → Hexagon∙ p q r s t u → Hexagon∙ p' q' r' s' t' u'
    ⬡∙≡ B₀ B₁ B₂ B₃ B₄ B₅ = ⬡∙-slide (⬡worm (⬭→⬭₀₀₁₁ (⬭-flip B₀)) (⬭→⬭₀₀₁₁ (⬭-flip B₁)) (⬭→⬭₀₀₁₁ (⬭-flip B₂))
                                           (⬭→⬭₀₀₁₁ (⬭-flip B₃)) (⬭→⬭₀₀₁₁ (⬭-flip B₄)) (⬭→⬭₀₀₁₁ (⬭-flip B₅)))

module _ {a b c d : A} {p : a ≡ b} {q : b ≡ c} {r : d ≡ c} {s : a ≡ d} where

  infixl 25 _□∙₀⬭_ _□∙₁⬭_ _□∙₂⬭_ _□∙₃⬭_
  infixr 30 _□∙₁□_ _□∙₂□_

  -- f₅ ══════ b₁ ──q₁───→ c₂
  -- ↑         ↑           ↑
  -- p₀'  ⬭    p₀    □     r₂
  -- │         │           │
  -- e₄ ══════ a₀ ──s₃───→ d₃
  --
  _□∙₀⬭_ : {p' : a ≡ b} → Square p r s q → Bigon p p' → Square p' r s q
  S □∙₀⬭ B = □≡ B refl refl refl S

  -- e₄ ──q₁'──→ f₅
  -- ║           ║
  -- ║     ⬭     ║
  -- ║           ║
  -- b₁ ──q₁───→ c₂
  -- ↑           ↑
  -- p₀    □     r₂
  -- │           │
  -- a₀ ──s₃───→ d₃
  --
  _□∙₁⬭_ : {q' : b ≡ c} → Square p r s q → Bigon q q' → Square p r s q'
  S □∙₁⬭ B = □≡ refl B refl refl S

  -- b₁ ──q₁───→ c₂ ══════ f₅
  -- ↑           ↑         ↑
  -- p₀    □     r₂   ⬭    r₂'
  -- │           │         │
  -- a₀ ──s₃───→ d₃ ══════ e₄
  --
  _□∙₂⬭_ : {r' : d ≡ c} → Square p r s q → Bigon r r' → Square p r' s q
  S □∙₂⬭ B = □≡ refl refl B refl S

  -- b₁ ──q₁───→ c₂
  -- ↑           ↑
  -- p₀    □     r₂
  -- │           │
  -- a₀ ──s₃───→ d₃
  -- ║           ║
  -- ║     ⬭     ║
  -- ║           ║
  -- e₄ ──s₃'──→ f₅
  --
  _□∙₃⬭_ : {s' : a ≡ d} → Square p r s q → Bigon s s' → Square p r s' q
  S □∙₃⬭ B = □≡ refl refl refl B S

  -- e₄ ──q₁'──→ f₅
  -- ↑           ↑
  -- p₀'   □     r₂'
  -- │           │
  -- b₁ ──q₁───→ c₂
  -- ↑           ↑
  -- p₀    □     r₂
  -- │           │
  -- a₀ ──s₃───→ d₃
  --
  _□∙₁□_ : {b' c' : A} {p' : b ≡ b'} {r' : c ≡ c'} {q' : b' ≡ c'}
    → Square p r s q → Square p' r' q q' → Hexagon₀₂₃₅ p p' q' r' r s
  S □∙₁□ T = S ∙h T

  -- b₁ ──q₁───→ c₂ ──q₁'──→ f₅
  -- ↑           ↑           ↑
  -- p₀    □     r₂    □     r₂'
  -- │           │           │
  -- a₀ ──s₃───→ d₃ ──s₃'──→ e₄
  --
  _□∙₂□_ : {c' d' : A} {q' : c ≡ c'} {r' : d' ≡ c'} {s' : d ≡ d'}
    → Square p r s q → Square r r' s' q' → Hexagon₀₁₃₄ p q q' r' s' s
  S □∙₂□ T = S ∙v T

  -- b₁ ──q₁───→ c₂ ──q₁'──→ f₅ ──q₁''───→ h₇
  -- ↑           ↑           ↑             ↑
  -- p₀    □     r₂    □     r₂'     □     r₂''
  -- │           │           │             │
  -- a₀ ──s₃───→ d₃ ──s₃'──→ e₄ ──s₃''───→ g₆
  --
  _□∙∙₂□_∙∙₂□_ : {c' d' c'' d'' : A} {q' : c ≡ c'} {r' : d' ≡ c'} {s' : d ≡ d'}
      {q'' : c' ≡ c''} {r'' : d'' ≡ c''} {s'' : d' ≡ d''}
    → Square p r s q → Square r r' s' q' → Square r' r'' s'' q''
    → Square p r'' (s ∙∙ s' ∙∙ s'') (q ∙∙ q' ∙∙ q'')
  _□∙∙₂□_∙∙₂□_ {q' = q'} {s' = s'} {q'' = q''} {s'' = s''} S T U i j =
    hcomp (λ k →
            λ { (i = i0) → S (~ k) j
              ; (i = i1) → U k j
              ; (j = i0) → doubleCompPath-filler s s' s'' k i
              ; (j = i1) → doubleCompPath-filler q q' q'' k i })
            (T i j)
  -- _□∙₂□_ {q' = q'} {s' = s'} S T = □-slide (□worm (⬭refl₀₀₁₁ p) (∙-fill₀₀₂₁ q q') (flipSquare T) (∙-fill₀₀₂₁ s s')) S


module _ {a b c : A} {p : a ≡ b} {q : b ≡ c} {r : a ≡ c} where

  -- c₂ ══════ c₂       c₂ ════════ c₂
  -- ↑         ↑        ↑           ↑
  -- r  ₀₂₂₁   q    ↦   q   ₁₂₂₀    r
  -- │         │        │           │
  -- a₀ ──p──→ b₁       b₁ ──p⁻¹──→ a₀
  --
  △₀₂₂₁→△₁₂₂₀ : Triangle₀₂₂₁ p q r → Triangle₁₂₂₀ p q r
  △₀₂₂₁→△₁₂₂₀ T = ∙-fill₁₂₂₀ p q □∙₂⬭ Triangle₀₂₂₁→compPath T


module _ {a b c d e : A} {p : a ≡ b} {q : b ≡ c} {r : d ≡ c} {s : e ≡ d} {t : a ≡ e} where

  --       b₁ ──v──→ f₅
  --      ^  \       /
  --     /    q₁ □  w
  --    p₀     \   /
  --   /        v v
  -- a₀          c₂
  -- │     ⬠     ↑
  -- t₄          r₂
  -- ↓           │
  -- e₄ ──s₃───→ d₃
  --
  _⬠∙₁△₀₁₂₂_ : {f : A} {v : b ≡ f} {w : f ≡ c}
    → Pentagon∙ p q r s t → Triangle₀₁₂₂ v w q → Hexagon₀₂₃₅ p v w r s t
  _⬠∙₁△₀₁₂₂_ {v = v} {w = w} P T =
    let S : Hexagon₀₂₃₅ p v w refl r (t ∙ s)
        S = ⬠∙→⬠₀₁₂₃ P □∙₁□ T
        T : Square refl r (sym r) refl
        T j k = r (~ j ∨ k)
        R : Square r s (sym s) (sym r)
        R = sym-fill₀₁₀₂ r (sym s)
    in □-slide
         (□worm (λ j k → (p ∙ v) j) (λ i k → w i)
                (flipSquare (R □∙₁□ T)) (λ i k → ∙-fill₀₀₂₁ t s i (~ k)))
         S

private
  Square→doubleCompPath : {a b c d : A} {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {x : a ≡ d}
    → Square (sym p) r q x → p ∙∙ q ∙∙ r ≡ x
  Square→doubleCompPath {p = p} {q} {r} S i j =
    hcomp (λ k →
            λ { (j = i0) → p (~ k)
              ; (j = i1) → r k
              ; (i = i1) → S j k })
            (q j)

--       b₁
--      ^  \
--     /    q₁
--    p₀     \
--   /  ⬠₁    v
-- a₀ ──⬠₌───→ c₂
-- │           ↑
-- t₄   ⬠₂     r₂
-- ↓           │
-- e₄ ──s₃───→ d₃
-- (2,3) cell
--
record Pentagon {A : Type ℓ} {a b c d e : A}
    (p : a ≡ b) (q : b ≡ c) (r : d ≡ c) (s : e ≡ d) (t : a ≡ e)
    : Type ℓ where
  constructor pentagon
  field ⬠₌ : a ≡ c
  field ⬠₁ : Triangle₀₁₂₀ (sym p) ⬠₌ q
  field ⬠₂ : Square t (sym r) ⬠₌ s

open Pentagon

module _ {a b c d e : A} {p : a ≡ b} {q : b ≡ c} {r : d ≡ c} {s : e ≡ d} {t : a ≡ e} where
  opaque

    --       b₁
    --      ^  \
    --     /    q₁                b₁
    --    p₀     \               ^  \
    --   /  ⬠₁    v             /    q₁
    -- a₀ ──⬠₌───→ c₂   ↦      p₀  ∙  \
    -- │           ↑          /        v
    -- t₄   ⬠₂     r₂       a₀ ──⬠₌───→ c₂
    -- ↓           │
    -- e₄ ──s₃───→ d₃
    --
    ⬠₁∙ : (P : Pentagon p q r s t) → Triangle∙ p q (P .⬠₌)
    ⬠₁∙ P = ap (p ∙_) (sym (△₀₁₂₀→△∙ (P .⬠₁))) ∙ compPathl-cancel p (P .⬠₌)

    --       b₁                   b₁
    --      ^  \                 ^  \
    --     /    q₁              /    q₁
    --    p₀     \             p₀     \
    --   /  ⬠₁    v           /        v
    -- a₀ ──⬠₌───→ c₂   ↦   a₀          c₂
    -- │           ↑        │     ∙     ↑
    -- t₄   ⬠₂     r₂       t₄          r₂
    -- ↓           │        ↓           │
    -- e₄ ──s₃───→ d₃       e₄ ──s₃───→ d₃
    --
    ⬠→⬠∙ : Pentagon p q r s t → Pentagon∙ p q r s t
    ⬠→⬠∙ P = ⬠₁∙ P ∙ sym (□→□∙₀₃ (P .⬠₂))

    --       b₁
    --      ^  \
    --     /    q₁          b₁ ────q₁────→ c₂
    --    p₀     \          ↑              ↑
    --   /  ⬠₁    v         p₀    ₀₁₂₄     s₃ ∙ r₂
    -- a₀ ──⬠₌───→ c₂   ↦   │              │
    -- │           ↑        a₀ ────t₄────→ e₄
    -- t₄   ⬠₂     r₂
    -- ↓           │
    -- e₄ ──s₃───→ d₃
    --
    ⬠→⬠₀₁₂₄ : Pentagon p q r s t → ⬠₀₁₂₄ p q r s t
    ⬠→⬠₀₁₂₄ = ⬠∙→⬠₀₁₂₄ ∘ ⬠→⬠∙

--      b₁ ──q₁──→ c₂
--     ^             \
--    p₀     ⬡₁       r₂
--   /                 v
-- a₀ ───────⬡₌───────→ d₃
--   \                 ^
--    u₅     ⬡₂       s₃
--     v             /
--      f₅ ──t₄──→ e₄
-- (3,3) cell
--
record Hexagon {A : Type ℓ} {a b c d e f : A}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
    (s : e ≡ d) (t : f ≡ e) (u : a ≡ f)
    : Type ℓ where
  constructor hexagon
  field ⬡₌ : a ≡ d
  field ⬡₁ : Square (sym p) r q ⬡₌
  field ⬡₂ : Square u (sym s) ⬡₌ t

open Hexagon

module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where
  opaque

    ⬡→⬡∙∙ : Hexagon p q r s t u → Hexagon∙∙ p q r s t u
    ⬡→⬡∙∙ H =
      (p ∙∙ q ∙∙ r)
        ≡⟨ Square→doubleCompPath (H .⬡₁) ⟩
      H .⬡₌
        ≡⟨ sym (Square→doubleCompPath (λ i j → H .⬡₂ i (~ j))) ⟩
      (u ∙∙ t ∙∙ s)
        ∎

    ⬡∙∙→⬡ : Hexagon∙∙ p q r s t u → Hexagon p q r s t u
    ⬡∙∙→⬡ H .⬡₌ = p ∙∙ q ∙∙ r
    ⬡∙∙→⬡ H .⬡₁ = ∙∙-fill₅₀₃₄ p q (sym r)
    ⬡∙∙→⬡ H .⬡₂ = flipSquare (symP (doubleCompPath-filler u t s ▷ sym H))

    ⬡→⬡₁₅₄₂ : Hexagon p q r s t u → Hexagon₁₅₄₂ p q r s t u
    ⬡→⬡₁₅₄₂ H = H .⬡₁ ∙h H .⬡₂

    ⬡→⬡₁₂₄₅ : Hexagon p q r s t u → Hexagon₁₂₄₅ p q r s t u
    ⬡→⬡₁₂₄₅ H = flipSquare (⬡→⬡₁₅₄₂ H)

    ⬡→⬡∙ : Hexagon p q r s t u → Hexagon∙ p q r s t u
    ⬡→⬡∙ = ⬡∙∙→⬡∙ ∘ ⬡→⬡∙∙

    ⬡∙→⬡ : Hexagon∙ p q r s t u → Hexagon p q r s t u
    ⬡∙→⬡ = ⬡∙∙→⬡ ∘ ⬡∙→⬡∙∙

    --      b₁ ──q₁──→ c₂
    --     ^             \
    --    p₀     ⬡₁       r₂         d₃ ─────r₂⁻¹──────→ c₂
    --   /                 v         ↑                   ↑
    -- a₀ ───────⬡₌───────→ d₃   ↦   u₅ ∙ t₄ ∙ s₃  ₀₃₂₁  q₁
    --   \                 ^         │                   │
    --    u₅     ⬡₂       s₃         a₀ ──────p₀───────→ b₁
    --     v             /
    --      f₅ ──t₄──→ e₄
    --
    ⬡→⬡₀₃₂₁ : Hexagon p q r s t u → Hexagon₀₃₂₁ p q r s t u
    ⬡→⬡₀₃₂₁ = ⬡∙→⬡₀₃₂₁ ∘ ⬡→⬡∙

    --                                   b₁ ──q₁──→ c₂
    --                                  ^             \
    -- c₂ ────r₂────→ d₃               p₀     ⬡₁       r₂
    -- ↑              ↑               /                 v
    -- p₀ ∙ q₁  ₀₂₃₅  t₄ ∙ s₃   ↦   a₀ ───────⬡₌───────→ d₃
    -- │              │               \                 ^
    -- a₀ ────u₅────→ f₅               u₅     ⬡₂       s₃
    --                                  v             /
    --                                   f₅ ──t₄──→ e₄
    --
    ⬡₀₂₃₅→⬡ : Hexagon₀₂₃₅ p q r s t u → Hexagon p q r s t u
    ⬡₀₂₃₅→⬡ H .⬡₌ = p ∙∙ q ∙∙ r
    ⬡₀₂₃₅→⬡ H .⬡₁ = ∙∙-fill₅₀₃₄ p q (sym r)
    ⬡₀₂₃₅→⬡ H .⬡₂ =
      □-slide (□worm (⬭refl₀₀₁₁ u) (□-symⱼ (∙-fill₀₀₂₁ t s)) (□-refl r (sym s))
                     (□-symⱼ (∙∙-fill₀₀₂₃ p q (sym r))))
              (flipSquare H)

    --      b₁ ──q₁──→ c₂
    --     ^             \
    --    p₀              r₂         c₂ ────r₂────→ d₃
    --   /                 v         ↑              ↑
    -- a₀        ⬡          d₃   ↦   p₀ ∙ q₁  ₀₂₃₅  t₄ ∙ s₃
    --   \                 ^         │              │
    --    u₅              s₃         a₀ ────u₅────→ f₅
    --     v             /
    --      f₅ ──t₄──→ e₄
    --
    ⬡→⬡₀₂₃₅ : Hexagon p q r s t u → Hexagon₀₂₃₅ p q r s t u
    ⬡→⬡₀₂₃₅ = ⬡∙→⬡₀₂₃₅ ∘ ⬡→⬡∙

    --      b₁ ──q₁──→ c₂
    --     ^             \
    --    p₀              r₂         b₁ ──q₁──(c₂)──r₂──→ d₃
    --   /                 v         ↑                    ↑
    -- a₀        ⬡          d₃   ↦   p₀       ₀₁₃₄        s₃
    --   \                 ^         │                    │
    --    u₅              s₃         a₀ ──u₅──(f₅)──t₄──→ e₄
    --     v             /
    --      f₅ ──t₄──→ e₄
    --
    ⬡→⬡₀₁₃₄ : Hexagon p q r s t u → Hexagon₀₁₃₄ p q r s t u
    ⬡→⬡₀₁₃₄ = ⬡∙→⬡₀₁₃₄ ∘ ⬡→⬡∙

    ⬡₀₁₃₄→⬡ : Hexagon₀₁₃₄ p q r s t u → Hexagon p q r s t u
    ⬡₀₁₃₄→⬡ = ⬡∙→⬡ ∘ ⬡₀₁₃₄→⬡∙

module _ {a b c d e f g h : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f}
  {v : c ≡ g} {x : g ≡ h} {w : d ≡ h} where

  -- g₆ ────x─────→ h₇
  -- ↑              ↑
  -- v      □       w
  -- │              │
  -- c₂ ────r₂────→ d₃
  -- ↑              ↑
  -- p₀ ∙ q₁  ₀₂₃₅  t₄ ∙ s₃
  -- │              │
  -- a₀ ────u₅────→ f₅
  --
  _⬡₀₂₃₅∙₂□_ : Hexagon₀₂₃₅ p q r s t u → Square v w r x → Octagon∙₀₃₄₇ p q v x w s t u
  H ⬡₀₂₃₅∙₂□ S =
    □-slide (□worm (⬭→⬭₀₀₁₁ (assoc p q v)) (⬭refl₀₀₁₁ x)
                   (⬭→⬭₀₀₁₁ (assoc t s w)) (⬭refl₀₀₁₁ u))
            (H □∙₁□ S)

  --      b₁ ──q₁──→ c₂ ──v──→ g₆
  --     ^             \         \
  --    p₀              r₂  □     x
  --   /                 v         v
  -- a₀        ⬡          d₃ ──w──→ h₇
  --   \                 ^
  --    u₅              s₃
  --     v             /
  --      f₅ ──t₄──→ e₄
  --
  _⬡₂□_ : Hexagon p q r s t u → Square v w r x → Octagon∙₀₃₄₇ p q v x w s t u
  H ⬡₂□ S = ⬡∙→⬡₀₂₃₅ (⬡→⬡∙ H) ⬡₀₂₃₅∙₂□ S

module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where

  ⬡-ap : ∀ {ℓ'} {B : Type ℓ'} (g : A → B) → Hexagon p q r s t u
    → Hexagon (ap g p) (ap g q) (ap g r) (ap g s) (ap g t) (ap g u)
  ⬡-ap g H .⬡₌ = ap g (H .⬡₌)
  ⬡-ap g H .⬡₁ = □-ap g (H .⬡₁)
  ⬡-ap g H .⬡₂ = □-ap g (H .⬡₂)

  opaque

    ⬡∙∙-ap : ∀ {ℓ'} {B : Type ℓ'} (g : A → B) → Hexagon∙∙ p q r s t u
      → Hexagon∙∙ (ap g p) (ap g q) (ap g r) (ap g s) (ap g t) (ap g u)
    ⬡∙∙-ap g H = sym (ap-∙∙ g p q r) ∙∙ ap (ap g) H ∙∙ ap-∙∙ g u t s

module _ {a b : A} (p : a ≡ b) where

  --      a₀ ══════ a₀
  --     /            \
  --    /              p
  --   /                v
  -- a₀        ⬡         b₁
  --   \                /
  --    p              /
  --     v            /
  --      b₁ ══════ b₁
  --
  ⬡refl : Hexagon refl refl p refl refl p
  ⬡refl .⬡₌ = p
  ⬡refl .⬡₁ i j = p (i ∧ j)
  ⬡refl .⬡₂ i j = p (i ∨ j)

  --      b₁ ══════ b₁
  --     ^            \
  --    p              \
  --   /                v
  -- a₀        ⬡         b₁
  --   \                ^
  --    \              p
  --     \            /
  --      a₀ ══════ a₀
  --
  ⬡refl' : Hexagon p refl refl p refl refl
  ⬡refl' .⬡₌ = p
  ⬡refl' .⬡₁ i j = p (i ∨ ~ j) 
  ⬡refl' .⬡₂ i j = p (i ∧ ~ j)

--      a₀ ──p₀──→ b₁
--     ^             \
--    u₅⁻¹            q₁
--   /                 v
-- f₅      ₅₀₁₂₃₄       c₂
--   \                 ^
--    t₄              r₂⁻¹
--     v             /
--      e₄ ──s₃──→ d₃
--
Hexagon₅₀₁₂₃₄ : ⬡Shape A
Hexagon₅₀₁₂₃₄ p q r s t u = Hexagon (sym u) p q (sym r) s t

--      f₅ ──u₅⁻¹──→ a₀
--     ^               \
--    t₄⁻¹              p₀
--   /                   v
-- e₄       ₄₅₀₁₂₃        b₁
--   \                   ^
--    s₃                q₁⁻¹
--     v               /
--      d₃ ──r₂⁻¹──→ c₂
--
Hexagon₄₅₀₁₂₃ : ⬡Shape A
Hexagon₄₅₀₁₂₃ p q r s t u = Hexagon (sym t) (sym u) p (sym q) (sym r) s

--      d₃ ──s₃⁻¹──→ e₄
--     ^               \
--    r₂                t₄⁻¹
--   /                   v
-- c₂       ₂₃₄₅₀₁        f₅
--   \                   ^
--    q₁⁻¹              u₅
--     v               /
--      b₁ ──p₀⁻¹──→ a₀
--
Hexagon₂₃₄₅₀₁ : ⬡Shape A
Hexagon₂₃₄₅₀₁ p q r s t u = Hexagon r (sym s) (sym t) u (sym p) (sym q)

Hexagon₁₂₃₄₅₀ : ⬡Shape A
Hexagon₁₂₃₄₅₀ p q r s t u = Hexagon q r (sym s) t u (sym p)

Hexagon₀₅₄₃₂₁ : ⬡Shape A
Hexagon₀₅₄₃₂₁ p q r s t u = Hexagon u t s r q p

--      b₁ ──p₀⁻¹──→ a₀
--     ^               \
--    q₁⁻¹              u₅
--   /                   v
-- c₂       ₂₁₀₅₄₃        f₅
--   \                   ^
--    r₂                t₄⁻¹
--     v               /
--      d₃ ──s₃⁻¹──→ e₄
--
Hexagon₂₁₀₅₄₃ : ⬡Shape A
Hexagon₂₁₀₅₄₃ p q r s t u = Hexagon (sym q) (sym p) u (sym t) (sym s) r

module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where

  --      b₁ ──q₁──→ c₂                 a₀ ──p₀──→ b₁
  --     ^             \               ^             \
  --    p₀              r₂            u₅⁻¹            q₁
  --   /                 v           /                 v
  -- a₀        ⬡          d₃   ↦   f₅      ₅₀₁₂₃₄       c₂
  --   \                 ^           \                 ^
  --    u₅              s₃            t₄              r₂⁻¹
  --     v             /               v             /
  --      f₅ ──t₄──→ e₄                 e₄ ──s₃──→ d₃
  --
  ⬡→⬡₅₀₁₂₃₄ : Hexagon p q r s t u → Hexagon₅₀₁₂₃₄ p q r s t u
  ⬡→⬡₅₀₁₂₃₄ H = ⬡∙→⬡ (⬡∙→⬡∙₅₀₁₂₃₄ (⬡→⬡∙ H))

module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where

  --      b₁ ──q₁──→ c₂                 f₅ ──u₅⁻¹──→ a₀
  --     ^             \               ^               \
  --    p₀              r₂            t₄⁻¹              p₀
  --   /                 v           /                   v
  -- a₀        ⬡          d₃   ↦   e₄       ₄₅₀₁₂₃        b₁
  --   \                 ^           \                   ^
  --    u₅              s₃            s₃                q₁⁻¹
  --     v             /               v               /
  --      f₅ ──t₄──→ e₄                 d₃ ──r₂⁻¹──→ c₂
  --
  ⬡→⬡₄₅₀₁₂₃ : Hexagon p q r s t u → Hexagon₄₅₀₁₂₃ p q r s t u
  ⬡→⬡₄₅₀₁₂₃ H = ⬡→⬡₅₀₁₂₃₄ (⬡→⬡₅₀₁₂₃₄ H)

module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where

  --      b₁ ──q₁──→ c₂                 d₃ ──s₃⁻¹──→ e₄
  --     ^             \               ^               \
  --    p₀              r₂            r₂                t₄⁻¹
  --   /                 v           /                   v
  -- a₀        ⬡          d₃   ↦   c₂       ₂₃₄₅₀₁        f₅
  --   \                 ^           \                   ^
  --    u₅              s₃            q₁⁻¹              u₅
  --     v             /               v               /
  --      f₅ ──t₄──→ e₄                 b₁ ──p₀⁻¹──→ a₀
  --
  ⬡→⬡₂₃₄₅₀₁ : Hexagon p q r s t u → Hexagon₂₃₄₅₀₁ p q r s t u
  ⬡→⬡₂₃₄₅₀₁ H = ⬡→⬡₄₅₀₁₂₃ (⬡→⬡₄₅₀₁₂₃ H)

module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where

  --      b₁ ──q──→ c₂                 c₂ ──r──→ d₃
  --     ^            \               ^            \
  --    p              r             q              s⁻¹
  --   /                v           /                v
  -- a₀        ⬡         d₃   ↦   b₁     ₁₂₃₄₅₀       e₄
  --   \                ^           \                ^
  --    u              s             p⁻¹            t
  --     v            /               v            /
  --      f₅ ──t──→ e₄                 a₀ ──u──→ f₅
  --
  ⬡→⬡₁₂₃₄₅₀ : Hexagon p q r s t u → Hexagon₁₂₃₄₅₀ p q r s t u
  ⬡→⬡₁₂₃₄₅₀ H = ⬡→⬡₅₀₁₂₃₄ (⬡→⬡₂₃₄₅₀₁ H)

module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where
  ⬡→⬡₀₅₄₃₂₁ : Hexagon p q r s t u → Hexagon₀₅₄₃₂₁ p q r s t u
  ⬡→⬡₀₅₄₃₂₁ H .⬡₌ = ⬡₌ H
  ⬡→⬡₀₅₄₃₂₁ H .⬡₁ = □-symⱼ (⬡₂ H)
  ⬡→⬡₀₅₄₃₂₁ H .⬡₂ = □-symⱼ (⬡₁ H)

module _ {a b c d e f : A}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : e ≡ d} {t : f ≡ e} {u : a ≡ f} where

  --      b₁ ──q₁──→ c₂                 b₁ ──p₀⁻¹──→ a₀
  --     ^             \               ^               \
  --    p₀              r₂            q₁⁻¹              u₅
  --   /                 v           /                   v
  -- a₀        ⬡          d₃   ↦   c₂       ₂₁₀₅₄₃        f₅
  --   \                 ^           \                   ^
  --    u₅              s₃            r₂                t₄⁻¹
  --     v             /               v               /
  --      f₅ ──t₄──→ e₄                 d₃ ──s₃⁻¹──→ e₄
  --
  ⬡→⬡₂₁₀₅₄₃ : Hexagon p q r s t u → Hexagon₂₁₀₅₄₃ p q r s t u
  ⬡→⬡₂₁₀₅₄₃ H = ⬡→⬡₄₅₀₁₂₃ (⬡→⬡₀₅₄₃₂₁ H)

  --                                   b₁ ──q₁──→ c₂
  --                                  ^             \
  -- e₄ ──s₃──∙──r₂⁻¹──→ c₂          p₀              r₂
  -- ↑                   ↑          /                 v
  -- t₄      ₅₄₂₁        q₁   ↦   a₀        ⬡          d₃
  -- │                   │          \                 ^
  -- f₅ ──u₅⁻¹──∙──p₀──→ b₁          u₅              s₃
  --                                  v             /
  --                                   f₅ ──t₄──→ e₄
  --
  ⬡₅₄₂₁→⬡ : Hexagon₅₄₂₁ p q r s t u → Hexagon p q r s t u
  ⬡₅₄₂₁→⬡ S = ⬡→⬡₀₅₄₃₂₁ (⬡→⬡₅₀₁₂₃₄ (⬡₀₁₃₄→⬡ S))

  --      b₁ ──q₁──→ c₂
  --     ^             \
  --    p₀              r₂         e₄ ──s₃──∙──r₂⁻¹──→ c₂
  --   /                 v         ↑                   ↑
  -- a₀        ⬡          d₃   ↦   t₄      ₅₄₂₁        q₁
  --   \                 ^         │                   │
  --    u₅              s₃         f₅ ──u₅⁻¹──∙──p₀──→ b₁
  --     v             /
  --      f₅ ──t₄──→ e₄
  --
  ⬡→⬡₅₄₂₁ : Hexagon p q r s t u → Hexagon₅₄₂₁ p q r s t u
  ⬡→⬡₅₄₂₁ H = ⬡→⬡₀₁₃₄ (⬡→⬡₁₂₃₄₅₀ (⬡→⬡₀₅₄₃₂₁ H))

module _ {a b c d e f : A}
  {p p' : a ≡ b} {q q' : b ≡ c} {r r' : c ≡ d} {s s' : e ≡ d} {t t' : f ≡ e} {u u' : a ≡ f} where

  ⬡≡ : Bigon p p' → Bigon q q' → Bigon r r' → Bigon s s' → Bigon t t' → Bigon u u'
    → Hexagon p q r s t u → Hexagon p' q' r' s' t' u'
  ⬡≡ B₀ B₁ B₂ B₃ B₄ B₅ H = ⬡∙→⬡ (⬡∙≡ B₀ B₁ B₂ B₃ B₄ B₅ (⬡→⬡∙ H))

opaque
  -- Taken from https://1lab.dev/Cat.Reasoning.html#12719
  ≡-prism : ∀ {x y z u v w : A} {a : u ≡ v} {b : v ≡ w} {c : u ≡ w}
        → {d : u ≡ x} {e : v ≡ y} {f : w ≡ z}
        → {g : x ≡ y} {h : y ≡ z} {i : x ≡ z}
        → a ∙ b ≡ c
        → a ∙ e ≡ d ∙ g
        → b ∙ f ≡ e ∙ h
        → c ∙ f ≡ d ∙ i
        → g ∙ h ≡ i
  ≡-prism {a = a} {b} {c} {d} {e} {f} {g} {h} {i} top left right front =
   g ∙ h
     ≡⟨ ap₂ _∙_ (lUnit g ∙ sym (ap (_∙ g) (lCancel d)) ∙ sym (assoc _ _ _) ∙ sym (ap (sym d ∙_) left))
                (lUnit h ∙ sym (ap (_∙ h) (lCancel e)) ∙ sym (assoc _ _ _) ∙ sym (ap (sym e ∙_) right)) ⟩
   (sym d ∙ (a ∙ e)) ∙ (sym e ∙ (b ∙ f))
     ≡⟨ ➀ ∙ ➁ ⟩
   (sym d ∙ a) ∙ (b ∙ f)
     ≡⟨ ➂ ⟩
   sym d ∙ (a ∙ b) ∙ f
     ≡⟨ ap (λ - → sym d ∙ - ∙ f) top ⟩
   sym d ∙ c ∙ f
     ≡⟨ ap (sym d ∙_) front ∙ assoc _ _ _ ∙ ap (_∙ i) (lCancel d) ∙ sym (lUnit i) ⟩
   i
     ∎
   where
    ➀ : (sym d ∙ (a ∙ e)) ∙ (sym e ∙ (b ∙ f)) ≡ (sym d ∙ (a ∙ e) ∙ sym e) ∙ b ∙ f
    ➀ = assoc (sym d ∙ a ∙ e) (sym e) (b ∙ f) ∙ ap (_∙ (b ∙ f)) (sym (assoc (sym d) (a ∙ e) (sym e)))
    ➁ : (sym d ∙ (a ∙ e) ∙ sym e) ∙ b ∙ f ≡ (sym d ∙ a) ∙ b ∙ f
    ➁ = ap (λ - → (sym d ∙ -) ∙ (b ∙ f)) (sym (assoc _ _ _) ∙ ap (a ∙_) (rCancel e) ∙ sym (rUnit a))
    ➂ : (sym d ∙ a) ∙ b ∙ f ≡ sym d ∙ (a ∙ b) ∙ f
    ➂ = sym (assoc (sym d) a (b ∙ f)) ∙ ap (sym d ∙_) (assoc _ _ _)

module _ {ℓ'} {B : Type ℓ'} (f : A → B) {a b c : A} (p : a ≡ b) (q : b ≡ c)
  {p' : f a ≡ f b} {q' : f b ≡ f c} {r' : f a ≡ f c} where

  --              b₁' ═══════════════════════ c₂'
  --              ↑  ^                       /↑
  --              │   ap f q                / │
  --              │    \        □          /  │
  --              │     \                 /   │
  --              │      \               /    │
  --              │       \             /     │
  --              │        b₁ ──q'──→ c₂      │
  --              │        ↑          ↑       │
  -- ap f (p ∙ q) │   □    p'   □     r'  □   r'
  --              │        │          │       │
  --              │        a₀ ═══════ a₀      │
  --              │       /             \     │
  --              │      /               \    │
  --              │     /       □         \   │
  --              │    /                   \  │
  --              │   /                     \ │
  --              │  /                       \│
  --              a₀' ═══════════════════════ a₀'
  --
  ap-∙-△₀₁₂₀ : Bigon (ap f p) p' → Bigon (ap f q) q' → Triangle₀₁₂₀ p' q' r' → Bigon (ap f (p ∙ q)) r'
  ap-∙-△₀₁₂₀ P Q = □-slide (□worm (□-ap f (∙-fill₀₀₂₁ p q) □∙₃⬭ P) (⬭→⬭₀₁₁₁ Q) (⬭refl₀₀₁₁ r') (⬭refl₀₀₁₁ refl))
