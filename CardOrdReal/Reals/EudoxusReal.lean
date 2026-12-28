import Aesop

/-!
# EudoxusReal

Constructs the real numbers **directly from `ℤ` without ever defining `ℚ`**!

A Eudoxus real is an *almost-homomorphism* (slope) `f : Int → Int`:
  `∃ C : Int, ∀ m n : Int, |f (m + n) - f m - f n| ≤ C`
Two almost-homomorphisms represent the same real iff their difference is bounded:
  `∃ C : Int, ∀ n : Int, |f n - g n| ≤ C`

Think of `f n ≈ ⌊x * n⌋`!
- **Addition**: pointwise `(f + g) n = f n + g n`
- **Multiplication**: **function composition** `(f * g) n = f (g n)`!
- **Negation**: `(-f) n = -f n`
-/

namespace EudoxusReal

/-- Absolute value on `Int`. -/
def iabs (a : Int) : Int := if a < 0 then -a else a

/-- A function `f : Int → Int` is bounded if `∃ C, ∀ n, |f n| ≤ C`. -/
def Bounded (f : Int → Int) : Prop := ∃ C : Int, 0 ≤ C ∧ ∀ n : Int, iabs (f n) ≤ C

/-- An almost-homomorphism `f : Int → Int` (a Eudoxus pre-real). -/
def IsAlmostHom (f : Int → Int) : Prop :=
  ∃ C : Int, 0 ≤ C ∧ ∀ m n : Int, iabs (f (m + n) - f m - f n) ≤ C

/-- Bundled Eudoxus pre-real. -/
structure PreReal where
  f : Int → Int
  almostHom : IsAlmostHom f

namespace PreReal

/-- Equivalence: `f ≈ g` iff `n ↦ f n - g n` is bounded. -/
def equiv (a b : PreReal) : Prop := Bounded (fun n => a.f n - b.f n)

instance setoid : Setoid PreReal where
  r := equiv
  iseqv := ⟨
    fun a => ⟨0, by decide, fun n => by unfold iabs; dsimp only at *; omega⟩,
    fun ⟨C, hC, h⟩ => ⟨
      C,
      hC,
      fun n => by
        have hn := h n
        unfold iabs at hn ⊢
        simp_all only [ge_iff_le]
        split
        next h_1 =>
          split at hn
          next h_2 => grind only
          next h_2 =>
            simp_all only [Int.not_lt, Int.sub_nonneg]
            grind only
        next h_1 =>
          simp_all only [Int.not_lt, Int.sub_nonneg]
          split at hn
          next h_2 => grind only
          next h_2 =>
            simp_all only [Int.not_lt, Int.sub_nonneg]
            grind only
    ⟩,
    fun ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩ => ⟨
      C₁ + C₂,
      by omega,
      fun n => by
        have a1 := h₁ n
        have a2 := h₂ n
        unfold iabs at a1 a2 ⊢
        grind only [#9fc5, #6bc9, #4a39]
    ⟩
  ⟩

/-- Embed an integer `k : ℤ` as the exact homomorphism `n ↦ k * n`. -/
def ofInt (k : Int) : PreReal where
  f n := k * n
  almostHom := ⟨
    0,
    by decide,
    fun m n => by
      have : k * (m + n) - k * m - k * n = 0 := by
        rw [Int.mul_add]
        omega
      rw [this]
      unfold iabs
      omega
  ⟩

def zero : PreReal := ofInt 0
def one : PreReal := ofInt 1

/-- Pointwise addition of almost-homomorphisms. -/
def add (a b : PreReal) : PreReal where
  f n := a.f n + b.f n
  almostHom := by
    obtain ⟨C₁, hC₁, h₁⟩ := a.almostHom
    obtain ⟨C₂, hC₂, h₂⟩ := b.almostHom
    refine ⟨C₁ + C₂, by omega, fun m n => ?_⟩
    have a1 := h₁ m n
    have a2 := h₂ m n
    unfold iabs at a1 a2 ⊢
    grind only [#bac5, #a923, #6169]

/-- Pointwise negation. -/
def neg (a : PreReal) : PreReal where
  f n := - a.f n
  almostHom := by
    obtain ⟨C, hC, h⟩ := a.almostHom
    refine ⟨C, hC, fun m n => ?_⟩
    have a1 := h m n
    unfold iabs at a1 ⊢
    grind only [#2bbd, #6169]

/-- Sample: `n ↦ n / 2` (represents `1/2`, with error `≤ 1`!). -/
def half : PreReal where
  f n := n / 2
  almostHom := ⟨
    2,
    by decide,
    fun m n => by
      unfold iabs
      grind only [#6104]
  ⟩

end PreReal

/-- The Eudoxus real numbers `ℝ = PreReal / (bounded difference)`. -/
def EReal : Type := Quotient PreReal.setoid

namespace EReal

def mk (a : PreReal) : EReal := Quotient.mk PreReal.setoid a
def ofInt (k : Int) : EReal := mk (PreReal.ofInt k)
def zero : EReal := ofInt 0
def one : EReal := ofInt 1
def half : EReal := mk PreReal.half

def add (x y : EReal) : EReal :=
  Quotient.lift₂
    (fun a b => mk (PreReal.add a b))
    (fun a₁ b₁ a₂ b₂ ha hb =>
      Quotient.sound (by
        obtain ⟨C₁, hC₁, h₁⟩ := ha
        obtain ⟨C₂, hC₂, h₂⟩ := hb
        refine ⟨C₁ + C₂, by omega, fun n => ?_⟩
        have u := h₁ n
        have v := h₂ n
        change iabs ((a₁.f n + b₁.f n) - (a₂.f n + b₂.f n)) ≤ C₁ + C₂
        unfold iabs at u v ⊢
        grind only [#eb76, #bc40, #365f]))
    x y

/-- `1/2 + 1/2 = 1` in Eudoxus reals! -/
theorem half_add_half : add half half = one := by
  apply Quotient.sound
  refine ⟨2, by decide, fun n => ?_⟩
  change iabs ((n / 2 + n / 2) - 1 * n) ≤ 2
  unfold iabs
  omega

end EReal

end EudoxusReal
