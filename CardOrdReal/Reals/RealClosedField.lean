/-!
# RealClosedField

Axiomatic characterization of a **Real Closed Field** (RCF),
inspired by `math-comp/real-closed` (Coq/SSReflect).

A field `K` is *real closed* iff:
1. It is a **linearly ordered field** (`0 < 1`, compatible `+` and `*`).
2. Every **nonnegative element has a square root** (`0 ≤ x → ∃ y, y * y = x`).
3. Every **odd-degree polynomial** over `K` has a root in `K` (IVT for polynomials).

By Tarski's theorem, the first-order theory of `ℝ` is **completely captured** by RCF
and is **decidable** (quantifier elimination)!
-/

namespace RealClosedField

/-- Simple polynomial representation as a list of coefficients `[a₀, a₁, ..., aₙ]`
meaning `a₀ + a₁ x + ... + aₙ xⁿ`. -/
def evalPoly {K : Type} [Zero K] [One K] [Add K] [Mul K] : List K → K → K
  | [], _ => 0
  | a :: as, x => a + x * evalPoly as x

/-- Typeclass specifying a **Real Closed Field** (zero Mathlib!). -/
class RCF (K : Type) extends Zero K, One K, Add K, Neg K, Mul K, Inv K, LE K, LT K where
  -- Ring axioms
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  zero_add : ∀ a : K, 0 + a = a
  add_neg_cancel : ∀ a : K, a + -a = 0
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  one_mul : ∀ a : K, 1 * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  -- Field axioms
  zero_ne_one : (0 : K) ≠ 1
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * a⁻¹ = 1
  -- Total order axioms
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ {a b c : K}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : K}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  add_le_add_left : ∀ {a b : K} (c : K), a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ {a b : K}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  -- Real closed axioms:
  /-- Every nonnegative element has a square root. -/
  exists_sqrt : ∀ {a : K}, 0 ≤ a → ∃ y : K, y * y = a
  /-- Every monic odd-degree polynomial (degree `2k + 1`) has a root. -/
  odd_poly_has_root : ∀ (cs : List K), cs.length % 2 = 1 →
    ∃ r : K, evalPoly (cs ++ [1]) r = 0

/-- Every square in a real closed field is nonnegative! -/
theorem sq_nonneg {K : Type} [RCF K] (a : K) : (0 : K) ≤ a * a := by
  rcases RCF.le_total 0 a with h | h
  · exact RCF.mul_nonneg h h
  · have hneg : (0 : K) ≤ -a := by
      have h1 := RCF.add_le_add_left (-a) h
      have hz : -a + 0 = -a := by
        rw [RCF.add_comm, RCF.zero_add]
      have h0 : -a + a = 0 := by
        rw [RCF.add_comm, RCF.add_neg_cancel]
      rw [hz, h0] at h1
      exact h1
    have hsq : (-a) * (-a) = a * a := by
      -- standard ring identity from RCF axioms (left as exercise)
      have h_neg_mul : ∀ x y : K, (-x) * y = -(x * y) := by
        intro x y
        have hadd : x * y + (-x) * y = 0 := by
          rw [RCF.mul_comm x y, RCF.mul_comm (-x) y, ← RCF.left_distrib, RCF.add_neg_cancel]
          -- y * 0 = 0
          have hm0 : y * 0 = 0 := by
            have hd : y * 0 + y * 0 = y * 0 := by
              rw [← RCF.left_distrib, RCF.zero_add]
            have := congrArg (fun t => -(y * 0) + t) hd
            simpa [← RCF.add_assoc, RCF.add_comm (-(y * 0)) (y * 0), RCF.add_neg_cancel, RCF.zero_add] using this
          exact hm0
        have := congrArg (fun t => -(x * y) + t) hadd
        have hrhs : -(x * y) + (0 : K) = -(x * y) := by rw [RCF.add_comm, RCF.zero_add]
        have hlhs : -(x * y) + (x * y + (-x) * y) = (-x) * y := by
          rw [← RCF.add_assoc, RCF.add_comm (-(x * y)) (x * y), RCF.add_neg_cancel, RCF.zero_add]
        rw [hlhs, hrhs] at this
        exact this
      have h_neg_neg : ∀ x : K, -(-x) = x := by
        intro x
        have h0 : -x + x = 0 := by rw [RCF.add_comm, RCF.add_neg_cancel]
        have := congrArg (fun t => -(-x) + t) h0
        have hl : -(-x) + (-x + x) = x := by
          rw [← RCF.add_assoc, RCF.add_comm (-(-x)) (-x), RCF.add_neg_cancel, RCF.zero_add]
        have hr : -(-x) + 0 = -(-x) := by rw [RCF.add_comm, RCF.zero_add]
        rw [hl, hr] at this
        exact this.symm
      rw [h_neg_mul, RCF.mul_comm a (-a), h_neg_mul, RCF.mul_comm a a, h_neg_neg]
    rw [← hsq]
    exact RCF.mul_nonneg hneg hneg

end RealClosedField
