/-!
# ComputableReal

A computable real number representation with explicit modulus of convergence,
Bishop-style regular Cauchy sequence (different from `Timeroot/ComputableReal`'s nested-interval `ComputableℝSeq` quotiented by Mathlib `ℝ`).

Unlike Mathlib's noncomputable `Real`, these numbers can be evaluated (`#eval`)
to arbitrary rational precision!
-/

namespace ComputableReal

/-- Absolute value on `Rat`. -/
def qabs (q : Rat) : Rat := if q < 0 then -q else q

/-- `1 / 2^n` as a rational, defined recursively so `invPow2_nonneg` and halving are trivial. -/
def invPow2 : Nat → Rat
  | 0 => 1
  | n + 1 => invPow2 n / 2

private theorem invPow2_nonneg : ∀ n : Nat, (0 : Rat) ≤ invPow2 n
  | 0 => by decide
  | n + 1 => by
    have ih := invPow2_nonneg n
    unfold invPow2
    grind

/--
A computable real number: a sequence `approx : Nat → Rat` such that
`|approx n - approx m| ≤ 1 / 2^n` whenever `n ≤ m`.
(This is a "regular" Cauchy sequence in Bishop's sense!)
-/
structure CReal where
  approx : Nat → Rat
  regular : ∀ {n m : Nat}, n ≤ m → qabs (approx n - approx m) ≤ invPow2 n

namespace CReal

/-- Constant computable real for any rational `q`. -/
def ofRat (q : Rat) : CReal where
  approx _ := q
  regular {n _} _ := by
    unfold qabs
    have hq : q - q = 0 := by grind
    rw [hq]
    have h0 : (if (0 : Rat) < 0 then -0 else 0) = 0 := by decide
    exact invPow2_nonneg n

def zero : CReal := ofRat 0
def one : CReal := ofRat 1

/-- Computable negation. -/
def neg (x : CReal) : CReal where
  approx n := -(x.approx n)
  regular h := by
    have hx := x.regular h
    unfold qabs at hx ⊢
    grind

/-- Computable addition: shift precision by `+1` so errors `1/2^(n+1) + 1/2^(n+1) = 1/2^n`. -/
def add (x y : CReal) : CReal where
  approx n := x.approx (n + 1) + y.approx (n + 1)
  regular {n m} h := by
    have h' : n + 1 ≤ m + 1 := Nat.succ_le_succ h
    have hx := x.regular h'
    have hy := y.regular h'
    have hhalf : invPow2 (n + 1) + invPow2 (n + 1) = invPow2 n := by
      change invPow2 n / 2 + invPow2 n / 2 = invPow2 n
      grind
    unfold qabs at hx hy ⊢
    grind

/-- Computable equivalence (extensional equality of real values). -/
def equiv (x y : CReal) : Prop := ∀ n : Nat, qabs (x.approx n - y.approx n) ≤ invPow2 n + invPow2 n

/-- Pretty-print a rational approximation at precision `1/2^n`. -/
def approxAt (x : CReal) (n : Nat) : Rat := x.approx n

/-- One step of Newton's method for `√2`: `r ↦ (r + 2/r) / 2`. -/
def sqrt2Iter : Nat → Rat
  | 0 => 1
  | n + 1 =>
    let r := sqrt2Iter n
    (r + 2 / r) / 2

-- Watch it actually compute!
#eval sqrt2Iter 0 -- 1
#eval sqrt2Iter 1 -- 3/2   = 1.5
#eval sqrt2Iter 2 -- 17/12 = 1.41666...
#eval sqrt2Iter 3 -- 577/408 = 1.414215686...
#eval approxAt (add (ofRat (1 / 2)) (ofRat (1 / 3))) 4 -- 5/6

end CReal

end ComputableReal
