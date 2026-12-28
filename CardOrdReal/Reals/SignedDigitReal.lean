/-!
# SignedDigitReal

Exact real arithmetic via **signed binary digits** `d ∈ {-1, 0, +1}`
(Avizienis / redundant binary representation, used in `ROSCoq` and
Haskell exact-real libraries).

A stream `d : Nat → SDigit` represents the real number in `[-1, 1]`:
  `val(d) = ∑_{k=0}^∞ d_k / 2^(k+1)`

Why signed digits instead of normal binary `{0, 1}`?
In normal binary, you can't output the first digit of `0.0111... + 0.1000...`
without looking arbitrarily far ahead (carry propagation).
With `-1`, you can emit **redundantly** and stay online/computable!
-/

namespace SignedDigitReal

/-- Signed binary digit: `-1`, `0`, or `+1`. -/
inductive SDigit where
  | neg : SDigit -- -1
  | zero : SDigit --  0
  | pos : SDigit -- +1
deriving Repr, DecidableEq

namespace SDigit

def toInt : SDigit → Int
  | .neg => -1
  | .zero => 0
  | .pos => 1

def toRat : SDigit → Rat
  | .neg => -1
  | .zero => 0
  | .pos => 1

def negate : SDigit → SDigit
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

theorem negate_negate (d : SDigit) : d.negate.negate = d := by cases d <;> rfl

end SDigit

/-- A signed-digit stream representing a real number in `[-1, 1]`. -/
abbrev SDReal := Nat → SDigit

namespace SDReal

/-- `0 = 0.000000...` -/
def zero : SDReal := fun _ => .zero

/-- `1 = 0.111111... = ∑ 1/2^(k+1) = 1` -/
def one : SDReal := fun _ => .pos

/-- `-1 = 0.(-1)(-1)(-1)... = -1` -/
def negOne : SDReal := fun _ => .neg

/-- `1/2 = 0.100000...` -/
def half : SDReal
  | 0 => .pos
  | _ + 1 => .zero

/-- `1/3 = 0.010101... = 1/4 + 1/16 + 1/64 + ... = 1/3` -/
def third : SDReal
  | n => if n % 2 == 1 then .pos else .zero

/-- Exact negation is pointwise digit negation (zero carry!). -/
def negate (x : SDReal) : SDReal := fun n => (x n).negate

theorem negate_negate (x : SDReal) : negate (negate x) = x := by
  funext n
  exact SDigit.negate_negate (x n)

/-- Partial sum of the first `N` digits as an exact rational number. -/
def partialSum (x : SDReal) : Nat → Rat
  | 0 => 0
  | n + 1 => partialSum x n + (x n).toRat / (Nat.pow 2 (n + 1) : Rat)

-- Watch redundant signed-digit streams converge!
#eval partialSum one 4 -- 15/16
#eval partialSum one 8 -- 255/256
#eval partialSum third 4 -- 5/16   = 0.3125
#eval partialSum third 8 -- 85/256 = 0.33203125
#eval partialSum (negate half) 4 -- -1/2

/-- `1 / 2^n` as a rational. -/
def invPow2 : Nat → Rat
  | 0 => 1
  | n + 1 => invPow2 n / 2

/-- Absolute value on `Rat`. -/
def qabs (q : Rat) : Rat := if q < 0 then -q else q

/--
Two signed-digit streams denote the **same real number** iff their partial sums
stay within `2 / 2^n` (tail bound for `∑_{k ≥ n} |d_k - e_k| / 2^(k+1) ≤ 2 / 2^n`).
-/
def equiv (x y : SDReal) : Prop :=
  ∀ n : Nat, qabs (partialSum x n - partialSum y n) ≤ invPow2 n + invPow2 n

/--
Alternative representation of `1/2`: `0.011111... = 1/4 + 1/8 + 1/16 + ... = 1/2`.
Demonstrates **redundancy** (distinct streams, same real!).
-/
def halfAlt : SDReal
  | 0 => .zero
  | _ + 1 => .pos

#eval partialSum half 6 -- 1/2
#eval partialSum halfAlt 6 -- 31/64  (diff = 1/64 ≤ 2/64!)
#eval qabs (partialSum half 6 - partialSum halfAlt 6) -- 1/64

end SDReal

end SignedDigitReal
