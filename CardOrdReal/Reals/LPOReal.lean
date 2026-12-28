/-!
# LPOReal

Constructive reals augmented with **LPO** (Limited Principle of Omniscience),
inspired by `roglo/coq_real`.

LPO states: every binary sequence either contains a `true` or is constantly `false`.
It is strictly weaker than full Excluded Middle (`LEM`), yet **just enough**
to prove decidability of equality and trichotomy on **regular** Cauchy reals!
-/

namespace LPOReal

/-- The Limited Principle of Omniscience (LPO). -/
def LPO : Prop := ∀ f : Nat → Bool, (∃ n : Nat, f n = true) ∨ (∀ n : Nat, f n = false)

/-- Absolute value on `Rat`. -/
def qabs (q : Rat) : Rat := if q < 0 then -q else q

/-- `1 / 2^n` as a rational. -/
def invPow2 : Nat → Rat
  | 0 => 1
  | n + 1 => invPow2 n / 2

/--
A Bishop-style **regular** Cauchy sequence of rationals:
`|approx n - approx m| ≤ 1 / 2^n` for all `n ≤ m`.
(This ensures `|approx k - L| ≤ 1 / 2^k`, so `|approx k| > 1 / k` genuinely
implies `L ≠ 0` and determines the sign of `L`!)
-/
structure SeqReal where
  approx : Nat → Rat
  regular : ∀ {n m : Nat}, n ≤ m → qabs (approx n - approx m) ≤ invPow2 n

namespace SeqReal

/--
Predicate testing whether `|x_{n+1}| > 1/(n+1)` (rational decidable test!).
Because `2^k > k` for all `k ≥ 1` and `x` is regular, `true` genuinely certifies `x ≠ 0`.
-/
def isApartAt (x : SeqReal) (n : Nat) : Bool :=
  let absQ := qabs (x.approx (n + 1))
  decide (absQ > (1 : Rat) / ((n + 1 : Nat) : Rat))

/-- `x` is strictly apart from `0` (positive witness exists). -/
def ApartFromZero (x : SeqReal) : Prop := ∃ n : Nat, isApartAt x n = true

/-- `x` is indistinguishable from `0` at every precision level. -/
def IsZero (x : SeqReal) : Prop := ∀ n : Nat, isApartAt x n = false

/--
**Core theorem of `roglo/coq_real`**:
Assuming ONLY `LPO` (not full `Classical.em`!), every regular real number is either
zero or apart from zero!
-/
theorem zero_or_apart (lpo : LPO) (x : SeqReal) : IsZero x ∨ ApartFromZero x := by
  rcases lpo (fun n => isApartAt x n) with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Corollary: assuming LPO, `x = 0 ∨ x < 0 ∨ x > 0` (sound trichotomy on sign). -/
theorem sign_trichotomy (lpo : LPO) (x : SeqReal)
    : IsZero x ∨ (∃ n : Nat, isApartAt x n = true ∧ x.approx (n + 1) < 0)
      ∨ (∃ n : Nat, isApartAt x n = true ∧ ¬ x.approx (n + 1) < 0) := by
  rcases zero_or_apart lpo x with h0 | ⟨n, hn⟩
  · exact Or.inl h0
  · by_cases hneg : x.approx (n + 1) < 0
    · exact Or.inr (Or.inl ⟨n, hn, hneg⟩)
    · exact Or.inr (Or.inr ⟨n, hn, hneg⟩)

end SeqReal

end LPOReal
