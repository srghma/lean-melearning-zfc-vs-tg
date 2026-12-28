/-!
# BinNatReal

Construction of real numbers from **binary natural numbers** via Dedekind cuts (historic HOL88 style;
modern HOL-Light / `Deducteam/coq-hol-light-real-with-N` uses `nadd`, the `EudoxusReal` paradigm on `ℕ → ℕ`).

Pipeline:
1. `PosBin` — binary positive natural numbers (`one | bit0 p | bit1 p`)
2. `PosFrac` — positive fractions `n / d`
3. `HReal` — nonnegative reals as lower cuts of `PosFrac`
4. `SignedReal` — signed reals as formal differences `(pos, neg) : HReal × HReal`
   with Grothendieck equivalence `equivWith`!
-/

namespace BinNatReal

/-- Binary positive natural number (mirrors HOL-Light / Coq `positive`). -/
inductive PosBin : Type where
  | one : PosBin
  | bit0 : PosBin → PosBin -- 2 * p
  | bit1 : PosBin → PosBin -- 2 * p + 1
deriving Repr, DecidableEq

namespace PosBin

def toNat : PosBin → Nat
  | .one => 1
  | .bit0 p => 2 * p.toNat
  | .bit1 p => 2 * p.toNat + 1

def succ : PosBin → PosBin
  | .one => .bit0 .one
  | .bit0 p => .bit1 p
  | .bit1 p => .bit0 (succ p)

def add : PosBin → PosBin → PosBin
  | .one, q => q.succ
  | p, .one => p.succ
  | .bit0 p, .bit0 q => .bit0 (add p q)
  | .bit0 p, .bit1 q => .bit1 (add p q)
  | .bit1 p, .bit0 q => .bit1 (add p q)
  | .bit1 p, .bit1 q => .bit0 (add p q).succ

def mul : PosBin → PosBin → PosBin
  | .one, q => q
  | .bit0 p, q => .bit0 (mul p q)
  | .bit1 p, q => add q (.bit0 (mul p q))

theorem toNat_pos : ∀ p : PosBin, 0 < p.toNat
  | .one => by decide
  | .bit0 p => by have := toNat_pos p; simp [toNat]; omega
  | .bit1 p => by simp [toNat]

#eval (add (.bit1 .one) (.bit0 (.bit0 .one))).toNat -- 3 + 4 = 7
#eval (mul (.bit1 .one) (.bit0 (.bit0 .one))).toNat -- 3 * 4 = 12

end PosBin

/-- Positive fraction `num / den` built purely from binary `PosBin`! -/
structure PosFrac where
  num : PosBin
  den : PosBin
deriving Repr

namespace PosFrac

/-- Cross-multiplied strict order: `a/b < c/d ↔ a*d < c*b`. -/
def lt (p q : PosFrac) : Prop := p.num.toNat * q.den.toNat < q.num.toNat * p.den.toNat

/-- Cross-multiplied non-strict order: `a/b ≤ c/d ↔ a*d ≤ c*b`. -/
def le (p q : PosFrac) : Prop := p.num.toNat * q.den.toNat ≤ q.num.toNat * p.den.toNat

/-- Exact binary fraction addition: `(a*d + c*b) / (b*d)`. -/
def add (p q : PosFrac) : PosFrac :=
  ⟨PosBin.add (PosBin.mul p.num q.den) (PosBin.mul q.num p.den), PosBin.mul p.den q.den⟩

end PosFrac

/-- Nonnegative real number as a lower cut of positive fractions. -/
structure HReal where
  cut : PosFrac → Prop
  downward : ∀ {p q}, PosFrac.le p q → cut q → cut p
  open_up : ∀ {p}, cut p → ∃ q, PosFrac.lt p q ∧ cut q
  proper : ∃ r, ¬ cut r

namespace HReal

def zero : HReal where
  cut _ := False
  downward _ h := h
  open_up h := h.elim
  proper := ⟨⟨.one, .one⟩, fun h => h⟩

/-- Inclusion order on nonnegative reals. -/
def le (x y : HReal) : Prop := ∀ p, x.cut p → y.cut p

theorem zero_le (x : HReal) : le zero x := fun _ h => h.elim

/-- Extensional equality of nonnegative reals. -/
theorem ext {x y : HReal} (h : ∀ p, x.cut p ↔ y.cut p) : x = y := by
  cases x
  cases y
  simp only [HReal.mk.injEq]
  funext p
  exact propext (h p)

end HReal

/--
Signed real number as a formal pair `(pos, neg)` representing `pos - neg`
(Grothendieck group construction).
-/
structure SignedReal where
  pos : HReal
  neg : HReal

namespace SignedReal

def zero : SignedReal := ⟨HReal.zero, HReal.zero⟩
def negate (x : SignedReal) : SignedReal := ⟨x.neg, x.pos⟩

theorem negate_negate (x : SignedReal) : negate (negate x) = x := rfl

/--
Grothendieck equivalence on formal differences `(p₁, n₁) ≈ (p₂, n₂)`
parameterized by an additive operation on `HReal`.
-/
def equivWith (addH : HReal → HReal → HReal) (x y : SignedReal) : Prop :=
  addH x.pos y.neg = addH y.pos x.neg

/--
`0 - 0` is equivalent to `x - x` for any nonnegative real `x`
(under any additive operation with `zero` as identity).
-/
theorem equiv_self_zero
    (addH : HReal → HReal → HReal)
    (hzero : ∀ a, addH a HReal.zero = a) (hzeroL : ∀ a, addH HReal.zero a = a)
    (x : HReal)
    : equivWith addH ⟨x, x⟩ zero := by
  unfold equivWith zero
  rw [hzero, hzeroL]

end SignedReal

end BinNatReal
