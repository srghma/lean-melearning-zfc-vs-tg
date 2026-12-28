/-!
# CantorOrdinal

Computable Cantor Normal Form (CNF) for ordinals below `ε₀`,
inspired by `vihdzp/ordinal-notation` (`Notations/Cantor.lean`).

Trade-off vs Mathlib's `Ordinal := Quotient WellOrder`:
- Completely **computable & decidable** (`<`, `=`, `+`, `ω^x` can all be `#eval`'d!).
- Only covers ordinals `< ε₀` (the proof-theoretic ordinal of Peano Arithmetic).
-/

namespace CantorOrdinal

/--
Pre-Cantor Normal Form:
`zero` represents `0`.
`oadd e n t` represents `ω^e * n + t` (valid when `n > 0` and `t < ω^e`).
-/
inductive CNF where
  | zero : CNF
  | oadd : CNF → Nat → CNF → CNF
deriving Repr, DecidableEq

namespace CNF

/-- Structural total order on CNF terms (exact on normal forms). -/
def cmp : CNF → CNF → Ordering
  | .zero, .zero => .eq
  | .zero, .oadd _ _ _ => .lt
  | .oadd _ _ _, .zero => .gt
  | .oadd e₁ n₁ t₁, .oadd e₂ n₂ t₂ =>
    match cmp e₁ e₂ with
    | .eq =>
      match compare n₁ n₂ with
      | .eq => cmp t₁ t₂
      | o => o
    | o => o

def lt (a b : CNF) : Bool := cmp a b == .lt
def le (a b : CNF) : Bool := cmp a b != .gt

/-- Finite ordinal `n`. -/
def ofNat : Nat → CNF
  | 0 => .zero
  | n => .oadd .zero n .zero

/-- The first infinite ordinal `ω = ω^1 * 1 + 0`. -/
def omega0 : CNF := .oadd (ofNat 1) 1 .zero

/-- `ω^e`. -/
def omegaPow (e : CNF) : CNF := .oadd e 1 .zero

/-- Computable ordinal addition on CNF (non-commutative!). -/
def add : CNF → CNF → CNF
  | .zero, b => b
  | a, .zero => a
  | .oadd e₁ n₁ t₁, .oadd e₂ n₂ t₂ =>
    match cmp e₁ e₂ with
    | .lt => .oadd e₂ n₂ t₂ -- smaller leading term is absorbed!
    | .eq => .oadd e₁ (n₁ + n₂) t₂ -- merge coefficients
    | .gt => .oadd e₁ n₁ (add t₁ (.oadd e₂ n₂ t₂))

/-- Check that a term satisfies the Cantor Normal Form invariant. -/
def IsNF : CNF → Bool
  | .zero => true
  | .oadd e n t =>
    (n > 0) && IsNF e && IsNF t
      && match t with
        | .zero => true
        | .oadd e' _ _ => cmp e' e == .lt

-- Witness non-commutativity by DIRECT COMPUTATION:
#eval add (ofNat 1) omega0 -- oadd (ofNat 1) 1 zero  (= ω)
#eval add omega0 (ofNat 1) -- oadd (ofNat 1) 1 (oadd zero 1 zero) (= ω + 1)
#eval (add (ofNat 1) omega0 == omega0) -- true
#eval (add omega0 (ofNat 1) == omega0) -- false
#eval lt omega0 (add omega0 (ofNat 1)) -- true
#eval IsNF (add omega0 (ofNat 1)) -- true

/-- `ω^ω` is also representable and valid! -/
def omegaPowOmega : CNF := omegaPow omega0
#eval IsNF omegaPowOmega -- true

end CNF

end CantorOrdinal
