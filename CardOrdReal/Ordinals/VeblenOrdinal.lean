/-!
# VeblenOrdinal

Computable Veblen ordinal notation up to `Γ₀` (Feferman-Schütte ordinal),
inspired by `vihdzp/ordinal-notation` (`Notations/Veblen.lean`, `Buchholz.lean`)
(note: `MaxWellApexLab/OrdinalAnalysis` is ordinal analysis of proof systems).

Extends `CantorOrdinal.lean` (`< ε₀`) by replacing `ω^e` with the binary
Veblen function `φ(α, β)`:
- `φ(0, β) = ω^β`
- `φ(1, β) = ε_β` (the `β`-th fixed point of `x ↦ ω^x`)
- `φ(2, β) = ζ_β` (the `β`-th fixed point of `x ↦ ε_x`)
- `Γ₀` is the least ordinal `γ` such that `φ(γ, 0) = γ`!
-/

namespace VeblenOrdinal

/--
Pre-Veblen ordinal notation:
- `zero` = `0`
- `vadd α β n γ` = `φ(α, β) * n + γ` (valid when `n > 0`, `γ < φ(α, β)`,
  and `β < φ(α, β)` so fixed points have unique normal forms).
-/
inductive Veblen where
  | zero : Veblen
  | vadd : Veblen → Veblen → Nat → Veblen → Veblen
deriving Repr, DecidableEq

namespace Veblen

/-- Binary Veblen function term `φ(α, β)`. -/
def phi (α β : Veblen) : Veblen := .vadd α β 1 .zero

def ofNat : Nat → Veblen
  | 0 => .zero
  | n => .vadd .zero .zero n .zero

/-- Key ordinals in Veblen notation: -/
def one : Veblen := ofNat 1
def omega0 : Veblen := phi .zero one -- φ(0, 1) = ω
def omegaPowOmega : Veblen := phi .zero omega0
def epsilon0 : Veblen := phi one .zero -- φ(1, 0) = ε₀
def epsilon1 : Veblen := phi one one -- φ(1, 1) = ε₁
def zeta0 : Veblen := phi (ofNat 2) .zero -- φ(2, 0) = ζ₀
def eta0 : Veblen := phi (ofNat 3) .zero -- φ(3, 0) = η₀

/-- Structural rank used only for termination of the comparison function. -/
def size : Veblen → Nat
  | .zero => 0
  | .vadd α β _ γ => 1 + size α + size β + size γ

/--
Decidable comparison on Veblen terms (exact on normal forms).
Uses the classic Veblen rule comparing `φ(α₁, β₁)` vs `φ(α₂, β₂)`:
- If `α₁ = α₂`: compare `β₁` and `β₂`
- If `α₁ < α₂`: `φ(α₁, β₁) < φ(α₂, β₂) ↔ β₁ < φ(α₂, β₂)`
- If `α₁ > α₂`: `φ(α₁, β₁) < φ(α₂, β₂) ↔ φ(α₁, β₁) < β₂`
-/
def cmp (a b : Veblen) : Ordering :=
  match a, b with
  | .zero, .zero => .eq
  | .zero, .vadd _ _ _ _ => .lt
  | .vadd _ _ _ _, .zero => .gt
  | .vadd α₁ β₁ n₁ γ₁, .vadd α₂ β₂ n₂ γ₂ =>
    let cmpPhi : Ordering :=
      match cmp α₁ α₂ with
      | .eq => cmp β₁ β₂
      | .lt =>
        match cmp β₁ (phi α₂ β₂) with
        | .eq => .eq
        | o => o
      | .gt =>
        match cmp (phi α₁ β₁) β₂ with
        | .eq => .eq
        | o => o
    match cmpPhi with
    | .eq =>
      match compare n₁ n₂ with
      | .eq => cmp γ₁ γ₂
      | o => o
    | o => o
termination_by size a + size b
decreasing_by all_goals (simp [size, phi]; omega)

def lt (a b : Veblen) : Bool := cmp a b == .lt

/-- Ordinal addition on Veblen terms (non-commutative!). -/
def add : Veblen → Veblen → Veblen
  | .zero, b => b
  | a, .zero => a
  | .vadd α₁ β₁ n₁ γ₁, .vadd α₂ β₂ n₂ γ₂ =>
    match cmp (phi α₁ β₁) (phi α₂ β₂) with
    | .lt => .vadd α₂ β₂ n₂ γ₂
    | .eq => .vadd α₁ β₁ (n₁ + n₂) γ₂
    | .gt => .vadd α₁ β₁ n₁ (add γ₁ (.vadd α₂ β₂ n₂ γ₂))

/--
Check that a Veblen term is in normal form:
`n > 0`, `α`/`β`/`γ` in NF, `β < φ(α, β)` (so fixed points are unique),
and `γ` has strictly smaller leading term than `φ(α, β)`.
-/
def IsNF : Veblen → Bool
  | .zero => true
  | .vadd α β n γ =>
    (n > 0) && IsNF α && IsNF β && IsNF γ && lt β (phi α β)
      && match γ with
        | .zero => true
        | .vadd α' β' _ _ => cmp (phi α' β') (phi α β) == .lt

#eval IsNF one -- true
#eval IsNF omega0 -- true
#eval IsNF epsilon0 -- true
#eval IsNF zeta0 -- true
#eval IsNF (.vadd .zero .zero 0 .zero) -- false (n = 0)
#eval IsNF (phi one epsilon0) -- true  (φ(1, ε₀) = ε_{ε₀} > ε₀)
#eval IsNF (phi .zero epsilon0) -- false (fixed point: ε₀ = φ(0, ε₀))
#eval IsNF (phi one zeta0) -- false (fixed point: ζ₀ = φ(1, ζ₀))

-- Watch Veblen ordinals compare!
#eval lt one omega0 -- true
#eval lt omega0 omegaPowOmega -- true
#eval lt omegaPowOmega epsilon0 -- true
#eval lt epsilon0 epsilon1 -- true
#eval lt epsilon1 zeta0 -- true
#eval lt zeta0 eta0 -- true
#eval (add one epsilon0 == epsilon0) -- true  (1 + ε₀ = ε₀)
#eval (add epsilon0 one == epsilon0) -- false (ε₀ + 1 > ε₀)

end Veblen

end VeblenOrdinal
