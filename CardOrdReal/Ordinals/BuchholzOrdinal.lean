/-!
# BuchholzOrdinal

Computable **Buchholz `ψ` ordinal collapsing notation**,
inspired by `vihdzp/ordinal-notation` (`Notations/Buchholz.lean`).

Goes **far past** `CantorOrdinal` (`ε₀`) and `VeblenOrdinal` (`Γ₀`),
all the way to the Takeuti-Feferman-Buchholz ordinal `ψ₀(Ω_ω)`!

Syntax (Buchholz's `OT`):
- `zero` represents `0`
- `psiAdd a b t` represents `ψ_a(b) + t` where:
  - `a : Nat` is the subscript index (`0` = countable ordinals, `1` = `Ω₁`, `2` = `Ω₂`, ...)
  - `b : BTerm` is the argument collapsed by `ψ_a`
  - `t : BTerm` is the tail term (`t ≤ ψ_a(b)` in normal form)

Key examples (under Buchholz's 1986 `ψ`, closed under `+` and `ψ`, where
`ψ_v(a + 1) = ψ_v(a) * ω`):
- `ψ₀(0) = 1`
- `ψ₀(1) = ω`
- `ψ₀(Ω₁) = ε₀`
- `ψ₀(Ω₁ + 1) = ε₀ * ω`
- `ψ₀(Ω₁ + Ω₁) = ε₁`
- `ψ₀(Ω₁ * ω) = ε_ω`
- `ψ₀(Ω₂) = ψ₀(Ω₂)` (collapses the second uncountable cardinal to a countable ordinal!)
- `ψ₁(0) = Ω₁` (first uncountable cardinal!)
- `ψ₂(0) = Ω₂` (second uncountable cardinal!)
-/

namespace BuchholzOrdinal

/-- Buchholz ordinal collapsing term. -/
inductive BTerm where
  | zero : BTerm
  | psiAdd : Nat → BTerm → BTerm → BTerm
deriving Repr, DecidableEq

namespace BTerm

/-- Single collapsing term `ψ_a(b) = ψ_a(b) + 0`. -/
def psi (a : Nat) (b : BTerm) : BTerm := .psiAdd a b .zero

/--
Structural total order on Buchholz terms (exact on normal forms):
`ψ_{a₁}(b₁) < ψ_{a₂}(b₂)` lexicographically by `(a, b)`, then tail `t`.
-/
def cmp : BTerm → BTerm → Ordering
  | .zero, .zero => .eq
  | .zero, .psiAdd _ _ _ => .lt
  | .psiAdd _ _ _, .zero => .gt
  | .psiAdd a₁ b₁ t₁, .psiAdd a₂ b₂ t₂ =>
    match compare a₁ a₂ with
    | .eq =>
      match cmp b₁ b₂ with
      | .eq => cmp t₁ t₂
      | o => o
    | o => o

def lt (x y : BTerm) : Bool := cmp x y == .lt
def le (x y : BTerm) : Bool := cmp x y != .gt

/-- Principal-part comparison (ignoring tail). -/
def cmpPrincipal (a₁ : Nat) (b₁ : BTerm) (a₂ : Nat) (b₂ : BTerm) : Ordering :=
  match compare a₁ a₂ with
  | .eq => cmp b₁ b₂
  | o => o

/-- Ordinal addition on Buchholz terms (non-commutative!). -/
def add : BTerm → BTerm → BTerm
  | .zero, y => y
  | x, .zero => x
  | .psiAdd a₁ b₁ t₁, .psiAdd a₂ b₂ t₂ =>
    match cmpPrincipal a₁ b₁ a₂ b₂ with
    | .lt => .psiAdd a₂ b₂ t₂
    | _ => .psiAdd a₁ b₁ (add t₁ (.psiAdd a₂ b₂ t₂))

/-- Key ordinals & cardinals in Buchholz notation: -/
def one : BTerm := psi 0 .zero -- ψ₀(0) = 1
def omega0 : BTerm := psi 0 one -- ψ₀(ψ₀(0)) = ω
def Omega (n : Nat) : BTerm := psi (n + 1) .zero -- Ω_{n+1} = ψ_{n+1}(0)
def epsilon0 : BTerm := psi 0 (Omega 0) -- ψ₀(Ω₁) = ε₀
def epsilon0MulOmega : BTerm := psi 0 (add (Omega 0) one) -- ψ₀(Ω₁ + 1) = ε₀ * ω
def epsilon1 : BTerm := psi 0 (add (Omega 0) (Omega 0)) -- ψ₀(Ω₁ + Ω₁) = ε₁
def psiOmega2 : BTerm := psi 0 (Omega 1) -- ψ₀(Ω₂)
def psiOmega3 : BTerm := psi 0 (Omega 2) -- ψ₀(Ω₃)

/--
`ψ_a` domain predicate: every `ψ_c(d)` subterm with `c ≥ a` inside the term
must satisfy `d < bound`, where `bound` is the **fixed outer argument** of `ψ_a(bound)`.
-/
def dom (a : Nat) (bound : BTerm) : BTerm → Bool
  | .zero => true
  | .psiAdd c d t =>
    dom a bound t
      && if c < a then
           true
         else
           lt d bound && dom a bound d

/-- Check that a Buchholz term is in normal form (non-increasing summands + `dom`). -/
def IsNF : BTerm → Bool
  | .zero => true
  | .psiAdd a b t =>
    IsNF b && IsNF t && dom a b b
      && match t with
        | .zero => true
        | .psiAdd a' b' _ => cmpPrincipal a' b' a b != .gt

-- Watch Buchholz ordinals compare and compute!
#eval lt .zero one -- true  (0 < 1)
#eval lt one omega0 -- true  (1 < ω)
#eval lt omega0 epsilon0 -- true  (ω < ε₀)
#eval lt epsilon0 epsilon0MulOmega -- true  (ε₀ < ε₀ * ω)
#eval lt epsilon0MulOmega epsilon1 -- true  (ε₀ * ω < ε₁)
#eval lt epsilon1 psiOmega2 -- true  (ε₁ < ψ₀(Ω₂))
#eval lt psiOmega2 psiOmega3 -- true  (ψ₀(Ω₂) < ψ₀(Ω₃))
#eval lt psiOmega3 (Omega 0) -- true  (ψ₀(Ω₃) < Ω₁)
#eval lt (Omega 0) (Omega 1) -- true  (Ω₁ < Ω₂)
#eval (add one epsilon0 == epsilon0) -- true  (1 + ε₀ = ε₀)
#eval (add epsilon0 one == epsilon0) -- false (ε₀ + 1 > ε₀)
#eval IsNF epsilon0 -- true
#eval IsNF (psi 0 (add (Omega 0) epsilon0)) -- true  (regression test for `dom`!)
#eval IsNF psiOmega2 -- true
#eval IsNF (add epsilon0 one) -- true

end BTerm

end BuchholzOrdinal
