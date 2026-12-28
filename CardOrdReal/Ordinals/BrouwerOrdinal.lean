/-!
# BrouwerOrdinal

Constructive countable ordinals (`< ω₁`; below `ω₁ᶜᴷ` if all sequences are computable),
related to `robdockins/ordinals` (which uses arbitrary-branching Plump/Aczel trees).

Notice: no `Quotient`, no universe bump (`BOrd : Type`), and `lim` takes a
countable fundamental sequence `Nat → BOrd`!
-/

namespace BrouwerOrdinal

/-- Brouwer ordinal tree (Kleene's `O` without the computability restriction). -/
inductive BOrd : Type where
  | zero : BOrd
  | succ : BOrd → BOrd
  | lim : (Nat → BOrd) → BOrd

namespace BOrd

/-- Embed finite natural numbers. -/
def ofNat : Nat → BOrd
  | 0 => zero
  | n + 1 => succ (ofNat n)

/-- The first limit ordinal `ω = lim (0, 1, 2, ...)`. -/
def omega0 : BOrd := lim ofNat

/-- Ordinal addition by recursion on the second argument. -/
def add (a : BOrd) : BOrd → BOrd
  | zero => a
  | succ b => succ (add a b)
  | lim f => lim (fun n => add a (f n))

/-- Ordinal multiplication by recursion on the second argument. -/
def mul (a : BOrd) : BOrd → BOrd
  | zero => zero
  | succ b => add (mul a b) a
  | lim f => lim (fun n => mul a (f n))

/-- Ordinal exponentiation `a ^ b` (valid for `a ≥ 1`; note `pow zero omega0 = 1 ≠ 0`). -/
def pow (a : BOrd) : BOrd → BOrd
  | zero => succ zero
  | succ b => mul (pow a b) a
  | lim f => lim (fun n => pow a (f n))

/-- `ε₀ = lim (ω, ω^ω, ω^ω^ω, ...)`. -/
def omegaPowTower : Nat → BOrd
  | 0 => omega0
  | n + 1 => pow omega0 (omegaPowTower n)

def epsilon0 : BOrd := lim omegaPowTower

/-- Direct predecessor / subterm relation (well-founded!). -/
inductive LtStep : BOrd → BOrd → Prop where
  | succ (a : BOrd) : LtStep a (succ a)
  | lim (f : Nat → BOrd) (n : Nat) : LtStep (f n) (lim f)

/--
Genuine inductive simulation ordering on Brouwer ordinals:
- `0 ≤ b`
- `a ≤ b → succ a ≤ succ b`
- `succ a ≤ f n → succ a ≤ lim f`
- `(∀ n, f n ≤ b) → lim f ≤ b`
-/
inductive Le : BOrd → BOrd → Prop where
  | zero (b : BOrd) : Le zero b
  | succ_succ {a b : BOrd} : Le a b → Le (succ a) (succ b)
  | succ_lim {a : BOrd} {f : Nat → BOrd} (n : Nat) : Le (succ a) (f n) → Le (succ a) (lim f)
  | lim {f : Nat → BOrd} {b : BOrd} : (∀ n, Le (f n) b) → Le (lim f) b

/-- `a < b` iff `succ a ≤ b`. -/
def Lt (a b : BOrd) : Prop := Le (succ a) b

theorem add_zero (a : BOrd) : add a zero = a := rfl
theorem add_succ (a b : BOrd) : add a (succ b) = succ (add a b) := rfl
theorem mul_zero (a : BOrd) : mul a zero = zero := rfl

theorem ofNat_le_of_le : ∀ {m n : Nat}, m ≤ n → Le (ofNat m) (ofNat n)
  | 0, _, _ => Le.zero _
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h => Le.succ_succ (ofNat_le_of_le (Nat.le_of_succ_le_succ h))

theorem ofNat_lt_omega0 (n : Nat) : Lt (ofNat n) omega0 :=
  Le.succ_lim (n + 1) (ofNat_le_of_le (Nat.le_refl (n + 1)))

theorem zero_le_omega0 : Le zero omega0 := Le.zero omega0

end BOrd

end BrouwerOrdinal
