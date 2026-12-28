/-!
# Surreal

Conway's pre-games (`PGame`) and surreal numbers (`IsNumeric`),
inspired by `oersted/lean-surreal-numbers` (`src/foundations.lean`).

Surreal numbers simultaneously generalize **ALL ordinals** AND **ALL real numbers**
in a single inductive type `{ L | R }`!
-/

namespace MiniSurreal

universe u

/-- Conway pre-game: a pair of left and right option families. -/
inductive PGame : Type (u + 1) where
  | mk : (L : Type u) → (R : Type u) → (L → PGame) → (R → PGame) → PGame

namespace PGame

/--
Simultaneous `(x ≤ y, y ≤ x)` defined by pure nested `PGame.rec`!
Zero `sizeOf`, zero `termination_by`, zero `partial`, zero `sorry`.
-/
noncomputable def leAndGe (x y : PGame.{u}) : Prop × Prop :=
  PGame.rec
    (motive := fun _ => PGame.{u} → Prop × Prop)
    (fun Lx Rx _ _ ihL ihR =>
      PGame.rec
        (motive := fun _ => Prop × Prop)
        (fun Ly Ry yL yR ihYL ihYR => (
          (∀ i : Lx, ¬(ihL i (.mk Ly Ry yL yR)).2) ∧ (∀ j : Ry, ¬(ihYR j).2),
          (∀ j : Ly, ¬(ihYL j).1) ∧ (∀ i : Rx, ¬(ihR i (.mk Ly Ry yL yR)).1)
        )))
    x y

/-- Conway's game inequality `x ≤ y`. -/
def le (x y : PGame.{u}) : Prop := (leAndGe x y).1

/-- Strict inequality: `x < y ↔ x ≤ y ∧ ¬ y ≤ x`. -/
def lt (x y : PGame.{u}) : Prop := le x y ∧ ¬ le y x

/-- Equivalence of pre-games. -/
def equiv (x y : PGame.{u}) : Prop := le x y ∧ le y x

/--
A pre-game is a **surreal number** if every left option `<` every right option,
and all options are themselves surreal numbers.
-/
def IsNumeric : PGame.{u} → Prop
  | .mk L R xL xR =>
    (∀ i : L, ∀ j : R, lt (xL i) (xR j)) ∧ (∀ i : L, IsNumeric (xL i)) ∧ (∀ j : R, IsNumeric (xR j))

/-- Negation: `-{ L | R } = { -R | -L }`. -/
def neg : PGame.{u} → PGame.{u}
  | .mk L R xL xR => .mk R L (fun j => neg (xR j)) (fun i => neg (xL i))

-- Classic surreal numbers:
def zero : PGame.{u} := .mk PEmpty.{u + 1} PEmpty.{u + 1} (fun e => nomatch e) (fun e => nomatch e)

def one : PGame.{u} := .mk PUnit.{u + 1} PEmpty.{u + 1} (fun _ => zero) (fun e => nomatch e)

def negOne : PGame.{u} := .mk PEmpty.{u + 1} PUnit.{u + 1} (fun e => nomatch e) (fun _ => zero)

/-- `1/2 = { 0 | 1 }` (born on day 2!). -/
def half : PGame.{u} := .mk PUnit.{u + 1} PUnit.{u + 1} (fun _ => zero) (fun _ => one)

def ofNat : Nat → PGame.{u}
  | 0 => zero
  | n + 1 => .mk PUnit.{u + 1} PEmpty.{u + 1} (fun _ => ofNat n) (fun e => nomatch e)

/-- `ω = { 0, 1, 2, ... | }` (the first infinite ordinal IS a surreal!). -/
def omega0 : PGame.{u} :=
  .mk (ULift.{u} Nat) PEmpty.{u + 1} (fun n => ofNat n.down) (fun e => nomatch e)

/-- `ε = { 0 | 1, 1/2, 1/4, ... }` (infinitesimal!). -/
def dyadicInvPow2 : Nat → PGame.{u}
  | 0 => one
  | n + 1 => .mk PUnit.{u + 1} PUnit.{u + 1} (fun _ => zero) (fun _ => dyadicInvPow2 n)

def epsilon : PGame.{u} :=
  .mk PUnit.{u + 1} (ULift.{u} Nat) (fun _ => zero) (fun n => dyadicInvPow2 n.down)

theorem zero_isNumeric : IsNumeric zero.{u} :=
  ⟨(fun e _ => nomatch e), (fun e => nomatch e), (fun e => nomatch e)⟩

theorem one_isNumeric : IsNumeric one.{u} :=
  ⟨(fun _ e => nomatch e), (fun _ => zero_isNumeric), (fun e => nomatch e)⟩

theorem zero_le_zero : le zero.{u} zero.{u} := ⟨(fun e => nomatch e), (fun e => nomatch e)⟩

theorem zero_ge_zero : (leAndGe zero.{u} zero.{u}).2 := ⟨(fun e => nomatch e), (fun e => nomatch e)⟩

theorem zero_lt_one : lt zero.{u} one.{u} :=
  ⟨⟨(fun e => nomatch e), (fun e => nomatch e)⟩, fun h => h.1 PUnit.unit zero_ge_zero⟩

end PGame

end MiniSurreal
