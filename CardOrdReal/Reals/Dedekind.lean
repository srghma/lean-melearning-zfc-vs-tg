/-!
# DedekindReal

Constructs real numbers as Dedekind cuts of `Rat` (Lean 4 core),
classical one-sided lower cut (matches `caphosra/real_in_real`; simplifies `rocq-community/dedekind-reals`'s constructive two-sided cut + `located`).

Trade-off vs Mathlib's Cauchy `Real`:
- **Equality & Order** are trivial (`Set.Subset` / `funext`), no `Quotient` needed!
- **Least Upper Bound (`sSup`)** is just the *union* of cuts — ~10 lines!
- **Multiplication** (handling negative signs) is the harder part.
-/

namespace DedekindReal

/-- A (lower) Dedekind cut on `ℚ`. -/
structure DReal where
  /-- The lower set `{ q : ℚ | q < x }`. -/
  lower : Rat → Prop
  /-- Inhabited: there is some rational strictly below `x`. -/
  inhabited : ∃ q, lower q
  /-- Proper (bounded above): there is some rational NOT below `x`. -/
  proper : ∃ r, ¬ lower r
  /-- Downward closed: if `p ≤ q` and `q ∈ lower`, then `p ∈ lower`. -/
  downward : ∀ {p q}, p ≤ q → lower q → lower p
  /-- Rounded (open): if `q ∈ lower`, there exists a strictly larger `p ∈ lower`. -/
  open_up : ∀ {q}, lower q → ∃ p, q < p ∧ lower p

namespace DReal

/-- Embed a rational `r : ℚ` as the cut `{ p | p < r }`. -/
def ofRat (r : Rat) : DReal where
  lower p := p < r
  inhabited := ⟨r - 1, by grind⟩
  proper := ⟨r, by grind⟩
  downward hpq h := by grind
  open_up {q} h := ⟨(q + r) / 2, by grind, by grind⟩

def zero : DReal := ofRat 0
def one : DReal := ofRat 1

instance : Zero DReal := ⟨zero⟩
instance : One DReal := ⟨one⟩

/-- Order on Dedekind reals is literally subset inclusion of lower cuts! -/
def le (x y : DReal) : Prop := ∀ q, x.lower q → y.lower q
def lt (x y : DReal) : Prop := ∃ q, y.lower q ∧ ¬ x.lower q

/-- Extensionality: two Dedekind cuts are equal iff they have the same lower set. -/
theorem ext {x y : DReal} (h : ∀ q, x.lower q ↔ y.lower q) : x = y := by
  cases x
  cases y
  simp only [DReal.mk.injEq]
  funext q
  exact propext (h q)

theorem le_refl (x : DReal) : le x x := fun _ h => h
theorem le_trans {x y z : DReal} (h1 : le x y) (h2 : le y z) : le x z := fun q h => h2 q (h1 q h)
theorem le_antisymm {x y : DReal} (h1 : le x y) (h2 : le y x) : x = y := ext fun q => ⟨h1 q, h2 q⟩

/-- Addition of Dedekind cuts: Minkowski sum `{ p + q | p < x, q < y }`. -/
def add (x y : DReal) : DReal where
  lower r := ∃ p q, x.lower p ∧ y.lower q ∧ r = p + q
  inhabited := by
    obtain ⟨p, hp⟩ := x.inhabited
    obtain ⟨q, hq⟩ := y.inhabited
    exact ⟨p + q, p, q, hp, hq, rfl⟩
  proper := by
    obtain ⟨rx, hrx⟩ := x.proper
    obtain ⟨ry, hry⟩ := y.proper
    refine ⟨rx + ry, fun ⟨p, q, hp, hq, heq⟩ => ?_⟩
    have hpx : p < rx := by
      by_cases h : rx ≤ p
      · exact (hrx (x.downward h hp)).elim
      · grind
    have hqy : q < ry := by
      by_cases h : ry ≤ q
      · exact (hry (y.downward h hq)).elim
      · grind
    grind
  downward := by
    intro r₁ r₂ hle ⟨p, q, hp, hq, heq⟩
    refine ⟨p - (r₂ - r₁), q, ?_, hq, by grind⟩
    exact x.downward (by grind) hp
  open_up := by
    intro r ⟨p, q, hp, hq, heq⟩
    obtain ⟨p', hpp', hp'⟩ := x.open_up hp
    exact ⟨p' + q, by grind, p', q, hp', hq, rfl⟩

/--
Least upper bound of a nonempty, bounded-above family of Dedekind reals:
literally the **union** of their lower cuts!
-/
def sSup (S : DReal → Prop) (hne : ∃ x, S x) (hbdd : ∃ u : DReal, ∀ x, S x → le x u) : DReal where
  lower q := ∃ x, S x ∧ x.lower q
  inhabited := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨q, hq⟩ := x.inhabited
    exact ⟨q, x, hx, hq⟩
  proper := by
    obtain ⟨u, hu⟩ := hbdd
    obtain ⟨r, hr⟩ := u.proper
    exact ⟨r, fun ⟨x, hx, hxr⟩ => hr (hu x hx r hxr)⟩
  downward := by
    intro p q hpq ⟨x, hx, hxq⟩
    exact ⟨x, hx, x.downward hpq hxq⟩
  open_up := by
    intro q ⟨x, hx, hxq⟩
    obtain ⟨p, hqp, hxp⟩ := x.open_up hxq
    exact ⟨p, hqp, x, hx, hxp⟩

theorem le_sSup {S : DReal → Prop} {hne hbdd} {x : DReal} (hx : S x) : le x (sSup S hne hbdd) :=
  fun _ hq => ⟨x, hx, hq⟩

theorem sSup_le {S : DReal → Prop} {hne hbdd} {u : DReal} (hu : ∀ x, S x → le x u)
    : le (sSup S hne hbdd) u := fun q ⟨x, hx, hxq⟩ =>
  hu x hx q hxq

end DReal

end DedekindReal
