/-!
# InductiveOrdinal

Constructs ordinals as Aczel-style well-founded branching trees (`sup`),
inspired by `snu-sf/Ordinal` (`src/Ordinal.v`).

Connects directly to your existing `ZFSet` / `TG` style:
a set/ordinal is a family of smaller ordinals indexed by a type `ι : Type u`.
-/

namespace InductiveOrdinal

universe u

/--
Pre-ordinal tree: `sup ι f` represents `sup_{i : ι} (f i + 1)` (the least ordinal
strictly greater than every `f i`).
-/
inductive POrd : Type (u + 1) where
  | sup : (ι : Type u) → (ι → POrd) → POrd

namespace POrd

/--
Structural simulation ordering:
`sup ι f ≤ sup κ g` iff every `f i` is `≤` some `g j`.
-/
def le : POrd.{u} → POrd.{u} → Prop
  | .sup ι f, .sup κ g => ∀ i : ι, ∃ j : κ, le (f i) (g j)

/-- Strict ordering: `a < sup κ g` iff `a ≤ g j` for some `j`. -/
def lt (a : POrd.{u}) : POrd.{u} → Prop
  | .sup κ g => ∃ j : κ, le a (g j)

/-- Equivalence (same ordinal value). -/
def equiv (a b : POrd.{u}) : Prop := le a b ∧ le b a

theorem le_refl : ∀ a : POrd.{u}, le a a
  | .sup _ f => fun i => ⟨i, le_refl (f i)⟩

theorem le_trans : ∀ {a b c : POrd.{u}}, le a b → le b c → le a c
  | .sup _ _, .sup _ _, .sup _ _, h1, h2 => fun i => by
    obtain ⟨j, hj⟩ := h1 i
    obtain ⟨k, hk⟩ := h2 j
    exact ⟨k, le_trans hj hk⟩

instance setoid : Setoid POrd.{u} where
  r := equiv
  iseqv := ⟨
    fun a => ⟨le_refl a, le_refl a⟩,
    fun ⟨h1, h2⟩ => ⟨h2, h1⟩,
    fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨le_trans h1 h3, le_trans h4 h2⟩
  ⟩

def zero : POrd.{u} := .sup PEmpty.{u + 1} (fun e => nomatch e)
def succ (a : POrd.{u}) : POrd.{u} := .sup PUnit.{u + 1} (fun _ => a)
def ofNat : Nat → POrd.{u}
  | 0 => zero
  | n + 1 => succ (ofNat n)
def omega0 : POrd.{u} := .sup (ULift.{u} Nat) (fun n => ofNat n.down)

/-- Ordinal addition by recursion on the second argument. -/
def add (a : POrd.{u}) : POrd.{u} → POrd.{u}
  | .sup ι f =>
    match a with
    | .sup κ g =>
      -- Every element of `a` is below `a + b`, plus every `a + f i`
      .sup (κ ⊕ ι) (fun x =>
        match x with
        | .inl k => g k
        | .inr i => add a (f i))

theorem zero_le (a : POrd.{u}) : le zero a := by
  cases a with
  | sup κ g => exact fun e => nomatch e

theorem lt_succ (a : POrd.{u}) : lt a (succ a) := ⟨PUnit.unit, le_refl a⟩

theorem ofNat_lt_omega0 (n : Nat) : lt (ofNat.{u} n) omega0.{u} := ⟨⟨n⟩, le_refl (ofNat n)⟩

end POrd

/-- The quotient type of inductive ordinals (analogous to `Ordinal.{u}` in Mathlib). -/
def Ordinal : Type (u + 1) := Quotient POrd.setoid.{u}

namespace Ordinal

def mk (a : POrd.{u}) : Ordinal.{u} := Quotient.mk POrd.setoid a
def zero : Ordinal.{u} := mk POrd.zero
def omega0 : Ordinal.{u} := mk POrd.omega0

theorem eq_iff {a b : POrd.{u}} : mk a = mk b ↔ POrd.equiv a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Lift `≤` from `POrd` to `Ordinal`. -/
def le (x y : Ordinal.{u}) : Prop :=
  Quotient.lift₂ POrd.le
    (fun _ _ _ _ (h₁ : POrd.equiv _ _) (h₂ : POrd.equiv _ _) =>
      propext ⟨
        fun h => POrd.le_trans h₁.2 (POrd.le_trans h h₂.1),
        fun h => POrd.le_trans h₁.1 (POrd.le_trans h h₂.2)
      ⟩)
    x y

/-- Lift `<` from `POrd` to `Ordinal`. -/
def lt (x y : Ordinal.{u}) : Prop :=
  Quotient.lift₂ POrd.lt
    (fun _ b₁ _ b₂ (h₁ : POrd.equiv _ _) (h₂ : POrd.equiv _ _) =>
      propext ⟨
        fun h => by
          cases b₁ with
          | sup κ₁ g₁ =>
            cases b₂ with
            | sup κ₂ g₂ =>
              obtain ⟨j, hj⟩ := h
              obtain ⟨k, hk⟩ := h₂.1 j
              exact ⟨k, POrd.le_trans h₁.2 (POrd.le_trans hj hk)⟩,
        fun h => by
          cases b₁ with
          | sup κ₁ g₁ =>
            cases b₂ with
            | sup κ₂ g₂ =>
              obtain ⟨j, hj⟩ := h
              obtain ⟨k, hk⟩ := h₂.2 j
              exact ⟨k, POrd.le_trans h₁.1 (POrd.le_trans hj hk)⟩
      ⟩)
    x y

theorem le_refl (x : Ordinal.{u}) : le x x := Quotient.inductionOn x fun a => POrd.le_refl a

theorem le_trans {x y z : Ordinal.{u}} : le x y → le y z → le x z :=
  Quotient.inductionOn₃ x y z fun _ _ _ h1 h2 => POrd.le_trans h1 h2

theorem le_antisymm {x y : Ordinal.{u}} : le x y → le y x → x = y :=
  Quotient.inductionOn₂ x y fun _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩

theorem zero_le (x : Ordinal.{u}) : le zero x := Quotient.inductionOn x fun a => POrd.zero_le a

/-- Lift successor `succ` to `Ordinal`. -/
def succ (x : Ordinal.{u}) : Ordinal.{u} :=
  Quotient.lift
    (fun a => mk (POrd.succ a))
    (fun _ _ (h : POrd.equiv _ _) =>
      Quotient.sound ⟨fun _ => ⟨PUnit.unit, h.1⟩, fun _ => ⟨PUnit.unit, h.2⟩⟩)
    x

theorem lt_succ (x : Ordinal.{u}) : lt x (succ x) := Quotient.inductionOn x fun a => POrd.lt_succ a

end Ordinal

end InductiveOrdinal
