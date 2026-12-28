/-!
# MiniMathlibOrdinal

A standalone (zero-Mathlib) mirror of `Mathlib.SetTheory.Ordinal.Basic`.
Defines `Ordinal.{u} : Type (u + 1)` as well-ordered types in `Type u`
quotiented by order isomorphism.
-/

namespace MiniOrdinal

universe u v

/--
A well-order relation: strict total order + well-foundedness.

Acc r x means no infinite descending chain (including cycles and self-loops) reaches some x

    to prove `Acc r x` one has to prove that all `y`s that are smaller than x `r y x` are accessible `Acc r y`

WellFounded r means no infinite descending chains for all elements, but allows shapes tree-shapes.

IsWellOrder disallows tree-shapes/only single line chain is allowed
-/
class IsWellOrder (α : Type u) (r : α → α → Prop) : Prop where
  irrefl : ∀ a, ¬ r a a
  trans : ∀ {a b c}, r a b → r b c → r a c
  trichotomous : ∀ a b, r a b ∨ a = b ∨ r b a
  wf : WellFounded r

/-- Order isomorphism between two relations. -/
structure RelIso {α : Type u} {β : Type v} (r : α → α → Prop) (s : β → β → Prop) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_rel_iff' : ∀ {a b}, s (toFun a) (toFun b) ↔ r a b

infix:25 " ≃r " => RelIso

namespace RelIso

def refl {α : Type u} (r : α → α → Prop) : r ≃r r := ⟨id, id, fun _ => rfl, fun _ => rfl, Iff.rfl⟩

def symm {α : Type u} {β : Type v} {r : α → α → Prop} {s : β → β → Prop} (e : r ≃r s) : s ≃r r where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_rel_iff' := by
    intro a b
    have h := @e.map_rel_iff' (e.invFun a) (e.invFun b)
    simpa [e.right_inv] using h.symm

def trans
    {α : Type u} {β : Type v} {γ : Type _} {r : α → α → Prop} {s : β → β → Prop} {t : γ → γ → Prop}
    (e₁ : r ≃r s) (e₂ : s ≃r t)
    : r ≃r t where
  toFun x := e₂.toFun (e₁.toFun x)
  invFun z := e₁.invFun (e₂.invFun z)
  left_inv x := by simp [e₂.left_inv, e₁.left_inv]
  right_inv z := by simp [e₁.right_inv, e₂.right_inv]
  map_rel_iff' := e₂.map_rel_iff'.trans e₁.map_rel_iff'

end RelIso

/-- Bundled well-ordered type in `Type u`, mirroring `Mathlib`'s `WellOrder`. -/
structure WellOrder : Type (u + 1) where
  α : Type u
  r : α → α → Prop
  wo : IsWellOrder α r

/-- Equivalence relation on well-orders: existence of an order isomorphism. -/
instance isEquivalent : Setoid WellOrder.{u} where
  r a b := Nonempty (a.r ≃r b.r)
  iseqv := ⟨fun a => ⟨RelIso.refl a.r⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- `Ordinal.{u}`: well-orders in `Type u` up to order isomorphism. -/
def Ordinal : Type (u + 1) := Quotient isEquivalent.{u}

namespace Ordinal

/-- The order type of a well-ordered relation. -/
def type {α : Type u} (r : α → α → Prop) [wo : IsWellOrder α r] : Ordinal.{u} :=
  Quotient.mk isEquivalent ⟨α, r, wo⟩

theorem type_eq_iff
    {α β : Type u} {r : α → α → Prop} {s : β → β → Prop} [IsWellOrder α r] [IsWellOrder β s]
    : type r = type s ↔ Nonempty (r ≃r s) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem type_congr
    {α β : Type u} {r : α → α → Prop} {s : β → β → Prop} [IsWellOrder α r] [IsWellOrder β s]
    (e : r ≃r s)
    : type r = type s :=
  Quotient.sound ⟨e⟩

/-- Empty well-order (`0`). -/
instance woEmpty : IsWellOrder PEmpty.{u + 1} (fun _ _ => False) where
  irrefl _ h := h
  trans h _ := h
  trichotomous a _ := nomatch a
  wf := ⟨fun a => nomatch a⟩

/-- Singleton well-order (`1`). -/
instance woUnit : IsWellOrder PUnit.{u + 1} (fun _ _ => False) where
  irrefl _ h := h
  trans h _ := h
  trichotomous
    | .unit, .unit => Or.inr (Or.inl rfl)
  wf := ⟨fun u => Acc.intro u fun _ h => False.elim h⟩

/-- `Nat` lifted to universe `u` with `<` (`ω`). -/
def natLt (a b : ULift.{u} Nat) : Prop := a.down < b.down

instance woNat : IsWellOrder (ULift.{u} Nat) natLt where
  irrefl a h := Nat.lt_irrefl a.down h
  trans h1 h2 := Nat.lt_trans h1 h2
  trichotomous a b := by
    rcases Nat.lt_trichotomy a.down b.down with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by cases a; cases b; simpa using h))
    · exact Or.inr (Or.inr h)
  wf :=
    ⟨fun ⟨n⟩ =>
      Nat.strongRecOn
        (motive := fun k => Acc natLt.{u} ⟨k⟩)
        n
        fun k ih => Acc.intro (ULift.up k) fun ⟨m⟩ hm => ih m hm⟩

def zero : Ordinal.{u} := type (fun (_ _ : PEmpty.{u + 1}) => False)
def one : Ordinal.{u} := type (fun (_ _ : PUnit.{u + 1}) => False)
def omega0 : Ordinal.{u} := type natLt.{u}

/-- Disjoint union order: every element of `α` is smaller than every element of `β`. -/
def sumRel {α β : Type u} (r : α → α → Prop) (s : β → β → Prop) : (α ⊕ β) → (α ⊕ β) → Prop
  | .inl a₁, .inl a₂ => r a₁ a₂
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr b₁, .inr b₂ => s b₁ b₂

instance woSum
    {α β : Type u} {r : α → α → Prop} {s : β → β → Prop}
    [hr : IsWellOrder α r] [hs : IsWellOrder β s]
    : IsWellOrder (α ⊕ β) (sumRel r s) where
  irrefl
    | .inl a, h => hr.irrefl a h
    | .inr b, h => hs.irrefl b h
  trans := by
    intro a b c h1 h2
    cases a <;> cases b <;> cases c <;> simp only [sumRel] at h1 h2 ⊢
    · exact hr.trans h1 h2
    · exact hs.trans h1 h2
  trichotomous
    | .inl a₁, .inl a₂ => by
      rcases hr.trichotomous a₁ a₂ with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (congrArg Sum.inl h))
      · exact Or.inr (Or.inr h)
    | .inl _, .inr _ =>
      Or.inl trivial
    | .inr _, .inl _ =>
      Or.inr (Or.inr trivial)
    | .inr b₁, .inr b₂ => by
      rcases hs.trichotomous b₁ b₂ with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (congrArg Sum.inr h))
      · exact Or.inr (Or.inr h)
  wf := by
    constructor
    intro x
    have accInl : ∀ a : α, Acc (sumRel r s) (.inl a) := fun a =>
      hr.wf.induction
        (C := fun a' => Acc (sumRel r s) (Sum.inl a'))
        a
        fun a' ih =>
          Acc.intro (Sum.inl a') fun y hy => by
            cases y with
            | inl a'' => exact ih a'' hy
            | inr _ => exact False.elim hy
    cases x with
    | inl a => exact accInl a
    | inr b =>
      exact hs.wf.induction
        (C := fun b' => Acc (sumRel r s) (Sum.inr b'))
        b
        fun b' ih =>
          Acc.intro (Sum.inr b') fun y hy => by
            cases y with
            | inl a => exact accInl a
            | inr b'' => exact ih b'' hy

/-- Ordinal addition: `o₁ + o₂`. (Non-commutative: `1 + ω = ω ≠ ω + 1`!) -/
def add (o₁ o₂ : Ordinal.{u}) : Ordinal.{u} :=
  Quotient.lift₂
    (fun (w₁ w₂ : WellOrder.{u}) =>
      @type (w₁.α ⊕ w₂.α) (sumRel w₁.r w₂.r) (@woSum w₁.α w₂.α w₁.r w₂.r w₁.wo w₂.wo))
    (fun w₁ w₂ w₃ w₄ (h₁ : Nonempty (w₁.r ≃r w₃.r)) (h₂ : Nonempty (w₂.r ≃r w₄.r)) => by
      obtain ⟨e₁⟩ := h₁
      obtain ⟨e₂⟩ := h₂
      letI := w₁.wo
      letI := w₂.wo
      letI := w₃.wo
      letI := w₄.wo
      apply type_congr
      exact {
        toFun := fun
          | .inl a => .inl (e₁.toFun a)
          | .inr b => .inr (e₂.toFun b)
        invFun := fun
          | .inl a => .inl (e₁.invFun a)
          | .inr b => .inr (e₂.invFun b)
        left_inv := fun
          | .inl a => by simp [e₁.left_inv]
          | .inr b => by simp [e₂.left_inv]
        right_inv := fun
          | .inl a => by simp [e₁.right_inv]
          | .inr b => by simp [e₂.right_inv]
        map_rel_iff' := by
          intro x y
          cases x <;> cases y <;> simp [sumRel, e₁.map_rel_iff', e₂.map_rel_iff']
      })
    o₁ o₂

/-- Successor ordinal: `succ o = o + 1`. -/
def succ (o : Ordinal.{u}) : Ordinal.{u} := add o one

/-- Initial segment embedding: order-preserving injection with downward-closed range. -/
structure InitialSeg {α β : Type u} (r : α → α → Prop) (s : β → β → Prop) where
  toFun : α → β
  map_rel_iff' : ∀ {a b}, s (toFun a) (toFun b) ↔ r a b
  downward : ∀ a b, s b (toFun a) → ∃ a', toFun a' = b

/-- Ordinal ordering: `o₁ ≤ o₂` iff there is an initial segment embedding. -/
def le (o₁ o₂ : Ordinal.{u}) : Prop :=
  Quotient.lift₂
    (fun (w₁ w₂ : WellOrder.{u}) => Nonempty (InitialSeg w₁.r w₂.r))
    (fun _ _ _ _ (h₁ : Nonempty _) (h₂ : Nonempty _) => by
      obtain ⟨e₁⟩ := h₁
      obtain ⟨e₂⟩ := h₂
      exact propext ⟨
        fun ⟨f⟩ => ⟨{
          toFun := fun x => e₂.toFun (f.toFun (e₁.invFun x))
          map_rel_iff' := by
            intro a b
            have h1 := e₂.map_rel_iff' (a := f.toFun (e₁.invFun a)) (b := f.toFun (e₁.invFun b))
            have h2 := f.map_rel_iff' (a := e₁.invFun a) (b := e₁.invFun b)
            have h3 := e₁.symm.map_rel_iff' (a := a) (b := b)
            exact h1.trans (h2.trans h3)
          downward := by
            intro a b hb
            obtain ⟨a', ha'⟩ :=
              f.downward (e₁.invFun a) (e₂.invFun b)
                ((e₂.map_rel_iff').mp (by simpa [e₂.right_inv] using hb))
            exact ⟨e₁.toFun a', by simp [e₁.left_inv, ha', e₂.right_inv]⟩
        }⟩,
        fun ⟨g⟩ => ⟨{
          toFun := fun x => e₂.invFun (g.toFun (e₁.toFun x))
          map_rel_iff' := by
            intro a b
            have h1 := e₂.symm.map_rel_iff' (a := g.toFun (e₁.toFun a)) (b := g.toFun (e₁.toFun b))
            have h2 := g.map_rel_iff' (a := e₁.toFun a) (b := e₁.toFun b)
            have h3 := e₁.map_rel_iff' (a := a) (b := b)
            exact h1.trans (h2.trans h3)
          downward := by
            intro a b hb
            have hb' : _ :=
              (e₂.symm.map_rel_iff' (a := e₂.toFun b) (b := g.toFun (e₁.toFun a))).mp
                (by simpa [RelIso.symm, e₂.left_inv] using hb)
            obtain ⟨a', ha'⟩ := g.downward (e₁.toFun a) (e₂.toFun b) hb'
            exact ⟨e₁.invFun a', by simp [e₁.right_inv, ha', e₂.left_inv]⟩
        }⟩
      ⟩)
    o₁ o₂

theorem add_zero (o : Ordinal.{u}) : add o zero = o :=
  Quotient.inductionOn o fun w => by
    letI := w.wo
    change type (sumRel w.r (fun (_ _ : PEmpty.{u + 1}) => False)) = type w.r
    apply type_congr
    exact {
      toFun := fun
        | .inl a => a
        | .inr e => nomatch e
      invFun := fun a => .inl a
      left_inv := fun
        | .inl _ => rfl
        | .inr e => nomatch e
      right_inv := fun _ => rfl
      map_rel_iff' := fun {a b} => by
        cases a with
        | inl a =>
          cases b with
          | inl b => rfl
          | inr e => nomatch e
        | inr e => nomatch e
    }

theorem zero_add (o : Ordinal.{u}) : add zero o = o :=
  Quotient.inductionOn o fun w => by
    letI := w.wo
    change type (sumRel (fun (_ _ : PEmpty.{u + 1}) => False) w.r) = type w.r
    apply type_congr
    exact {
      toFun := fun
        | .inl e => nomatch e
        | .inr a => a
      invFun := fun a => .inr a
      left_inv := fun
        | .inl e => nomatch e
        | .inr _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {a b} => by
        cases a with
        | inl e => nomatch e
        | inr a =>
          cases b with
          | inl e => nomatch e
          | inr b => rfl
    }

/-- Witness that `1 + ω = ω` (showing ordinal addition is non-commutative). -/
theorem one_add_omega0 : add one.{u} omega0.{u} = omega0.{u} := by
  change type (sumRel (fun (_ _ : PUnit.{u + 1}) => False) natLt.{u}) = type natLt.{u}
  apply type_congr
  exact {
    toFun := fun
      | .inl _ => ⟨0⟩
      | .inr n => ⟨n.down + 1⟩
    invFun := fun n =>
      match n.down with
      | 0 => .inl .unit
      | k + 1 => .inr ⟨k⟩
    left_inv := fun
      | .inl .unit => rfl
      | .inr ⟨_⟩ => rfl
    right_inv := fun ⟨n⟩ => by cases n <;> rfl
    map_rel_iff' := fun {a b} => by
      cases a with
      | inl _ =>
        cases b with
        | inl _ => simp [sumRel, natLt]
        | inr n => simp [sumRel, natLt]
      | inr m =>
        cases b with
        | inl _ => simp [sumRel, natLt]
        | inr n => simp [sumRel, natLt]
  }

end Ordinal

end MiniOrdinal
