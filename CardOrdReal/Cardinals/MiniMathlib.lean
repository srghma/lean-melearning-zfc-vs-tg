/-!
# MiniMathlibCardinal

A standalone (zero-Mathlib) mirror of `Mathlib.SetTheory.Cardinal.Defs`.
Defines `Cardinal.{u} : Type (u + 1)` as `Type u` quotiented by equinumerosity.
-/

namespace MiniCardinal

universe u v

/-- Minimal equivalence (bijection with explicit inverse), mirroring `Equiv`. -/
structure Equiv (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

infixl:25 " ≃ " => Equiv

namespace Equiv

def refl (α : Type u) : α ≃ α := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm {α : Type u} {β : Type v} (e : α ≃ β) : β ≃ α :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

def trans {α : Type u} {β : Type v} {γ : Type _} (e₁ : α ≃ β) (e₂ : β ≃ γ) : α ≃ γ := ⟨
  fun x => e₂.toFun (e₁.toFun x),
  fun z => e₁.invFun (e₂.invFun z),
  fun x => by simp [e₂.left_inv, e₁.left_inv],
  fun z => by simp [e₁.right_inv, e₂.right_inv]
⟩

def sumComm (α β : Type u) : (α ⊕ β) ≃ (β ⊕ α) where
  toFun
    | .inl a => .inr a
    | .inr b => .inl b
  invFun
    | .inl b => .inr b
    | .inr a => .inl a
  left_inv
    | .inl _ => rfl
    | .inr _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

def prodComm (α β : Type u) : (α × β) ≃ (β × α) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

def sumEmpty (α : Type u) : (α ⊕ PEmpty) ≃ α where
  toFun
    | .inl a => a
    | .inr e => nomatch e
  invFun a := .inl a
  left_inv
    | .inl _ => rfl
    | .inr e => nomatch e
  right_inv _ := rfl

def emptySum (α : Type u) : (PEmpty ⊕ α) ≃ α where
  toFun
    | .inl e => nomatch e
    | .inr a => a
  invFun a := .inr a
  left_inv
    | .inl e => nomatch e
    | .inr _ => rfl
  right_inv _ := rfl

def ulift (α : Type u) : α ≃ ULift.{v} α where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv _ := rfl

end Equiv

/-- Equinumerosity setoid on `Type u`. -/
instance isEquivalent : Setoid (Type u) where
  r α β := Nonempty (α ≃ β)
  iseqv := ⟨fun α => ⟨Equiv.refl α⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- `Cardinal.{u}`: types in `Type u` up to bijection. -/
def Cardinal : Type (u + 1) := Quotient isEquivalent.{u}

namespace Cardinal

/-- The cardinality `#α` of a type `α`. -/
def mk (α : Type u) : Cardinal.{u} := Quotient.mk isEquivalent α

scoped prefix:max "#" => mk

theorem eq_iff {α β : Type u} : #α = #β ↔ Nonempty (α ≃ β) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mk_congr {α β : Type u} (e : α ≃ β) : #α = #β := Quotient.sound ⟨e⟩

/-- Basic cardinals. -/
def zero : Cardinal.{u} := #PEmpty.{u + 1}
def one : Cardinal.{u} := #PUnit.{u + 1}
def two : Cardinal.{u} := #(ULift.{u} Bool)
def aleph0 : Cardinal.{u} := #(ULift.{u} Nat)

/-- Lift a cardinal from universe `u` to `max u v`. -/
def lift (c : Cardinal.{u}) : Cardinal.{max u v} :=
  Quotient.lift
    (fun α => #(ULift.{v} α))
    (fun α β (h : Nonempty (α ≃ β)) => by
      obtain ⟨e⟩ := h
      exact mk_congr ((Equiv.ulift α).symm.trans (e.trans (Equiv.ulift β))))
    c

/-- Addition: `#α + #β = #(α ⊕ β)`. -/
def add (c₁ c₂ : Cardinal.{u}) : Cardinal.{u} :=
  Quotient.lift₂
    (fun α β => #(α ⊕ β))
    (fun _ _ _ _ (h₁ : Nonempty _) (h₂ : Nonempty _) => by
      obtain ⟨e₁⟩ := h₁
      obtain ⟨e₂⟩ := h₂
      exact mk_congr {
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
      })
    c₁ c₂

/-- Multiplication: `#α * #β = #(α × β)`. -/
def mul (c₁ c₂ : Cardinal.{u}) : Cardinal.{u} :=
  Quotient.lift₂
    (fun α β => #(α × β))
    (fun _ _ _ _ (h₁ : Nonempty _) (h₂ : Nonempty _) => by
      obtain ⟨e₁⟩ := h₁
      obtain ⟨e₂⟩ := h₂
      exact mk_congr {
        toFun := fun p => (e₁.toFun p.1, e₂.toFun p.2)
        invFun := fun p => (e₁.invFun p.1, e₂.invFun p.2)
        left_inv := fun p => by simp [e₁.left_inv, e₂.left_inv]
        right_inv := fun p => by simp [e₁.right_inv, e₂.right_inv]
      })
    c₁ c₂

/-- Exponentiation: `#α ^ #β = #(β → α)`. -/
def power (c₁ c₂ : Cardinal.{u}) : Cardinal.{u} :=
  Quotient.lift₂
    (fun α β => #(β → α))
    (fun _ _ _ _ (h₁ : Nonempty _) (h₂ : Nonempty _) => by
      obtain ⟨e₁⟩ := h₁
      obtain ⟨e₂⟩ := h₂
      exact mk_congr {
        toFun := fun f b => e₁.toFun (f (e₂.invFun b))
        invFun := fun g b => e₁.invFun (g (e₂.toFun b))
        left_inv := fun f => funext fun b => by simp [e₁.left_inv, e₂.left_inv]
        right_inv := fun g => funext fun b => by simp [e₁.right_inv, e₂.right_inv]
      })
    c₁ c₂

/-- Indexed sum: `∑ i, #(f i) = #(Σ i, f i)`. -/
def sum {ι : Type u} (f : ι → Type u) : Cardinal.{u} := #(Σ i, f i)

/-- Indexed product: `∏ i, #(f i) = #(∀ i, f i)`. -/
def prod {ι : Type u} (f : ι → Type u) : Cardinal.{u} := #(∀ i, f i)

/-- Injective function between types. -/
def Injective {α β : Type u} (f : α → β) : Prop := ∀ x y, f x = f y → x = y

/-- Surjective function between types. -/
def Surjective {α β : Type u} (f : α → β) : Prop := ∀ y, ∃ x, f x = y

/-- Ordering on cardinals: `#α ≤ #β ↔ ∃ f : α → β, Injective f`. -/
def le (c₁ c₂ : Cardinal.{u}) : Prop :=
  Quotient.lift₂
    (fun α β => ∃ f : α → β, Injective f)
    (fun _ _ _ _ (h₁ : Nonempty _) (h₂ : Nonempty _) => by
      obtain ⟨e₁⟩ := h₁
      obtain ⟨e₂⟩ := h₂
      exact propext ⟨
        fun ⟨f, hf⟩ => ⟨
          fun x => e₂.toFun (f (e₁.invFun x)),
          fun x y h => by
            have h1 : f (e₁.invFun x) = f (e₁.invFun y) := by
              have := congrArg e₂.invFun h
              simpa [e₂.left_inv] using this
            have h2 : e₁.invFun x = e₁.invFun y := hf _ _ h1
            have := congrArg e₁.toFun h2
            simpa [e₁.right_inv] using this
        ⟩,
        fun ⟨g, hg⟩ => ⟨
          fun x => e₂.invFun (g (e₁.toFun x)),
          fun x y h => by
            have h1 : g (e₁.toFun x) = g (e₁.toFun y) := by
              have := congrArg e₂.toFun h
              simpa [e₂.right_inv] using this
            have h2 : e₁.toFun x = e₁.toFun y := hg _ _ h1
            have := congrArg e₁.invFun h2
            simpa [e₁.left_inv] using this
        ⟩
      ⟩)
    c₁ c₂

def lt (c₁ c₂ : Cardinal.{u}) : Prop := le c₁ c₂ ∧ ¬ le c₂ c₁

theorem add_comm (c₁ c₂ : Cardinal.{u}) : add c₁ c₂ = add c₂ c₁ :=
  Quotient.inductionOn₂ c₁ c₂ fun α β => mk_congr (Equiv.sumComm α β)

theorem mul_comm (c₁ c₂ : Cardinal.{u}) : mul c₁ c₂ = mul c₂ c₁ :=
  Quotient.inductionOn₂ c₁ c₂ fun α β => mk_congr (Equiv.prodComm α β)

theorem add_zero (c : Cardinal.{u}) : add c zero = c :=
  Quotient.inductionOn c fun α => mk_congr (Equiv.sumEmpty α)

theorem zero_add (c : Cardinal.{u}) : add zero c = c :=
  Quotient.inductionOn c fun α => mk_congr (Equiv.emptySum α)

/-- Cantor's theorem: no type surjects onto its powerset `α → Prop`. -/
theorem cantor_no_surjection (α : Type u) (f : α → (α → Prop)) : ¬ Surjective f := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj (fun x => ¬ f x x)
  have hiff : f a a ↔ ¬ f a a := by
    have := congrFun ha a
    exact ⟨fun h => by rwa [this] at h, fun h => by rwa [this]⟩
  exact (fun hna => hna (hiff.mpr hna)) (fun ha' => hiff.mp ha' ha')

end Cardinal

end MiniCardinal
