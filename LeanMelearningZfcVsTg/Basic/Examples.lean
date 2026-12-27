import LeanMelearningZfcVsTg.Basic.Axioms

universe u

open scoped SetTheory

namespace SetTheory

/-! ### 🧪 Examples of how to use `CoreZF`, `ZFC`, and `TG` -/

/-- 🎯 Every set `a` has a singleton `{a}` (just pair `a` with itself). -/
theorem CoreZF.singleton {S : Type u} [Membership S S] (h : CoreZF S) (a : S) :
    ∃ s : S, s =₁ {a} := by
  obtain ⟨s, hs⟩ := h.pairing a a
  refine ⟨s, fun x => ?_⟩
  constructor
  · intro hx
    cases (hs x).mp hx with
    | inl hxa => exact hxa
    | inr hxa => exact hxa
  · intro hxa
    exact (hs x).mpr (Or.inl hxa)

/-- 🕳️ The empty set is unique (by extensionality). -/
theorem CoreZF.empty_unique {S : Type u} [Membership S S] (h : CoreZF S)
    {e₁ e₂ : S} (h₁ : IsEmpty e₁) (h₂ : IsEmpty e₂) : e₁ = e₂ :=
  h.extensionality e₁ e₂ fun z =>
    ⟨fun hz => False.elim (h₁ z hz), fun hz => False.elim (h₂ z hz)⟩

/--
📐 Example with `ZFC`:
The unique empty set `e` belongs to some inductive set `ω`.
-/
example {S : Type u} [Membership S S] (h : ZFC S) :
    ∃ e ω : S, IsEmpty e ∧ IsInductive ω ∧ e ∈ ω := by
  obtain ⟨e, he⟩ := h.empty
  obtain ⟨ω, hω⟩ := h.infinity
  obtain ⟨e', he', he'ω⟩ := hω.1
  have heq : e' = e := h.toCoreZF.empty_unique he' he
  exact ⟨e, ω, he, hω, heq ▸ he'ω⟩

/--
🪐 Example with `TG`:
Every set `x` lives inside a Tarski universe `u` that contains `𝒫(x)` and every subset of `x`.
-/
example {S : Type u} [Membership S S] (h : TG S) (x : S) :
    ∃ u : S, x ∈ u ∧ (∃ p : S, p =ₚ 𝒫 x ∧ p ∈ u) ∧ (∀ y : S, y ⊆' x → y ∈ u) := by
  obtain ⟨u, hxu, hsub, hpow, _⟩ := h.tarski x
  exact ⟨u, hxu, hpow x hxu, hsub x hxu⟩

/--
🚀 Example combining `TG` + `CoreZF.singleton`:
In `TG`, we can build `{x}` and immediately put it inside a Tarski universe `u`!
-/
example {S : Type u} [Membership S S] (h : TG S) (x : S) :
    ∃ s u : S, s =₁ {x} ∧ s ∈ u ∧ ∀ y : S, y ⊆' u → y ≈' u ∨ y ∈ u := by
  obtain ⟨s, hs⟩ := h.toCoreZF.singleton x
  obtain ⟨u, hsu, _, _, hcard⟩ := h.tarski s
  exact ⟨s, u, hs, hsu, hcard⟩

end SetTheory
