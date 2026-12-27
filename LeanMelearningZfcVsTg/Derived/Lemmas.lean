import LeanMelearningZfcVsTg.Basic.Axioms
import LeanMelearningZfcVsTg.Basic.Closure

universe u

open scoped SetTheory

namespace SetTheory
variable {S : Type u} [Membership S S]

/-! ### 🧰 Derived axioms & bridge theorems -/

/--
🕳️ In any nonempty model of `CoreZF`, the **Empty Set** exists:
just apply Replacement with the always-false relation `fun _ _ => False` to any set `a`.
-/
theorem CoreZF.empty_of_nonempty [Nonempty S] (h : CoreZF S) :
    ∃ e : S, IsEmpty e := by
  obtain ⟨a⟩ := ‹Nonempty S›
  obtain ⟨e, he⟩ := h.replacement (fun _ _ => False) (fun _ _ _ h1 _ => False.elim h1) a
  refine ⟨e, fun y hy => ?_⟩
  obtain ⟨_, _, hfalse⟩ := (he y).mp hy
  exact hfalse

/-- 🕳️ Therefore every nonempty model of `TG` has an empty set (no separate axiom needed!). -/
theorem TG.empty [Nonempty S] (h : TG S) :
    ∃ e : S, IsEmpty e :=
  h.toCoreZF.empty_of_nonempty

/--
✂️ **Axiom Schema of Separation** derived from `CoreZF.replacement` (with `[Nonempty S]`):
given any set `a` and any predicate `P : S → Prop`, `{x ∈ a | P x}` is a set.
-/
theorem CoreZF.separation [Nonempty S] (h : CoreZF S) (a : S) (P : S → Prop) :
    ∃ b : S, ∀ y : S, y ∈ b ↔ y ∈ a ∧ P y := by
  by_cases hne : ∃ x ∈ a, P x
  · obtain ⟨x₀, hx₀a, hx₀P⟩ := hne
    let φ : S → S → Prop := fun x y => (P x ∧ y = x) ∨ (¬ P x ∧ y = x₀)
    have hfun : ∀ x y₁ y₂ : S, φ x y₁ → φ x y₂ → y₁ = y₂ := by
      intro x y₁ y₂ h₁ h₂
      cases h₁ with
      | inl h₁ =>
        cases h₂ with
        | inl h₂ => exact h₁.2.trans h₂.2.symm
        | inr h₂ => exact False.elim (h₂.1 h₁.1)
      | inr h₁ =>
        cases h₂ with
        | inl h₂ => exact False.elim (h₁.1 h₂.1)
        | inr h₂ => exact h₁.2.trans h₂.2.symm
    obtain ⟨b, hb⟩ := h.replacement φ hfun a
    refine ⟨b, fun y => ?_⟩
    constructor
    · intro hy
      obtain ⟨x, hxa, hφ⟩ := (hb y).mp hy
      cases hφ with
      | inl h₁ => exact h₁.2 ▸ ⟨hxa, h₁.1⟩
      | inr h₂ => exact h₂.2 ▸ ⟨hx₀a, hx₀P⟩
    · intro ⟨hya, hPy⟩
      exact (hb y).mpr ⟨y, hya, Or.inl ⟨hPy, rfl⟩⟩
  · obtain ⟨e, he⟩ := h.empty_of_nonempty
    exact ⟨e, fun y => ⟨fun hy => False.elim (he y hy), fun ⟨hya, hPy⟩ => False.elim (hne ⟨y, hya, hPy⟩)⟩⟩

/--
🕳️ Every **inhabited** Grothendieck universe contains any empty set `e`
(since `e ⊆ x` vacuously, so `e ∈ 𝒫(x) ∈ U`, and transitivity puts `e ∈ U`).
-/
theorem empty_mem_of_inhabited_grothendieck {e U : S}
    (he : IsEmpty e) (hinh : ∃ x : S, x ∈ U) (hU : IsGrothendieckUniverseHO U) :
    e ∈ U := by
  obtain ⟨x, hxU⟩ := hinh
  obtain ⟨p, hp, hpU⟩ := hU.2.2.1 x hxU
  have hep : e ∈ p := (hp e).mpr fun z hz => False.elim (he z hz)
  exact hU.1 p hpU e hep

/--
👯 Any `ZF_closed` set `U` containing an empty set `e` is closed under unordered pairs `{a, b}`:
build `p₁ = 𝒫(e) = {e}` and `p₂ = 𝒫(p₁) = {e, {e}}` (2 distinct elements), then replace via `e ↦ a, p₁ ↦ b`.
-/
theorem zfClosed_upair_mem {e U : S}
    (hext : ∀ x y : S, (∀ z : S, z ∈ x ↔ z ∈ y) → x = y)
    (he : IsEmpty e) (heU : e ∈ U) (hZF : IsZFClosedHO U)
    {a b : S} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ p : S, p =₂ {a, b} ∧ p ∈ U := by
  classical
  -- Step 1: p₁ = 𝒫(e) = {e} ∈ U
  obtain ⟨p₁, hp₁, hp₁U⟩ := hZF.2.1 e heU
  have hp₁_iff : ∀ x : S, x ∈ p₁ ↔ x = e := by
    intro x
    rw [hp₁]
    constructor
    · intro hxe
      exact hext x e fun z => ⟨fun hz => False.elim (he z (hxe z hz)), fun hz => False.elim (he z hz)⟩
    · rintro rfl z hz
      exact False.elim (he z hz)
  -- Step 2: p₂ = 𝒫(p₁) = {e, p₁} ∈ U
  obtain ⟨p₂, hp₂, hp₂U⟩ := hZF.2.1 p₁ hp₁U
  have hp₂_iff : ∀ x : S, x ∈ p₂ ↔ x = e ∨ x = p₁ := by
    intro x
    rw [hp₂]
    constructor
    · intro hxp₁
      by_cases hex : e ∈ x
      · refine Or.inr (hext x p₁ fun z => ?_)
        constructor
        · intro hz; exact hxp₁ z hz
        · intro hz; exact ((hp₁_iff z).mp hz) ▸ hex
      · refine Or.inl (hext x e fun z => ?_)
        constructor
        · intro hz
          have hze : z = e := (hp₁_iff z).mp (hxp₁ z hz)
          exact False.elim (hex (hze ▸ hz))
        · intro hz; exact False.elim (he z hz)
    · rintro (rfl | rfl) z hz
      · exact False.elim (he z hz)
      · exact hz
  have hp₁_ne_e : p₁ ≠ e := fun heq => he e (heq ▸ (hp₁_iff e).mpr rfl)
  -- Step 3: replace `e ↦ a` and `p₁ ↦ b` inside `p₂`
  let F : S → S := fun z => if z = e then a else b
  have hF : ∀ z ∈ p₂, F z ∈ U := by
    intro z _
    change (if z = e then a else b) ∈ U
    split <;> assumption
  obtain ⟨R, hR, hRU⟩ := hZF.2.2 p₂ hp₂U F hF
  refine ⟨R, fun w => ?_, hRU⟩
  rw [hR]
  constructor
  · rintro ⟨z, hz, rfl⟩
    cases (hp₂_iff z).mp hz with
    | inl hze =>
      left; simp [F, hze]
    | inr hzp₁ =>
      right; simp [F, hzp₁, hp₁_ne_e]
  · rintro (rfl | rfl)
    · exact ⟨e, (hp₂_iff e).mpr (Or.inl rfl), by simp [F]⟩
    · exact ⟨p₁, (hp₂_iff p₁).mpr (Or.inr rfl), by simp [F, hp₁_ne_e]⟩

/--
♾️ **Main bridge theorem:** any `ZF_closed` set `U` containing an empty set `e` is **inductive**!
(This is the classic Egal proof of `UnivOfEmptyInfinite`, generalized to any `ZF_closed` set.)
-/
theorem zfClosed_isInductive {e U : S}
    (hext : ∀ x y : S, (∀ z : S, z ∈ x ↔ z ∈ y) → x = y)
    (he : IsEmpty e) (heU : e ∈ U) (hZF : IsZFClosedHO U) :
    IsInductive U := by
  refine ⟨⟨e, he, heU⟩, ?_⟩
  intro y hyU
  obtain ⟨sing, hsing, hsingU⟩ := zfClosed_upair_mem hext he heU hZF hyU hyU
  obtain ⟨pair, hpair, hpairU⟩ := zfClosed_upair_mem hext he heU hZF hyU hsingU
  obtain ⟨s, hs, hsU⟩ := hZF.1 pair hpairU
  refine ⟨s, fun z => ?_, hsU⟩
  rw [hs]
  constructor
  · rintro ⟨Y, hY, hzY⟩
    cases (hpair Y).mp hY with
    | inl hYy => exact Or.inl (hYy ▸ hzY)
    | inr hYs =>
      have : z = y ∨ z = y := (hsing z).mp (hYs ▸ hzY)
      exact Or.inr (this.elim id id)
  · rintro (hzy | rfl)
    · exact ⟨y, (hpair y).mpr (Or.inl rfl), hzy⟩
    · exact ⟨sing, (hpair sing).mpr (Or.inr rfl), (hsing z).mpr (Or.inl rfl)⟩

end SetTheory
