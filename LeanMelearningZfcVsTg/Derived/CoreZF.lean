import LeanMelearningZfcVsTg.Basic.Axioms
import LeanMelearningZfcVsTg.Basic.Predicates

universe u

open scoped SetTheory

namespace SetTheory
open Classical
variable {S : Type u} [Membership S S]

/-! Additions: paste after your definitions (which must use `S : Type u`). -/

namespace CoreZF
variable (h : CoreZF S)
include h

noncomputable def up (a b : S) : S := choose (h.pairing a b)
theorem mem_up {a b x : S} : x ∈ h.up a b ↔ x = a ∨ x = b := choose_spec (h.pairing a b) x
noncomputable def sing (a : S) : S := h.up a a
theorem mem_sing {a x : S} : x ∈ h.sing a ↔ x = a := by simp [sing, h.mem_up]
noncomputable def uni (a : S) : S := choose (h.union a)
theorem mem_uni {a x : S} : x ∈ h.uni a ↔ ∃ y ∈ a, x ∈ y := choose_spec (h.union a) x
noncomputable def bun (a b : S) : S := h.uni (h.up a b)
theorem mem_bun {a b x : S} : x ∈ h.bun a b ↔ x ∈ a ∨ x ∈ b := by
  simp only [bun, h.mem_uni, h.mem_up]
  constructor
  · rintro ⟨y, rfl | rfl, hx⟩
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact ⟨a, Or.inl rfl, hx⟩
    · exact ⟨b, Or.inr rfl, hx⟩

theorem image_ex (a : S) (F : S → S) : ∃ b : S, ∀ y, y ∈ b ↔ ∃ x ∈ a, y = F x :=
  h.replacement (fun x y => y = F x) (fun _ _ _ e1 e2 => e1.trans e2.symm) a
noncomputable def img (F : S → S) (a : S) : S := choose (h.image_ex a F)
theorem mem_img {F : S → S} {a y : S} : y ∈ h.img F a ↔ ∃ x ∈ a, y = F x :=
  choose_spec (h.image_ex a F) y

/-- Separation in three lines: no `Nonempty`, no case split. -/
theorem sep_ex (a : S) (P : S → Prop) : ∃ b : S, ∀ y, y ∈ b ↔ y ∈ a ∧ P y := by
  obtain ⟨b, hb⟩ := h.replacement (fun x y => P x ∧ y = x)
    (fun _ _ _ e1 e2 => e1.2.trans e2.2.symm) a
  refine ⟨b, fun y => (hb y).trans ⟨?_, fun ⟨ya, py⟩ => ⟨y, ya, py, rfl⟩⟩⟩
  rintro ⟨x, xa, px, rfl⟩
  exact ⟨xa, px⟩
noncomputable def sep (a : S) (P : S → Prop) : S := choose (h.sep_ex a P)
theorem mem_sep {a y : S} {P : S → Prop} : y ∈ h.sep a P ↔ y ∈ a ∧ P y :=
  choose_spec (h.sep_ex a P) y

noncomputable def op (a b : S) : S := h.up (h.sing a) (h.up a b)
theorem op_spec (a b : S) : IsOrderedPair a b (h.op a b) :=
  ⟨h.sing a, h.up a b, fun _ => h.mem_sing, fun _ => h.mem_up, fun _ => h.mem_up⟩

theorem not_self_mem (a : S) : a ∉ a := by
  intro ha
  obtain ⟨y, hy, hmin⟩ := h.regularity (h.sing a) ⟨a, h.mem_sing.mpr rfl⟩
  cases h.mem_sing.mp hy
  exact hmin a (h.mem_sing.mpr rfl) ha

/-- ⚠️ With second-order Replacement, Choice is already a theorem of `CoreZF`. -/
theorem choice : AxiomOfChoice S := by
  intro X hX
  let c : S → S := fun x => if hx : ∃ y, y ∈ x then choose hx else x
  have hc : ∀ x ∈ X, c x ∈ x := fun x hx => by
    simp only [c, dif_pos (hX x hx)]; exact choose_spec (hX x hx)
  refine ⟨h.img (fun x => h.op x (c x)) X, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := h.mem_img.mp hp
    exact ⟨x, hx, c x, hc x hx, h.op_spec _ _⟩
  · intro x hx
    exact ⟨c x, hc x hx, _, h.mem_img.mpr ⟨x, hx, rfl⟩, h.op_spec _ _⟩
  · intro x y₁ y₂ p₁ p₂ h1 h2 o1 o2
    obtain ⟨x1, _, rfl⟩ := h.mem_img.mp h1
    obtain ⟨x2, _, rfl⟩ := h.mem_img.mp h2
    obtain ⟨a1, b1⟩ := orderedPair_inj h.extensionality o1 (h.op_spec _ _)
    obtain ⟨a2, b2⟩ := orderedPair_inj h.extensionality o2 (h.op_spec _ _)
    rw [b1, b2, ← a1, ← a2]
end CoreZF

end SetTheory
