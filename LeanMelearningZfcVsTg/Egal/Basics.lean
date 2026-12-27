import LeanMelearningZfcVsTg.Egal.Core
import LeanMelearningZfcVsTg.Formalizations.Signatures
import LeanMelearningZfcVsTg.Basic.Closure

universe u

open scoped SetTheory

namespace SetTheory
open Classical

namespace EgalHOTG
variable {S : Type u} [Membership S S]

/-- Separation in Egal. -/
noncomputable def toSep (h : EgalHOTG S) (a : S) (P : S → Prop) : S :=
  h.Union (h.Repl a fun x => if P x then h.upair x x else h.Empty)

theorem mem_toSep (h : EgalHOTG S) (a : S) (P : S → Prop) (z : S) :
    z ∈ h.toSep a P ↔ z ∈ a ∧ P z := by
  unfold toSep
  rw [h.union_eq]
  constructor
  · rintro ⟨Y, zY, hY⟩
    obtain ⟨x, xa, rfl⟩ := (h.repl_eq _ _ _).mp hY
    by_cases p : P x
    · rw [ite_eq_left p, h.upair_spec] at zY
      rcases zY with rfl | rfl <;> exact ⟨xa, p⟩
    · rw [ite_eq_right p] at zY
      exact (h.empty_ax ⟨z, zY⟩).elim
  · rintro ⟨za, p⟩
    exact ⟨h.upair z z, (h.upair_spec _ _ _).mpr (Or.inl rfl),
      (h.repl_eq _ _ _).mpr ⟨z, za, (ite_eq_left p).symm⟩⟩

theorem wf_mem (h : EgalHOTG S) : WellFounded (fun a b : S => a ∈ b) :=
  ⟨fun x => h.in_ind (Acc _) (fun X ih => Acc.intro X ih) x⟩

/-- `R x` is the level `V_(rank x)`, defined by ∈-recursion. No ordinals needed. -/
noncomputable def R (h : EgalHOTG S) : S → S :=
  h.wf_mem.fix fun x ih =>
    h.Union (h.Repl x fun y => if k : y ∈ x then h.Power (ih y k) else h.Empty)

theorem mem_R (h : EgalHOTG S) (x z : S) : z ∈ h.R x ↔ ∃ y ∈ x, Subset z (h.R y) := by
  have e : h.R x = h.Union (h.Repl x fun y => if y ∈ x then h.Power (h.R y) else h.Empty) := by
    unfold R
    rw [WellFounded.fix_eq]
    rfl
  rw [e, h.union_eq]
  constructor
  · rintro ⟨Y, zY, hY⟩
    obtain ⟨y, yx, rfl⟩ := (h.repl_eq _ _ _).mp hY
    rw [ite_eq_left yx] at zY
    exact ⟨y, yx, (h.power_eq _ _).mp zY⟩
  · rintro ⟨y, yx, zy⟩
    exact ⟨h.Power (h.R y), (h.power_eq _ _).mpr zy,
      (h.repl_eq _ _ _).mpr ⟨y, yx, (ite_eq_left yx).symm⟩⟩

theorem R_trans (h : EgalHOTG S) (x : S) : IsTransSet (h.R x) := by
  refine h.in_ind (fun x => IsTransSet (h.R x)) (fun x ih z zR w wz => ?_) x
  obtain ⟨y, yx, zy⟩ := (h.mem_R x z).mp zR
  exact (h.mem_R x w).mpr ⟨y, yx, ih y yx w (zy w wz)⟩

theorem sub_R (h : EgalHOTG S) (x : S) : Subset x (h.R x) := by
  refine h.in_ind (fun x => Subset x (h.R x)) (fun x ih y yx => ?_) x
  exact (h.mem_R x y).mpr ⟨y, yx, ih y yx⟩

theorem R_mono (h : EgalHOTG S) {a b : S} (m : h.R a ∈ h.R b) : Subset (h.R a) (h.R b) :=
  h.R_trans b _ m

/-- Levels are linearly ordered by `∈`. -/
theorem R_tri (h : EgalHOTG S) (x y : S) : h.R x ∈ h.R y ∨ h.R x = h.R y ∨ h.R y ∈ h.R x := by
  revert y
  refine h.in_ind (fun x => ∀ y, h.R x ∈ h.R y ∨ h.R x = h.R y ∨ h.R y ∈ h.R x)
    (fun x ihx => ?_) x
  intro y
  refine h.in_ind (fun y => h.R x ∈ h.R y ∨ h.R x = h.R y ∨ h.R y ∈ h.R x) (fun y ihy => ?_) y
  by_cases c1 : h.R x ∈ h.R y
  · exact Or.inl c1
  by_cases c2 : h.R y ∈ h.R x
  · exact Or.inr (Or.inr c2)
  refine Or.inr (Or.inl ?_)
  -- every level below one side is below the other
  have lift : ∀ u v : S, (∀ a ∈ u, h.R a ∈ h.R v) → Subset (h.R u) (h.R v) := by
    intro u v k z zu
    obtain ⟨a, au, za⟩ := (h.mem_R u z).mp zu
    obtain ⟨b, bv, ab⟩ := (h.mem_R v _).mp (k a au)
    exact (h.mem_R v z).mpr ⟨b, bv, fun w wz => ab w (za w wz)⟩
  have inR : ∀ u a : S, a ∈ u → h.R a ∈ h.R u := fun u a au =>
    (h.mem_R u _).mpr ⟨a, au, fun _ k => k⟩
  have xy : Subset (h.R x) (h.R y) := lift x y fun a ax => by
    rcases ihx a ax y with k | k | k
    · exact k
    · exact (c2 (k ▸ inR x a ax)).elim
    · exact (c2 (h.R_trans x _ (inR x a ax) _ k)).elim
  have yx : Subset (h.R y) (h.R x) := lift y x fun b bY => by
    rcases ihy b bY with k | k | k
    · exact (c1 (h.R_trans y _ (inR y b bY) _ k)).elim
    · exact (c1 (k.symm ▸ inR y b bY)).elim
    · exact k
  exact h.set_ext _ _ xy yx


end EgalHOTG

end SetTheory
