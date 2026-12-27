import LeanMelearningZfcVsTg.TG.Universes
import LeanMelearningZfcVsTg.Formalizations.Signatures

universe u

open scoped SetTheory

namespace SetTheory
open Classical
variable {S : Type u} [Membership S S]

namespace TG
variable (t : TG S) [Nonempty S]

noncomputable def toEgal (t : TG S) [Nonempty S] : EgalHOTG S where
  Empty := t.e
  Union := t.toCoreZF.uni
  Power := t.pow
  Repl := fun X F => t.toCoreZF.img F X
  UnivOf := fun N => choose (t.exists_least_universe N)
  Eps := fun P => if k : ∃ x, P x then choose k else t.e
  eps_spec := fun P x px => by
    have k : ∃ x, P x := ⟨x, px⟩
    simp only [dif_pos k]; exact choose_spec k
  set_ext := fun X Y a b => t.extensionality X Y fun z => ⟨a z, b z⟩
  in_ind := by
    intro P step X
    apply Classical.byContradiction
    intro nX
    let h := t.toCoreZF
    let c : Nat → S := fun n => Nat.rec (h.sing X) (fun _ x => h.uni x) n
    obtain ⟨r, hr⟩ := t.natRange c
    let B := h.sep (h.uni r) (fun y => ¬ P y)
    have XB : X ∈ B := h.mem_sep.mpr
      ⟨h.mem_uni.mpr ⟨c 0, (hr _).mpr ⟨0, rfl⟩, h.mem_sing.mpr rfl⟩, nX⟩
    obtain ⟨y, yB, ymin⟩ := h.regularity B ⟨X, XB⟩
    obtain ⟨yT, nPy⟩ := h.mem_sep.mp yB
    refine nPy (step y fun z zy => Classical.byContradiction fun nPz => ymin z ?_ zy)
    obtain ⟨a, ar, ya⟩ := h.mem_uni.mp yT
    obtain ⟨n, rfl⟩ := (hr a).mp ar
    exact h.mem_sep.mpr ⟨h.mem_uni.mpr ⟨c (n+1), (hr _).mpr ⟨n+1, rfl⟩,
      h.mem_uni.mpr ⟨y, ya, zy⟩⟩, nPz⟩
  empty_ax := fun ⟨x, hx⟩ => t.not_mem_e x hx
  union_eq := fun X x => t.toCoreZF.mem_uni.trans
    ⟨fun ⟨y, a, b⟩ => ⟨y, b, a⟩, fun ⟨y, b, a⟩ => ⟨y, a, b⟩⟩
  power_eq := fun _ _ => t.mem_pow
  repl_eq := fun _ _ _ => t.toCoreZF.mem_img
  univOf_in := fun N => (choose_spec (t.exists_least_universe N)).1
  univOf_trans := fun N => (choose_spec (t.exists_least_universe N)).2.1.1
  univOf_zfClosed := fun N => (choose_spec (t.exists_least_universe N)).2.1.2
  univOf_min := fun N => (choose_spec (t.exists_least_universe N)).2.2

noncomputable def toConLeche (t : TG S) [Nonempty S] : ConLecheOmegaChain S :=
  let E := t.toEgal
  { t.toCoreZF with
    powerset := fun x => ⟨t.pow x, fun _ => t.mem_pow⟩
    univChain := fun n => Nat.rec (E.UnivOf t.e) (fun _ x => E.UnivOf x) n
    univChain_step := fun _ => E.univOf_in _
    univChain_univ := fun n => by
      cases n <;> exact ⟨E.univOf_trans _, E.univOf_zfClosed _⟩ }

end TG

end SetTheory
