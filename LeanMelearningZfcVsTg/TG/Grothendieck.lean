import LeanMelearningZfcVsTg.Egal.Conversions
import LeanMelearningZfcVsTg.TG.Universes
import LeanMelearningZfcVsTg.TG.Core
import LeanMelearningZfcVsTg.Basic.Closure

universe u

open scoped SetTheory

/-! ### Grothendieck's form: `CoreZF` + "every set lies in a universe" -/
namespace SetTheory
open Classical
variable {S : Type u} [Membership S S]

theorem TG_of_universes [Nonempty S] (h : CoreZF S)
    (univ : ∀ N : S, ∃ U : S, N ∈ U ∧ IsGrothendieckUniverseHO U) : TG S := by
  have hext := h.extensionality
  have N0 : S := Classical.choice ‹Nonempty S›
  have pw : ∀ x : S, ∃ p : S, IsPowerset x p := fun x => by
    obtain ⟨U, xU, _, _, pc, _⟩ := univ x
    obtain ⟨p, pp, _⟩ := pc x xU
    exact ⟨p, pp⟩
  let pow : S → S := fun x => choose (pw x)
  have mem_pow : ∀ x y, y ∈ pow x ↔ Subset y x := fun x => choose_spec (pw x)
  have least : ∀ N : S, ∃ M : S, N ∈ M ∧ IsGrothendieckUniverseHO M ∧
      ∀ W, N ∈ W → IsTransSet W → IsZFClosedHO W → Subset M W := by
    intro N
    obtain ⟨V, NV, Vtr, Vu, Vp, Vr⟩ := univ N
    let M := h.sep V (fun (x : S) => ∀ (W : S), N ∈ W → IsGrothendieckUniverseHO W → x ∈ W)
    have mem : ∀ x, x ∈ M ↔ x ∈ V ∧ ∀ W, N ∈ W → IsGrothendieckUniverseHO W → x ∈ W :=
      fun x => h.mem_sep
    have close : ∀ (q : S) (P : S → Prop), (∀ z, z ∈ q ↔ P z) →
        ∀ U : S, (∃ p : S, (∀ z, z ∈ p ↔ P z) ∧ p ∈ U) → q ∈ U := by
      intro q P hq U ⟨p, pp, pU⟩
      have : p = q := hext _ _ fun z => (pp z).trans (hq z).symm
      exact this ▸ pU
    refine ⟨M, (mem N).mpr ⟨NV, fun _ k _ => k⟩, ⟨?_, ?_, ?_, ?_⟩,
      fun W NW tr zf x xM => ((mem x).mp xM).2 W NW ⟨tr, zf⟩⟩
    · intro x xM z zx
      obtain ⟨xV, xa⟩ := (mem x).mp xM
      exact (mem z).mpr ⟨Vtr x xV z zx, fun W NW g => g.1 x (xa W NW g) z zx⟩
    · intro X XM
      obtain ⟨XV, Xa⟩ := (mem X).mp XM
      refine ⟨h.uni X, fun _ => h.mem_uni, (mem _).mpr ⟨?_, fun W NW g => ?_⟩⟩
      · exact close _ _ (fun _ => h.mem_uni) _ (Vu X XV)
      · exact close _ _ (fun _ => h.mem_uni) _ (g.2.1 X (Xa W NW g))
    · intro X XM
      obtain ⟨XV, Xa⟩ := (mem X).mp XM
      refine ⟨pow X, mem_pow X, (mem _).mpr ⟨?_, fun W NW g => ?_⟩⟩
      · exact close _ _ (mem_pow X) _ (Vp X XV)
      · exact close _ _ (mem_pow X) _ (g.2.2.1 X (Xa W NW g))
    · intro X XM F FM
      obtain ⟨XV, Xa⟩ := (mem X).mp XM
      refine ⟨h.img F X, fun _ => h.mem_img, (mem _).mpr ⟨?_, fun W NW g => ?_⟩⟩
      · exact close _ _ (fun _ => h.mem_img) _ (Vr X XV F fun x xX => ((mem _).mp (FM x xX)).1)
      · exact close _ _ (fun _ => h.mem_img) _
          (g.2.2.2 X (Xa W NW g) F fun x xX => ((mem _).mp (FM x xX)).2 W NW g)
  let e : S := h.sep N0 (fun _ => False)
  have E : EgalHOTG S :=
    { Empty := e
      Union := h.uni
      Power := pow
      Repl := fun X F => h.img F X
      UnivOf := fun N => choose (least N)
      Eps := fun P => @epsilon S ⟨N0⟩ P
      eps_spec := fun P x px => epsilon_spec ⟨x, px⟩
      set_ext := fun X Y a b => hext X Y fun z => ⟨a z, b z⟩
      in_ind := by
        intro P step X
        apply Classical.byContradiction
        intro nX
        -- a universe containing X is a ready-made transitive set
        obtain ⟨U, XU, tr, _⟩ := univ X
        let B := h.sep U (fun y => ¬ P y)
        have XB : X ∈ B := h.mem_sep.mpr ⟨XU, nX⟩
        obtain ⟨y, yB, ymin⟩ := h.regularity B ⟨X, XB⟩
        obtain ⟨yU, nPy⟩ := h.mem_sep.mp yB
        exact nPy (step y fun z zy => Classical.byContradiction fun nPz =>
          ymin z (h.mem_sep.mpr ⟨tr y yU z zy, nPz⟩) zy)
      empty_ax := fun ⟨x, hx⟩ => (h.mem_sep.mp hx).2
      union_eq := fun X x => h.mem_uni.trans
        ⟨fun ⟨y, a, b⟩ => ⟨y, b, a⟩, fun ⟨y, b, a⟩ => ⟨y, a, b⟩⟩
      power_eq := mem_pow
      repl_eq := fun _ _ _ => h.mem_img
      univOf_in := fun N => (choose_spec (least N)).1
      univOf_trans := fun N => (choose_spec (least N)).2.1.1
      univOf_zfClosed := fun N => (choose_spec (least N)).2.1.2
      univOf_min := fun N => (choose_spec (least N)).2.2 }
  exact E.toTG

theorem TG_iff_universes [Nonempty S] :
    TG S ↔ CoreZF S ∧ ∀ N : S, ∃ U : S, N ∈ U ∧ IsGrothendieckUniverseHO U :=
  ⟨fun t => ⟨t.toCoreZF, t.exists_universe⟩, fun ⟨h, u⟩ => TG_of_universes h u⟩
end SetTheory
