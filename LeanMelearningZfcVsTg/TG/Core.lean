import LeanMelearningZfcVsTg.Derived.CoreZF
import LeanMelearningZfcVsTg.Formalizations.Signatures

universe u

open scoped SetTheory

namespace SetTheory
open Classical
variable {S : Type u} [Membership S S]

/-! ### Variants of Tarski's axiom -/
theorem metamath_iff_mizar : MetamathGroth S ↔ MizarTarskiA S := by
  constructor
  · intro m N
    obtain ⟨y, hN, hz, hc⟩ := m N
    exact ⟨y, hN, fun X hX => (hz X hX).1, fun X hX => (hz X hX).2, hc⟩
  · intro m N
    obtain ⟨y, hN, h1, h2, hc⟩ := m N
    exact ⟨y, hN, fun z hz => ⟨h1 z hz, h2 z hz⟩, hc⟩

theorem TG_iff_mizar : TG S ↔ CoreZF S ∧ MizarTarskiA S := by
  constructor
  · intro t
    refine ⟨t.toCoreZF, fun N => ?_⟩
    obtain ⟨u, hN, hs, hp, hc⟩ := t.tarski N
    refine ⟨u, hN, hs, fun X hX => ?_, hc⟩
    obtain ⟨p, pp, pu⟩ := hp X hX
    exact ⟨p, pu, fun Y hY => (pp Y).mpr hY⟩
  · rintro ⟨h, m⟩
    refine ⟨h, fun N => ?_⟩
    obtain ⟨u, hN, hs, hp, hc⟩ := m N
    refine ⟨u, hN, hs, fun X hX => ?_, hc⟩
    obtain ⟨Z, Zu, hZ⟩ := hp X hX
    refine ⟨h.sep Z (fun y => Subset y X), fun y => ?_, hs Z Zu _ fun y hy => (h.mem_sep.mp hy).1⟩
    exact h.mem_sep.trans ⟨fun k => k.2, fun k => ⟨hZ y k, k⟩⟩

/-! ### TG proves Infinity -/
namespace TG
variable (t : TG S) [Nonempty S]

noncomputable def e (t : TG S) : S :=
  choose (t.toCoreZF.sep_ex (Classical.choice ‹Nonempty S›) (fun _ => False))
theorem not_mem_e (x : S) : x ∉ t.e := fun hx =>
  ((choose_spec (t.toCoreZF.sep_ex (Classical.choice ‹Nonempty S›) (fun _ => False)) x).mp hx).2

noncomputable def pow (t : TG S) (x : S) : S := choose (t.powerset x)
theorem mem_pow {x y : S} : y ∈ t.pow x ↔ Subset y x := choose_spec (t.powerset x) y

/-- Every Lean `Nat`-indexed family of sets is a set. -/
theorem natRange (t : TG S) [Nonempty S] (f : Nat → S) :
    ∃ b : S, ∀ y, y ∈ b ↔ ∃ n, y = f n := by
  let h := t.toCoreZF
  obtain ⟨u, heu, hsub, hpow, _⟩ := t.tarski t.e
  have sing_u : ∀ x ∈ u, h.sing x ∈ u := fun x hx => by
    obtain ⟨p, pp, pu⟩ := hpow x hx
    refine hsub p pu _ fun z hz => (pp z).mpr ?_
    cases h.mem_sing.mp hz; exact fun _ k => k
  let z : Nat → S := fun n => Nat.rec t.e (fun _ x => h.sing x) n
  have zu : ∀ n, z n ∈ u := fun n => by
    induction n with
    | zero => exact heu
    | succ n ih => exact sing_u _ ih
  have ne : ∀ n, t.e ≠ h.sing (z n) := fun n k =>
    t.not_mem_e (z n) (k.symm ▸ h.mem_sing.mpr rfl)
  have inj : ∀ n m, z n = z m → n = m := by
    intro n
    induction n with
    | zero =>
      intro m k
      cases m with
      | zero => rfl
      | succ m => exact (ne m k).elim
    | succ n ih =>
      intro m k
      cases m with
      | zero => exact (ne n k.symm).elim
      | succ m =>
        have : z n ∈ h.sing (z m) := by
          have k' : h.sing (z n) = h.sing (z m) := k
          exact k' ▸ h.mem_sing.mpr rfl
        rw [ih m (h.mem_sing.mp this)]
  obtain ⟨b, hb⟩ := h.replacement (fun x y => ∃ n, x = z n ∧ y = f n)
    (fun x y1 y2 ⟨n, a, b⟩ ⟨m, c, d⟩ => by
      have := inj n m (a.symm.trans c); subst this; exact b.trans d.symm) u
  refine ⟨b, fun y => (hb y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, _, n, _, k⟩; exact ⟨n, k⟩
  · rintro ⟨n, k⟩; exact ⟨z n, zu n, n, rfl, k⟩

theorem infinity (t : TG S) [Nonempty S] : ∃ x : S, IsInductive x := by
  let h := t.toCoreZF
  let v : Nat → S := fun n => Nat.rec t.e (fun _ x => h.bun x (h.sing x)) n
  obtain ⟨w, hw⟩ := t.natRange v
  refine ⟨w, ⟨t.e, t.not_mem_e, (hw _).mpr ⟨0, rfl⟩⟩, fun y hy => ?_⟩
  obtain ⟨n, rfl⟩ := (hw y).mp hy
  refine ⟨v (n+1), fun z => ?_, (hw _).mpr ⟨n+1, rfl⟩⟩
  show z ∈ h.bun (v n) (h.sing (v n)) ↔ _
  rw [h.mem_bun, h.mem_sing]

/-- The headline comparison: every (nonempty) model of TG is a model of ZFC. -/
theorem toZFC (t : TG S) [Nonempty S] : ZFC S :=
  { t.toCoreZF with
    empty := ⟨t.e, t.not_mem_e⟩
    powerset := fun x => ⟨t.pow x, fun _ => t.mem_pow⟩
    infinity := t.infinity
    choice := t.toCoreZF.choice }
end TG

end SetTheory
