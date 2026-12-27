-- Replace `SetTheory` below with the module name of your own file.
import LeanMelearningZfcVsTg.Derived.CoreZF
import LeanMelearningZfcVsTg.TG.Grothendieck
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.Cardinal.Regular

/-! ### Mathlib's `ZFSet` as a model -/
universe v
namespace SetTheory
open Cardinal Ordinal
open scoped ZFSet
attribute [local instance] Classical.allZFSetDefinable

theorem zfset_coreZF : CoreZF ZFSet.{v} where
  extensionality := fun _ _ k => ZFSet.ext k
  regularity := fun x ⟨y, yx⟩ => by
    obtain ⟨z, zx, e⟩ := ZFSet.regularity x (fun h => ZFSet.notMem_empty y (h ▸ yx))
    exact ⟨z, zx, fun w wx wz =>
      ZFSet.notMem_empty w (e ▸ ZFSet.mem_inter.mpr ⟨wx, wz⟩)⟩
  pairing := fun a b => ⟨{a, b}, fun _ => ZFSet.mem_pair⟩
  union := fun x => ⟨ZFSet.sUnion x, fun _ => ZFSet.mem_sUnion⟩
  replacement := fun φ fn a => by
    classical
    let F : ZFSet.{v} → ZFSet.{v} := fun x => Classical.epsilon (φ x)
    refine ⟨ZFSet.image F (ZFSet.sep (fun x => ∃ y, φ x y) a), fun y => ?_⟩
    rw [ZFSet.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨xa, ex⟩ := ZFSet.mem_sep.mp hx
      exact ⟨x, xa, Classical.epsilon_spec ex⟩
    · rintro ⟨x, xa, p⟩
      exact ⟨x, ZFSet.mem_sep.mpr ⟨xa, y, p⟩, fn x _ _ (Classical.epsilon_spec ⟨y, p⟩) p⟩

/-- No extra assumptions: `ZFSet` satisfies your `ZFC`. -/
theorem zfset_ZFC : ZFC ZFSet.{v} :=
  { zfset_coreZF with
    empty := ⟨∅, ZFSet.notMem_empty⟩
    powerset := fun x => ⟨ZFSet.powerset x, fun _ => ZFSet.mem_powerset⟩
    infinity := by
      refine ⟨ZFSet.omega, ⟨∅, ZFSet.notMem_empty, ZFSet.omega_zero⟩, fun y hy => ?_⟩
      refine ⟨insert y y, fun z => ?_, ZFSet.omega_succ hy⟩
      rw [ZFSet.mem_insert_iff, or_comm]
    choice := zfset_coreZF.choice }

/-- `V_κ` is a Grothendieck universe when `κ` is inaccessible. -/
theorem vonNeumann_universe {κ : Cardinal.{v}} (hκ : κ.IsInaccessible) :
    IsGrothendieckUniverseHO (ZFSet.vonNeumann κ.ord) := by
  have lim : Order.IsSuccLimit κ.ord := isSuccLimit_ord hκ.aleph0_lt.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X XU z zX
    exact ZFSet.isTransitive_vonNeumann _ X XU zX
  · intro X XU
    refine ⟨ZFSet.sUnion X, fun _ => ZFSet.mem_sUnion, ?_⟩
    rw [ZFSet.mem_vonNeumann] at XU ⊢
    exact (ZFSet.rank_sUnion_le X).trans_lt XU
  · intro X XU
    refine ⟨ZFSet.powerset X, fun _ => ZFSet.mem_powerset, ?_⟩
    rw [ZFSet.mem_vonNeumann] at XU ⊢
    rw [ZFSet.rank_powerset]
    exact lim.succ_lt XU
  · intro X XU F FU
    refine ⟨ZFSet.image F X, fun y => ?_, ?_⟩
    · rw [ZFSet.mem_image]
      exact ⟨fun ⟨x, a, b⟩ => ⟨x, a, b.symm⟩, fun ⟨x, a, b⟩ => ⟨x, a, b.symm⟩⟩
    rw [ZFSet.mem_vonNeumann] at XU ⊢
    -- `X` has fewer than `κ` elements
    have small : ZFSet.card X < κ := by
      refine (ZFSet.card_mono (ZFSet.subset_vonNeumann.mpr le_rfl)).trans_lt ?_
      rw [ZFSet.card_vonNeumann, ← hκ.preBeth_ord]
      exact preBeth_strictMono XU
    -- so by regularity the ranks of the values are bounded below `κ`
    let f : Shrink.{v} X → Ordinal.{v} := fun i =>
      Order.succ (ZFSet.rank (F ((equivShrink X).symm i).1))
    have bound : (⨆ i, f i) < κ.ord := by
      apply Ordinal.iSup_lt_of_lt_cof
      · rw [hκ.isRegular.cof_ord]; exact small
      · intro i
        exact lim.succ_lt (ZFSet.mem_vonNeumann.mp (FU _ ((equivShrink X).symm i).2))
    refine lt_of_le_of_lt (ZFSet.rank_le_iff.mpr fun y hy => ?_) bound
    obtain ⟨x, xX, rfl⟩ := ZFSet.mem_image.mp hy
    have le := Ordinal.le_iSup f (equivShrink X ⟨x, xX⟩)
    simp only [f, Equiv.symm_apply_apply] at le
    exact (Order.lt_succ _).trans_le le

/-- With unboundedly many inaccessibles, `ZFSet` satisfies your `TG`. -/
theorem zfset_TG
    (I : ∀ c : Cardinal.{v}, ∃ κ : Cardinal.{v}, c < κ ∧ κ.IsInaccessible) :
    TG ZFSet.{v} := by
  have : Nonempty ZFSet.{v} := ⟨∅⟩
  refine TG_of_universes zfset_coreZF fun N => ?_
  obtain ⟨κ, lt, hκ⟩ := I (ZFSet.rank N).card
  exact ⟨_, ZFSet.mem_vonNeumann.mpr (lt_ord.mpr lt), vonNeumann_universe hκ⟩

/-- No extra assumptions: one level up, Lean already provides a universe containing `ω`. -/
theorem zfset_has_universe :
    ∃ U : ZFSet.{v+1}, Ordinal.omega0.toZFSet ∈ U ∧ IsGrothendieckUniverseHO U := by
  have hκ : Cardinal.IsInaccessible Cardinal.univ.{v, v+1} := Cardinal.IsInaccessible.univ
  have U := vonNeumann_universe hκ
  refine ⟨_, ?_, U⟩
  rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet, Cardinal.lt_ord, Ordinal.card_omega0]
  exact hκ.aleph0_lt
end SetTheory
