/-!
# LargeCardinals

Formal statements of the **Kunen Inconsistency** and **Berkeley Cardinals**
in pure type theory / membership structures, inspired by:
- `TearGosling/large_cardinal_openquestions` (Kunen inconsistency)
- `hzyhhzy/large-cardinal-research` (Berkeley cardinals inconsistent with ZF)

Notice: these are *axiomatic/structural* definitions of large-cardinal
principles (`ElemEmb`, critical point, Reinhardt, Berkeley) — zero Mathlib!
-/

namespace LargeCardinals

universe u

/-- A model of set theory: a carrier `V` with a membership relation `mem`. -/
structure SetModel : Type (u + 1) where
  V : Type u
  mem : V → V → Prop

/-- A nontrivial elementary embedding `j : M → M` with respect to a
class of formulas (here abstracted as predicates preserved by `j`). -/
structure ElemEmb (M : SetModel.{u}) where
  j : M.V → M.V
  /-- `j` preserves and reflects membership. -/
  map_mem_iff : ∀ x y : M.V, M.mem (j x) (j y) ↔ M.mem x y
  /-- `j` is nontrivial: it moves at least one element. -/
  nontrivial : ∃ x : M.V, j x ≠ x

/-- A set `x` is **transitive** if every element of an element of `x` is in `x`. -/
def IsTransitive (M : SetModel.{u}) (x : M.V) : Prop :=
  ∀ y z : M.V, M.mem y z → M.mem z x → M.mem y x

/-- `κ` is a **critical point** of `j` if `j` moves `κ` and fixes everything below `κ`. -/
def IsCrit (M : SetModel.{u}) (e : ElemEmb M) (κ : M.V) : Prop :=
  e.j κ ≠ κ ∧ ∀ α : M.V, M.mem α κ → e.j α = α

/-- **Reinhardt cardinal** (inconsistent with ZFC by Kunen's theorem!):
there exists a nontrivial elementary embedding `j : V → V` with a critical point `κ`. -/
def HasReinhardt (M : SetModel.{u}) : Prop :=
  ∃ (e : ElemEmb M) (κ : M.V), IsCrit M e κ

/-- **Berkeley cardinal** `δ` (stronger than Reinhardt; inconsistent with ZF!):
for every transitive set `T` containing `δ`, and every `α ∈ δ`, there is a
nontrivial elementary embedding `j : T → T` whose critical point `κ` satisfies `α ∈ κ ∈ δ`. -/
def IsBerkeley (M : SetModel.{u}) (δ : M.V) : Prop :=
  ∀ T : M.V, IsTransitive M T → M.mem δ T →
    ∀ α : M.V, M.mem α δ →
      ∃ (e : ElemEmb M) (κ : M.V),
        IsCrit M e κ ∧
        M.mem α κ ∧
        M.mem κ δ ∧
        (∀ x : M.V, M.mem x T → M.mem (e.j x) T)

/-- Statement of **Kunen's Inconsistency Theorem**:
in any model satisfying ZFC, there is NO Reinhardt cardinal. -/
def KunenInconsistency (M : SetModel.{u}) (SatisfiesZFC : SetModel.{u} → Prop) : Prop :=
  SatisfiesZFC M → ¬ HasReinhardt M

end LargeCardinals
