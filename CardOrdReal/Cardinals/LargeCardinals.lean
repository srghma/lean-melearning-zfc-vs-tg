/-!
# LargeCardinals

Formal statements of the **Kunen Inconsistency** and **Berkeley Cardinals**
in pure type theory / membership structures, inspired by:
- `TearGosling/large_cardinal_openquestions` (Kunen inconsistency)
- `hzyhhzy/large-cardinal-research` (Berkeley cardinals reported inconsistent with ZF,
  Dec 2026; not yet peer reviewed)

Uses full first-order syntax (`FOFormula`) and relativized satisfaction (`evalIn`),
requires `κ`/`δ` to be ordinals (`IsOrd`), and parameterizes `ElemEmbIn` by the
domain `T` so `IsBerkeley` demands elementarity *in `(T, ∈)`* (not just `M`).
-/

namespace LargeCardinals

universe u

/-- A model of set theory: a carrier `V` with a membership relation `mem`. -/
structure SetModel : Type (u + 1) where
  V : Type u
  mem : V → V → Prop

/--
First-order formulas in the language `{=, ∈}` with `n` free variables
(de Bruijn indices).
-/
inductive FOFormula : Nat → Type where
  | eq {n : Nat} : Fin n → Fin n → FOFormula n
  | mem {n : Nat} : Fin n → Fin n → FOFormula n
  | not {n : Nat} : FOFormula n → FOFormula n
  | and {n : Nat} : FOFormula n → FOFormula n → FOFormula n
  | ex {n : Nat} : FOFormula (n + 1) → FOFormula n

/-- Extend an environment `Fin n → α` with a new element at index `0`. -/
def snocEnv {α : Type u} {n : Nat} (env : Fin n → α) (a : α) : Fin (n + 1) → α
  | ⟨0, _⟩ => a
  | ⟨k + 1, h⟩ => env ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Relativized first-order satisfaction of `φ` inside domain `dom : M.V → Prop`. -/
def evalIn (M : SetModel.{u}) (dom : M.V → Prop) : {n : Nat} → FOFormula n → (Fin n → M.V) → Prop
  | _, .eq i j, env => env i = env j
  | _, .mem i j, env => M.mem (env i) (env j)
  | _, .not φ, env => ¬ evalIn M dom φ env
  | _, .and φ ψ, env => evalIn M dom φ env ∧ evalIn M dom ψ env
  | _, .ex φ, env => ∃ a : M.V, dom a ∧ evalIn M dom φ (snocEnv env a)

/-- Full-model satisfaction (`dom = True`). -/
def eval (M : SetModel.{u}) {n : Nat} (φ : FOFormula n) (env : Fin n → M.V) : Prop :=
  evalIn M (fun _ => True) φ env

/--
A nontrivial elementary embedding `j : (dom, ∈) → (dom, ∈)` preserving
and reflecting **all** first-order formulas in the language `{=, ∈}`.
-/
structure ElemEmbIn (M : SetModel.{u}) (dom : M.V → Prop) where
  j : M.V → M.V
  maps_to : ∀ x : M.V, dom x → dom (j x)
  /-- Full first-order elementarity on `dom`. -/
  elementary
    : ∀ {n : Nat} (φ : FOFormula n) (env : Fin n → M.V),
      (∀ i : Fin n, dom (env i)) → (evalIn M dom φ (fun i => j (env i)) ↔ evalIn M dom φ env)
  /-- `j` is nontrivial on `dom`. -/
  nontrivial : ∃ x : M.V, dom x ∧ j x ≠ x

/-- Elementary embedding of the whole model `M → M`. -/
abbrev ElemEmb (M : SetModel.{u}) := ElemEmbIn M (fun _ => True)

/-- A set `x` is **transitive** if every element of an element of `x` is in `x`. -/
def IsTransitive (M : SetModel.{u}) (x : M.V) : Prop :=
  ∀ y z : M.V, M.mem y z → M.mem z x → M.mem y x

/--
A set `α` is a (von Neumann) **ordinal** in `M`:
transitive, strictly linearly ordered by `∈` on its elements, and well-founded by `∈`.
-/
def IsOrd (M : SetModel.{u}) (α : M.V) : Prop :=
  IsTransitive M α ∧ (∀ x : M.V, M.mem x α → ¬ M.mem x x)
    ∧ (∀ x y z : M.V, M.mem x α → M.mem y α → M.mem z α → M.mem x y → M.mem y z → M.mem x z)
    ∧ (∀ x y : M.V, M.mem x α → M.mem y α → M.mem x y ∨ x = y ∨ M.mem y x)
    ∧ (∀ x : M.V, M.mem x α → Acc M.mem x)

/--
`κ` is a **critical point** of `e : ElemEmbIn M dom` if `κ` is an ordinal in `dom`,
`e.j κ ≠ κ`, and `e.j` fixes every element (ordinal) strictly below `κ`.
-/
def IsCritIn (M : SetModel.{u}) (dom : M.V → Prop) (e : ElemEmbIn M dom) (κ : M.V) : Prop :=
  dom κ ∧ IsOrd M κ ∧ e.j κ ≠ κ ∧ ∀ α : M.V, M.mem α κ → e.j α = α

/--
**Reinhardt cardinal** (inconsistent with ZFC by Kunen's theorem):
there exists a nontrivial elementary embedding `j : (V, ∈) → (V, ∈)` with an
ordinal critical point `κ`.
-/
def HasReinhardt (M : SetModel.{u}) : Prop :=
  ∃ (e : ElemEmb M) (κ : M.V), IsCritIn M (fun _ => True) e κ

/--
**Berkeley cardinal** `δ` (stronger than Reinhardt; reported inconsistent with ZF).
Here `j` is external; this matches the set-theoretic notion when `M` has full replacement:
`δ` is an ordinal such that for every transitive set `T` containing `δ`,
and every `α ∈ δ`, there is a nontrivial elementary embedding `j : (T, ∈) → (T, ∈)`
(elementary **in `T`**) whose ordinal critical point `κ` satisfies `α ∈ κ ∈ δ`.
-/
def IsBerkeley (M : SetModel.{u}) (δ : M.V) : Prop :=
  IsOrd M δ
    ∧ ∀ T : M.V,
      IsTransitive M T → M.mem δ T
        → ∀ α : M.V,
          M.mem α δ
            → ∃ (e : ElemEmbIn M (fun x => M.mem x T)) (κ : M.V),
              IsCritIn M (fun x => M.mem x T) e κ ∧ M.mem α κ ∧ M.mem κ δ

/--
Second-order replacement: the image of a set under ANY map `M.V → M.V` is a set.
-/
def HasFullReplacement (M : SetModel.{u}) : Prop :=
  ∀ (F : M.V → M.V) (a : M.V), ∃ b : M.V, ∀ y : M.V,
    M.mem y b ↔ ∃ x : M.V, M.mem x a ∧ F x = y

/--
Statement of **Kunen's Inconsistency Theorem** (second-order form):
a model of ZFC with full replacement has NO Reinhardt cardinal.
Full replacement is needed: `HasReinhardt` uses an external `j`, and e.g. if `0#`
exists then `L ⊨ ZFC` has a nontrivial elementary `j : L → L`.
-/
def KunenInconsistency (M : SetModel.{u}) (SatisfiesZFC : SetModel.{u} → Prop) : Prop :=
  SatisfiesZFC M → HasFullReplacement M → ¬ HasReinhardt M

end LargeCardinals
