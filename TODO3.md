Here is the merged plan combining `TODO2.md` and `TODO.md` into a single, ordered roadmap with no duplicate or dropped items:

---

# Merged Formalization & Cleanup Plan

> **Guiding rule:** Preserve all existing declarations and comments; extend via new modules and thin wrappers rather than rewriting the existing proof development.

---

## Phase 1: Regression Harness & Small Cleanups

1. **Permanent axiom-regression check:**
   - Add a CI/script check running `#print axioms` on major theorems (`zfset_ZFC`, `zfset_TG`, `TG_iff_universes`, `TG.toZFC`, and later strictness theorems), failing on `sorryAx`.
2. **Consolidate `separation` / `sep_ex` (`Derived/Lemmas.lean`):**
   - Keep both `CoreZF.separation` and `CoreZF.sep_ex`, refactoring `CoreZF.separation` into a thin wrapper around the stronger `sep_ex` from `Derived/CoreZF.lean` while preserving both APIs and comments.
3. **File & module hygiene (without deleting substantive comments/theorems):**
   - Remove or update leftover copy-paste comments in `Derived/CoreZF.lean` (`Additions: paste after...`) and `Mathlib/ZFSet.lean` (`-- Replace SetTheory below...`).
   - Adjust section-header placement in `TG/Universes.lean` (header mentioning `toEgal` / `toConLeche`, which now live in `TG/Formalizers.lean`) and `Egal/WellOrdering.lean`.
   - Explicitly import the top-level modules (`Formalizations.Bridges`, `Egal.Conversions`, `TG.Formalizers`, `Derived.Lemmas`, etc.) in `LeanMelearningZfcVsTg.lean` so compilation does not rely solely on transitive imports through `Mathlib/ZFSet.lean`.
   - Optionally remove the unnecessary `[Nonempty S]` assumption captured on `TG.pow` and `TG.mem_pow` via `variable (t : TG S) [Nonempty S]` in `TG/Core.lean` (matching `TG.powerset` in `Basic/Axioms.lean`).

---

## Phase 2: Complete Remaining Higher-Order / Set-Level Bridges

1. **Converse of `regularity_of_InInd`:**
   - Extract `InInduction S` as a standalone theorem (currently embedded inside `TG.toEgal`; note precisely what is required beyond `CoreZF S`—e.g., `TG S` / `natRange` / transitive closures—if `CoreZF S → InInduction S` is stated).
2. **`ConLecheOmegaChain` → `ZFC` (`Formalizations/Bridges.lean` or `TG/Formalizers.lean`):**
   - Construct `ConLecheOmegaChain.toZFC : ZFC S` using `h.univChain 0` to witness `Nonempty S`, together with `empty_of_nonempty`, `h.powerset`, `univChain_one_isInductive`, and `CoreZF.choice`.
3. **`CoqVerimathTG` & `FelixHOTG` round-trips (`Egal/Conversions.lean`):**
   - Add direct `CoqVerimathTG S ↔ Nonempty S ∧ TG S` (composing through `EgalHOTG`).
   - Resolve `FelixHOTG.toEgal`'s external `InInduction S` argument: either separate `FelixHOTG` without `InInduction S` (showing `not_self_mem` / `regularity` fails via a non-well-founded / Quine-atom model) or pair it with an explicit `InInduction` variant.
4. **Bridges for currently unused Mizar FO universe declarations (`IsGrothendieckUniverseFO`, `IsMizarGrothendieckOf`):**
   - Generalize `EgalHOTG.zfClosed_HO_to_FO` to HO-to-FO closure under extensionality and classical choice, and show `TG.exists_universe` produces an `IsGrothendieckUniverseFO` universe.
   - Prove the converse FO-to-HO closure (`IsZFClosedFO U → IsZFClosedHO U`) only under explicit function-representability or `CoreZF` / ambient-choice hypotheses (unary union via `FamUnion` of the identity graph on `X`; replacement image `{F x | x ∈ X}` via building `{(x, {F x}) | x ∈ X}` with `CoreZF.replacement` and applying `IsFamUnionClosedFO`).
   - Deduce `TG S ↔ CoreZF S ∧ ∀ A : S, ∃ U : S, IsMizarGrothendieckOf A U`.
5. **Bridges for currently unused MeTTapedia declarations (`TypeBijection`, `IsTarskiUniverseTypeEquiv`):**
   - Connect `Nonempty (TypeBijection {x // x ∈ a} {x // x ∈ U})` to `EquinumerousHO a U` and set-level `a ≈' U`, and `subsets_bounded` + `subset_mem` to `Power_closed`.
   - Deduce `TG S ↔ CoreZF S ∧ ∀ s : S, ∃ U : S, s ∈ U ∧ IsTarskiUniverseTypeEquiv U` (under `[Nonempty S]`).
6. **Direct `MizarTarskiA ↔ EgalTarskiA_HO`:**
   - Add direct equivalences where the current development only routes indirectly through `TG` / `EgalHOTG`.

---

## Phase 3: Formalize First-Order Logic in `Logic/`

Create a new `Logic/` directory:

```text
Logic/
  Syntax.lean        — variables, terms, {∈}-formulas (=, ∈, ¬, ∧, ∃), free variables, substitution
  Satisfaction.lean  — parameter assignments (env : Nat → S) and satisfaction for ∈ and =
  Replacement.lean   — formula functionality, images, and first-order Replacement schema
```

- Use named or de Bruijn variables consistently, passing parameters via assignments.
- Prove basic satisfaction lemmas for equality, membership, connectives, and quantifiers before defining Replacement.
- **Explicit dependency direction:** show that relation-based `CoreZF.replacement` implies formula Replacement (by turning satisfaction into a relation). Keep the converse cleanly gated behind an explicit representability hypothesis stating that every ambient relation `φ : S → S → Prop` is formula-definable—never hide this assumption.

---

## Phase 4: Add First-Order Theories (`CoreZF_FO`, `ZFC_FO`, `TG_FO` / `FOTG`)

Create `TG/FOTG.lean`:
- Define first-order `CoreZF_FO`, `ZFC_FO`, `TG_FO`, and Mizar/Metamath-style FOTG (with a parametered first-order Replacement schema and first-order Tarski/Grothendieck axioms).
- Prove the embeddings `CoreZF S → CoreZF_FO S`, `ZFC S → ZFC_FO S`, `TG S → TG_FO S`, and the implications between `TG`, `MizarTarskiA`, and FOTG.
- Explicitly separate what no longer holds without second-order Replacement (in particular, `CoreZF_FO` does not derive `AxiomOfChoice` or `TG_iff_universes` without global choice).

---

## Phase 5: Prove Strictness & Extend `Mathlib/ZFSet.lean`

Choose one (or both) of these routes, keeping every inaccessible-cardinal or boundedness hypothesis explicit in theorem statements:

1. **Whole-`ZFSet` route (`ZFC ⊬ TG`):**
   - Prove a converse rank characterization for `ZFSet.vonNeumann`.
   - Derive `TG ZFSet.{v} → ∀ c, ∃ κ > c, κ.IsInaccessible`.
   - Under a bounded-inaccessibles hypothesis, combine `zfset_ZFC` with `¬ TG ZFSet.{v}` for a strictness witness.
2. **Explicit `V_κ` subtype-model route (`ZFC ⊬ TG` and `ConLecheOmegaChain ⊬ TG`):**
   - For transitive `U : ZFSet.{v}` (specifically `ZFSet.vonNeumann κ.ord`), define `[Membership S S]` on `S := {x : ZFSet.{v} // x ∈ U}` via `x.1 ∈ y.1`:
     - **`ZFC` ⇏ `TG`:** assuming an inaccessible exists, let `κ₀` be the **least** inaccessible cardinal; prove `ZFC S` and `¬ TG S` (any universe containing `ω` inside `V_{κ₀}` induces an inaccessible `< κ₀`).
     - **`ConLecheOmegaChain` ⇏ `TG`:** assuming an `ω`-chain of inaccessibles `κ₀ < κ₁ < ...` with a next inaccessible `κ` above `⨆ n, κₙ`, prove `ConLecheOmegaChain S` (using `univChain n = V_{κₙ}`) and `¬ TG S` (no universe inside `V_κ` contains `V_{⨆ n, κₙ}`).
3. *(Optional separate metamathematical track, not a substitute for explicit models)*: prove `TG ⊢ Con(ZFC)` via a set model inside a Grothendieck universe followed by a Gödel-II argument.
4. **Extend `Mathlib/ZFSet.lean` & lock regressions:**
   - Add FO universe and FOTG results for `ZFSet`.
   - Include the new FO and strictness theorems in the permanent `#print axioms` regression check.

---

### Suggested Immediate Next Step
Start in parallel on:
- **Phase 1:** add the permanent `#print axioms` CI check, wrap `CoreZF.separation` around `sep_ex`, and clean up the leftover comments/umbrella imports; and
- **Phase 3:** implement `Logic/Syntax.lean` and `Logic/Satisfaction.lean` with the core satisfaction lemmas.


====

## Phase 1: Regression Harness & Cleanups

### 1.1 `scripts/check_axioms.sh` + `LeanMelearningZfcVsTg/Regression/AxiomCheck.lean`

Create `LeanMelearningZfcVsTg/Regression/AxiomCheck.lean`:

```lean
import LeanMelearningZfcVsTg

open SetTheory

#print axioms SetTheory.zfset_coreZF
#print axioms SetTheory.zfset_ZFC
#print axioms SetTheory.zfset_TG
#print axioms SetTheory.zfset_has_universe
#print axioms SetTheory.TG.toZFC
#print axioms SetTheory.TG_iff_universes
#print axioms SetTheory.TG_iff_egal
#print axioms SetTheory.ConLecheOmegaChain.toZFC
```

Create `scripts/check_axioms.sh`:

```bash
#!/usr/bin/env bash
set -euo pipefail

lake build LeanMelearningZfcVsTg
out=$(lake env lean LeanMelearningZfcVsTg/Regression/AxiomCheck.lean 2>&1)
echo "$out"

if echo "$out" | grep -q "sorryAx"; then
  echo "ERROR: sorryAx detected in #print axioms output" >&2
  exit 1
fi
```

---

### 1.2 `LeanMelearningZfcVsTg.lean` (explicit top-level imports)

```lean
-- Umbrella module for the set-theory development.
import LeanMelearningZfcVsTg.Basic.Examples
import LeanMelearningZfcVsTg.Derived.Lemmas
import LeanMelearningZfcVsTg.Formalizations.Bridges
import LeanMelearningZfcVsTg.Egal.Conversions
import LeanMelearningZfcVsTg.TG.Formalizers
import LeanMelearningZfcVsTg.Logic.Replacement
import LeanMelearningZfcVsTg.TG.FOTG
import LeanMelearningZfcVsTg.Mathlib.ZFSet
```

---

### 1.3 `LeanMelearningZfcVsTg/Derived/Lemmas.lean` (`CoreZF.separation` wrapping `sep_ex`)

Import `LeanMelearningZfcVsTg.Derived.CoreZF` at the top of `Derived/Lemmas.lean`, and replace the body of `CoreZF.separation` with the wrapper:

```lean
import LeanMelearningZfcVsTg.Basic.Axioms
import LeanMelearningZfcVsTg.Basic.Closure
import LeanMelearningZfcVsTg.Derived.CoreZF
```

```lean
/--
✂️ **Axiom Schema of Separation** derived from `CoreZF.replacement` (with `[Nonempty S]`):
given any set `a` and any predicate `P : S → Prop`, `{x ∈ a | P x}` is a set.
-/
theorem CoreZF.separation [Nonempty S] (h : CoreZF S) (a : S) (P : S → Prop) :
    ∃ b : S, ∀ y : S, y ∈ b ↔ y ∈ a ∧ P y :=
  h.sep_ex a P
```

---

### 1.4 Small cleanup nits

- In `LeanMelearningZfcVsTg/Derived/CoreZF.lean`: replace `/-! Additions: paste after your definitions (which must use \`S : Type u\`). -/` with `/-! ### Derived operations and choice from \`CoreZF\` -/`.
- In `LeanMelearningZfcVsTg/Mathlib/ZFSet.lean`: remove `-- Replace \`SetTheory\` below with the module name of your own file.`.
- In `LeanMelearningZfcVsTg/Egal/WellOrdering.lean`: change `/-! ### Egal HOTG ⇒ Tarski's Axiom A, and the equivalence of the formalizations -/` to `/-! ### Zermelo's well-ordering theorem -/`.
- In `LeanMelearningZfcVsTg/TG/Universes.lean`: change `/-! ### TG ⇒ Egal HOTG (least universes) and ⇒ the ω-chain -/` to `/-! ### TG ⇒ least Grothendieck universes -/` (and add `/-! ### TG ⇒ Egal HOTG and ⇒ the ω-chain -/` in `TG/Formalizers.lean`).
- In `LeanMelearningZfcVsTg/TG/Core.lean`: scope `[Nonempty S]` after `pow` and `mem_pow` so they don't carry an unused `[Nonempty S]` parameter:

```lean
namespace TG
variable (t : TG S)

noncomputable def pow (t : TG S) (x : S) : S := choose (t.powerset x)
theorem mem_pow {x y : S} : y ∈ t.pow x ↔ Subset y x := choose_spec (t.powerset x) y

section Nonempty
variable [Nonempty S]
-- `e`, `not_mem_e`, `natRange`, `infinity`, `toZFC` unchanged here
end Nonempty
```

---

## Phase 2: Complete Remaining Higher-Order / Set-Level Bridges

### 2.1 `InInduction` converse from transitive closures (`Derived/Lemmas.lean` & `TG/Core.lean`)

In `LeanMelearningZfcVsTg/Derived/Lemmas.lean`:

```lean
/--
🔁 **Converse of `regularity_of_InInd`** when every set lies in a transitive set:
`CoreZF` + transitive closures implies `InInduction S`.
(Note: `CoreZF` alone cannot build infinite transitive closures without Infinity or Tarski.)
-/
theorem CoreZF.inInduction_of_transClosure (h : CoreZF S)
    (htc : ∀ X : S, ∃ T : S, X ∈ T ∧ IsTransSet T) : InInduction S := by
  intro P step X
  apply Classical.byContradiction
  intro nX
  obtain ⟨T, XT, Ttr⟩ := htc X
  let B := h.sep T (fun y => ¬ P y)
  have XB : X ∈ B := h.mem_sep.mpr ⟨XT, nX⟩
  obtain ⟨y, yB, ymin⟩ := h.regularity B ⟨X, XB⟩
  obtain ⟨yT, nPy⟩ := h.mem_sep.mp yB
  exact nPy (step y fun z zy => Classical.byContradiction fun nPz =>
    ymin z (h.mem_sep.mpr ⟨Ttr y yT z zy, nPz⟩) zy)
```

In `LeanMelearningZfcVsTg/TG/Core.lean` (inside `namespace TG` with `[Nonempty S]`):

```lean
/-- ✅ Every nonempty model of `TG` satisfies `InInduction S`. -/
theorem inInduction (t : TG S) [Nonempty S] : InInduction S :=
  t.toCoreZF.inInduction_of_transClosure fun X => by
    let h := t.toCoreZF
    let c : Nat → S := fun n => Nat.rec (h.sing X) (fun _ x => h.uni x) n
    obtain ⟨r, hr⟩ := t.natRange c
    refine ⟨h.uni r, h.mem_uni.mpr ⟨c 0, (hr _).mpr ⟨0, rfl⟩, h.mem_sing.mpr rfl⟩, ?_⟩
    intro y hy z hz
    obtain ⟨a, ar, ya⟩ := h.mem_uni.mp hy
    obtain ⟨n, rfl⟩ := (hr a).mp ar
    exact h.mem_uni.mpr ⟨c (n + 1), (hr _).mpr ⟨n + 1, rfl⟩, h.mem_uni.mpr ⟨y, ya, hz⟩⟩
```

---

### 2.2 Remaining Bridges (`LeanMelearningZfcVsTg/Formalizations/Bridges.lean`)

Add `import LeanMelearningZfcVsTg.Derived.CoreZF` and `import LeanMelearningZfcVsTg.TG.Core` to `Formalizations/Bridges.lean` (no cycles, since `TG.Core` only depends on `Derived.CoreZF` and `Formalizations.Signatures`), then append:

```lean
/-- 📐 Every `ConLecheOmegaChain` model is a model of `ZFC` (`univChain 0` witnesses `Nonempty S`). -/
theorem ConLecheOmegaChain.toZFC (h : ConLecheOmegaChain S) : ZFC S := by
  letI : Nonempty S := ⟨h.univChain 0⟩
  exact
    { h.toCoreZF with
      empty := h.toCoreZF.empty_of_nonempty
      powerset := h.powerset
      infinity := ⟨h.univChain 1, h.univChain_one_isInductive⟩
      choice := h.toCoreZF.choice }

/-- ⚖️ Under `CoreZF`, first-order and higher-order equinumerosity coincide. -/
theorem CoreZF.equip_iff_equipHO (h : CoreZF S) (X Y : S) :
    X ≈' Y ↔ EquinumerousHO X Y := by
  classical
  constructor
  · rintro ⟨R, hpairR, htot, hfun, hsurj, hinj⟩
    let f : S → S := fun u =>
      if k : ∃ w, ∃ p ∈ R, IsOrderedPair u w p then Classical.choose k else u
    have hf_graph : ∀ u ∈ X, ∃ p ∈ R, IsOrderedPair u (f u) p := by
      intro u hu
      obtain ⟨w, _, p, hpR, hop⟩ := htot u hu
      have k : ∃ w, ∃ p ∈ R, IsOrderedPair u w p := ⟨w, p, hpR, hop⟩
      simp only [f, dif_pos k]
      exact Classical.choose_spec k
    refine ⟨f, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨p, hpR, hop⟩ := hf_graph u hu
      obtain ⟨_, _, b, hbY, hop'⟩ := hpairR p hpR
      obtain ⟨_, hfb⟩ := orderedPair_inj h.extensionality hop hop'
      exact hfb ▸ hbY
    · intro u hu v hv hfeq
      obtain ⟨p₁, hp₁R, hop₁⟩ := hf_graph u hu
      obtain ⟨p₂, hp₂R, hop₂⟩ := hf_graph v hv
      exact hinj u v (f u) p₁ p₂ hp₁R hp₂R hop₁ (hfeq ▸ hop₂)
    · intro w hw
      obtain ⟨u, huX, p, hpR, hop⟩ := hsurj w hw
      obtain ⟨p', hp'R, hop'⟩ := hf_graph u huX
      exact ⟨u, huX, hfun u (f u) w p' p hp'R hpR hop' hop⟩
  · rintro ⟨f, hmap, hinj, hsurj⟩
    let R := h.img (fun a => h.op a (f a)) X
    refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hpR
      obtain ⟨a, haX, rfl⟩ := h.mem_img.mp hpR
      exact ⟨a, haX, f a, hmap a haX, h.op_spec a (f a)⟩
    · intro a haX
      exact ⟨f a, hmap a haX, h.op a (f a), h.mem_img.mpr ⟨a, haX, rfl⟩, h.op_spec a (f a)⟩
    · intro a b₁ b₂ p₁ p₂ hp₁R hp₂R hop₁ hop₂
      obtain ⟨a₁, _, rfl⟩ := h.mem_img.mp hp₁R
      obtain ⟨a₂, _, rfl⟩ := h.mem_img.mp hp₂R
      obtain ⟨ha₁, hb₁⟩ := orderedPair_inj h.extensionality hop₁ (h.op_spec a₁ (f a₁))
      obtain ⟨ha₂, hb₂⟩ := orderedPair_inj h.extensionality hop₂ (h.op_spec a₂ (f a₂))
      rw [hb₁, hb₂, ← ha₁, ← ha₂]
    · intro b hbY
      obtain ⟨a, haX, rfl⟩ := hsurj b hbY
      exact ⟨a, haX, h.op a (f a), h.mem_img.mpr ⟨a, haX, rfl⟩, h.op_spec a (f a)⟩
    · intro a₁ a₂ b p₁ p₂ hp₁R hp₂R hop₁ hop₂
      obtain ⟨x₁, hx₁X, rfl⟩ := h.mem_img.mp hp₁R
      obtain ⟨x₂, hx₂X, rfl⟩ := h.mem_img.mp hp₂R
      obtain ⟨h₁a, h₁b⟩ := orderedPair_inj h.extensionality hop₁ (h.op_spec x₁ (f x₁))
      obtain ⟨h₂a, h₂b⟩ := orderedPair_inj h.extensionality hop₂ (h.op_spec x₂ (f x₂))
      rw [h₁a, h₂a]
      exact hinj x₁ hx₁X x₂ hx₂X (h₁b.symm.trans h₂b)

/-- Direct equivalence between Mizar's `TARSKI_A:1` and Egal's higher-order statement under `CoreZF`. -/
theorem CoreZF.mizarTarskiA_iff_egalTarskiA_HO (h : CoreZF S) :
    MizarTarskiA S ↔ EgalTarskiA_HO S := by
  constructor
  · intro m N
    obtain ⟨M, hN, hsub, hpow, hcard⟩ := m N
    exact ⟨M, hN, hsub, hpow, fun X hXM => (hcard X hXM).imp (h.equip_iff_equipHO X M).mp id⟩
  · intro e N
    obtain ⟨M, hN, hsub, hpow, hcard⟩ := e N
    exact ⟨M, hN, hsub, hpow, fun X hXM => (hcard X hXM).imp (h.equip_iff_equipHO X M).mpr id⟩

/-- 🏛️ General HO-to-FO closure under `CoreZF` (using extensionality and classical choice). -/
theorem CoreZF.zfClosed_HO_to_FO (h : CoreZF S) {U : S} (hZF : IsZFClosedHO U) :
    IsZFClosedFO U := by
  classical
  refine ⟨hZF.2.1, ?_⟩
  intro A hAU f hpairf htotf hfunf
  let F : S → S := fun a =>
    if k : ∃ X, ∃ p ∈ f, IsOrderedPair a X p then Classical.choose k else A
  have hF_graph : ∀ a ∈ A, ∃ p ∈ f, IsOrderedPair a (F a) p := by
    intro a haA
    obtain ⟨b, _, p, hpf, hop⟩ := htotf a haA
    have k : ∃ X, ∃ p ∈ f, IsOrderedPair a X p := ⟨b, p, hpf, hop⟩
    simp only [F, dif_pos k]
    exact Classical.choose_spec k
  have hF_mem : ∀ a ∈ A, F a ∈ U := by
    intro a haA
    obtain ⟨p, hpf, hop⟩ := hF_graph a haA
    obtain ⟨_, _, b, hbU, hop'⟩ := hpairf p hpf
    obtain ⟨_, hb⟩ := orderedPair_inj h.extensionality hop hop'
    exact hb ▸ hbU
  obtain ⟨R, hR, hRU⟩ := hZF.2.2 A hAU F hF_mem
  obtain ⟨W, hW, hWU⟩ := hZF.1 R hRU
  refine ⟨W, hWU, fun w => ?_⟩
  rw [hW]
  constructor
  · rintro ⟨X, hXR, hwX⟩
    obtain ⟨a, haA, rfl⟩ := (hR X).mp hXR
    exact ⟨a, haA, F a, hF_mem a haA, hF_graph a haA, hwX⟩
  · rintro ⟨a, haA, X, _, ⟨p, hpf, hop⟩, hwX⟩
    obtain ⟨p', hp'f, hop'⟩ := hF_graph a haA
    have hXeq : F a = X := hfunf a (F a) X p' p hp'f hpf hop' hop
    exact ⟨X, (hR X).mpr ⟨a, haA, hXeq.symm⟩, hwX⟩

/-- 🏛️ FO-to-HO closure under `CoreZF` (using `CoreZF.replacement` to materialize function graphs). -/
theorem CoreZF.zfClosed_FO_to_HO (h : CoreZF S) {U : S}
    (hU : IsTransSet U) (hZF : IsZFClosedFO U) : IsZFClosedHO U := by
  refine ⟨?_, hZF.1, ?_⟩
  · intro X hXU
    let f := h.img (fun x => h.op x x) X
    have hpairf : ∀ p ∈ f, ∃ a ∈ X, ∃ b ∈ U, IsOrderedPair a b p := by
      intro p hp
      obtain ⟨a, haX, rfl⟩ := h.mem_img.mp hp
      exact ⟨a, haX, a, hU X hXU a haX, h.op_spec a a⟩
    have htotf : ∀ a ∈ X, ∃ b ∈ U, ∃ p ∈ f, IsOrderedPair a b p := by
      intro a haX
      exact ⟨a, hU X hXU a haX, h.op a a, h.mem_img.mpr ⟨a, haX, rfl⟩, h.op_spec a a⟩
    have hfunf : ∀ a b₁ b₂ p₁ p₂, p₁ ∈ f → p₂ ∈ f →
        IsOrderedPair a b₁ p₁ → IsOrderedPair a b₂ p₂ → b₁ = b₂ := by
      intro a b₁ b₂ p₁ p₂ hp₁ hp₂ o₁ o₂
      obtain ⟨x₁, _, rfl⟩ := h.mem_img.mp hp₁
      obtain ⟨x₂, _, rfl⟩ := h.mem_img.mp hp₂
      obtain ⟨e₁, f₁⟩ := orderedPair_inj h.extensionality o₁ (h.op_spec x₁ x₁)
      obtain ⟨e₂, f₂⟩ := orderedPair_inj h.extensionality o₂ (h.op_spec x₂ x₂)
      rw [f₁, f₂, ← e₁, ← e₂]
    obtain ⟨W, hWU, hW⟩ := hZF.2 X hXU f hpairf htotf hfunf
    refine ⟨W, fun w => (hW w).trans ⟨?_, ?_⟩, hWU⟩
    · rintro ⟨a, haX, Y, _, ⟨p, hpf, hop⟩, hwY⟩
      obtain ⟨x, _, rfl⟩ := h.mem_img.mp hpf
      obtain ⟨_, hy⟩ := orderedPair_inj h.extensionality hop (h.op_spec x x)
      exact ⟨a, haX, hy ▸ hwY⟩
    · rintro ⟨a, haX, hwa⟩
      exact ⟨a, haX, a, hU X hXU a haX, ⟨h.op a a, h.mem_img.mpr ⟨a, haX, rfl⟩, h.op_spec a a⟩, hwa⟩
  · have sing_mem : ∀ a ∈ U, h.sing a ∈ U := by
      intro a haU
      obtain ⟨p₁, hp₁, hp₁U⟩ := hZF.1 a haU
      obtain ⟨p₂, hp₂, hp₂U⟩ := hZF.1 p₁ hp₁U
      have hs_sub : Subset (h.sing a) p₁ := by
        intro z hz
        rw [h.mem_sing.mp hz]
        exact (hp₁ a).mpr fun _ k => k
      exact hU p₂ hp₂U (h.sing a) ((hp₂ (h.sing a)).mpr hs_sub)
    intro X hXU F hF
    let f := h.img (fun x => h.op x (h.sing (F x))) X
    have hpairf : ∀ p ∈ f, ∃ a ∈ X, ∃ b ∈ U, IsOrderedPair a b p := by
      intro p hp
      obtain ⟨a, haX, rfl⟩ := h.mem_img.mp hp
      exact ⟨a, haX, h.sing (F a), sing_mem (F a) (hF a haX), h.op_spec a (h.sing (F a))⟩
    have htotf : ∀ a ∈ X, ∃ b ∈ U, ∃ p ∈ f, IsOrderedPair a b p := by
      intro a haX
      exact ⟨h.sing (F a), sing_mem (F a) (hF a haX), h.op a (h.sing (F a)),
        h.mem_img.mpr ⟨a, haX, rfl⟩, h.op_spec a (h.sing (F a))⟩
    have hfunf : ∀ a b₁ b₂ p₁ p₂, p₁ ∈ f → p₂ ∈ f →
        IsOrderedPair a b₁ p₁ → IsOrderedPair a b₂ p₂ → b₁ = b₂ := by
      intro a b₁ b₂ p₁ p₂ hp₁ hp₂ o₁ o₂
      obtain ⟨x₁, _, rfl⟩ := h.mem_img.mp hp₁
      obtain ⟨x₂, _, rfl⟩ := h.mem_img.mp hp₂
      obtain ⟨e₁, f₁⟩ := orderedPair_inj h.extensionality o₁ (h.op_spec x₁ (h.sing (F x₁)))
      obtain ⟨e₂, f₂⟩ := orderedPair_inj h.extensionality o₂ (h.op_spec x₂ (h.sing (F x₂)))
      rw [f₁, f₂, ← e₁, ← e₂]
    obtain ⟨W, hWU, hW⟩ := hZF.2 X hXU f hpairf htotf hfunf
    refine ⟨W, fun w => (hW w).trans ⟨?_, ?_⟩, hWU⟩
    · rintro ⟨a, haX, Y, _, ⟨p, hpf, hop⟩, hwY⟩
      obtain ⟨x, hxX, rfl⟩ := h.mem_img.mp hpf
      obtain ⟨_, hy⟩ := orderedPair_inj h.extensionality hop (h.op_spec x (h.sing (F x)))
      exact ⟨x, hxX, h.mem_sing.mp (hy ▸ hwY)⟩
    · rintro ⟨x, hxX, rfl⟩
      exact ⟨x, hxX, h.sing (F x), sing_mem (F x) (hF x hxX),
        ⟨h.op x (h.sing (F x)), h.mem_img.mpr ⟨x, hxX, rfl⟩, h.op_spec x (h.sing (F x))⟩,
        h.mem_sing.mpr rfl⟩

theorem CoreZF.isGrothendieck_HO_iff_FO (h : CoreZF S) {U : S} :
    IsGrothendieckUniverseHO U ↔ IsGrothendieckUniverseFO U :=
  ⟨fun ⟨htr, hzf⟩ => ⟨htr, h.zfClosed_HO_to_FO hzf⟩,
   fun ⟨htr, hzf⟩ => ⟨htr, h.zfClosed_FO_to_HO htr hzf⟩⟩

/-- 🔁 Bridge between `EquinumerousHO` and MeTTapedia's `TypeBijection`. -/
theorem equinumerousHO_iff_typeBijection (X Y : S) :
    EquinumerousHO X Y ↔ Nonempty (TypeBijection {x : S // x ∈ X} {y : S // y ∈ Y}) := by
  classical
  constructor
  · rintro ⟨f, hmap, hinj, hsurj⟩
    let toFun : {x : S // x ∈ X} → {y : S // y ∈ Y} := fun x => ⟨f x.1, hmap x.1 x.2⟩
    let invFun : {y : S // y ∈ Y} → {x : S // x ∈ X} := fun y =>
      ⟨Classical.choose (hsurj y.1 y.2), (Classical.choose_spec (hsurj y.1 y.2)).1⟩
    refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
    · intro ⟨a, haX⟩
      apply Subtype.ext
      exact hinj _ (Classical.choose_spec (hsurj (f a) (hmap a haX))).1 a haX
        (Classical.choose_spec (hsurj (f a) (hmap a haX))).2
    · intro ⟨b, hbY⟩
      apply Subtype.ext
      exact (Classical.choose_spec (hsurj b hbY)).2
  · rintro ⟨⟨toFun, invFun, left_inv, right_inv⟩⟩
    let f : S → S := fun x => if hx : x ∈ X then (toFun ⟨x, hx⟩).1 else x
    refine ⟨f, ?_, ?_, ?_⟩
    · intro u hu
      simp only [f, dif_pos hu]
      exact (toFun ⟨u, hu⟩).2
    · intro u hu v hv hfeq
      simp only [f, dif_pos hu, dif_pos hv] at hfeq
      have hsub : toFun ⟨u, hu⟩ = toFun ⟨v, hv⟩ := Subtype.ext hfeq
      have harg := congrArg invFun hsub
      rw [left_inv, left_inv] at harg
      exact congrArg Subtype.val harg
    · intro w hw
      refine ⟨(invFun ⟨w, hw⟩).1, (invFun ⟨w, hw⟩).2, ?_⟩
      simp only [f, dif_pos (invFun ⟨w, hw⟩).2]
      exact congrArg Subtype.val (right_inv ⟨w, hw⟩)

theorem isTarskiUniverseTypeEquiv_iff_egalLocal (U : S) :
    IsTarskiUniverseTypeEquiv U ↔
      (∀ X ∈ U, ∀ Y : S, Y ⊆' X → Y ∈ U) ∧
      (∀ X ∈ U, ∃ Z ∈ U, ∀ Y : S, Y ⊆' X → Y ∈ Z) ∧
      (∀ X : S, X ⊆' U → EquinumerousHO X U ∨ X ∈ U) := by
  constructor
  · intro h
    refine ⟨fun _ hX _ hYX => h.subset_mem hX hYX,
      fun _ hX => h.subsets_bounded hX,
      fun X hXU => (h.subset_alternative hXU).imp (equinumerousHO_iff_typeBijection X U).mpr id⟩
  · rintro ⟨h1, h2, h3⟩
    exact
      { subset_mem := fun haU hba => h1 _ haU _ hba
        subsets_bounded := fun haU => h2 _ haU
        subset_alternative := fun haU =>
          (h3 _ haU).imp (equinumerousHO_iff_typeBijection _ U).mp id }

theorem CoreZF.isTarskiUniverseTypeEquiv_iff_mizarLocal (h : CoreZF S) (U : S) :
    IsTarskiUniverseTypeEquiv U ↔
      (∀ X ∈ U, ∀ Y : S, Y ⊆' X → Y ∈ U) ∧
      (∀ X ∈ U, ∃ Z ∈ U, ∀ Y : S, Y ⊆' X → Y ∈ Z) ∧
      (∀ X : S, X ⊆' U → X ≈' U ∨ X ∈ U) := by
  rw [isTarskiUniverseTypeEquiv_iff_egalLocal]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun X hXU => (h3 X hXU).imp (h.equip_iff_equipHO X U).mpr id⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun X hXU => (h3 X hXU).imp (h.equip_iff_equipHO X U).mp id⟩
```

### 2.3 Top-level Equivalences (`Egal/Conversions.lean` & `TG/Grothendieck.lean`)

In `LeanMelearningZfcVsTg/Egal/Conversions.lean`, append:

```lean
theorem TG_iff_coq : (Nonempty S ∧ TG S) ↔ Nonempty (CoqVerimathTG S) :=
  ⟨fun h => let ⟨e⟩ := TG_iff_egal.mp h; ⟨e.toCoq⟩,
   fun ⟨c⟩ => TG_iff_egal.mpr ⟨c.toEgal⟩⟩

theorem TG_iff_typeEquiv :
    TG S ↔ CoreZF S ∧ ∀ s : S, ∃ U : S, s ∈ U ∧ IsTarskiUniverseTypeEquiv U := by
  constructor
  · intro t
    refine ⟨t.toCoreZF, fun s => ?_⟩
    obtain ⟨U, hsU, h1, h2, h3⟩ := t.toMizarTarskiA s
    exact ⟨U, hsU, (t.toCoreZF.isTarskiUniverseTypeEquiv_iff_mizarLocal U).mpr ⟨h1, h2, h3⟩⟩
  · rintro ⟨h, hu⟩
    refine TG_iff_mizar.mpr ⟨h, fun s => ?_⟩
    obtain ⟨U, hsU, hU⟩ := hu s
    obtain ⟨h1, h2, h3⟩ := (h.isTarskiUniverseTypeEquiv_iff_mizarLocal U).mp hU
    exact ⟨U, hsU, h1, h2, h3⟩
```

In `LeanMelearningZfcVsTg/TG/Grothendieck.lean`, append:

```lean
theorem TG.exists_universe_FO (t : TG S) [Nonempty S] (N : S) :
    ∃ V : S, IsMizarGrothendieckOf N V := by
  obtain ⟨V, hNV, hV⟩ := t.exists_universe N
  exact ⟨V, hNV, (t.toCoreZF.isGrothendieck_HO_iff_FO).mp hV⟩

theorem TG_iff_mizarGrothendieck [Nonempty S] :
    TG S ↔ CoreZF S ∧ ∀ A : S, ∃ U : S, IsMizarGrothendieckOf A U := by
  rw [TG_iff_universes]
  constructor
  · rintro ⟨h, hu⟩
    refine ⟨h, fun A => ?_⟩
    obtain ⟨U, hAU, hU⟩ := hu A
    exact ⟨U, hAU, (h.isGrothendieck_HO_iff_FO).mp hU⟩
  · rintro ⟨h, hu⟩
    refine ⟨h, fun A => ?_⟩
    obtain ⟨U, hAU, hU⟩ := hu A
    exact ⟨U, hAU, (h.isGrothendieck_HO_iff_FO).mpr hU⟩
```

---

## Phase 3: Formalize First-Order Logic in `Logic/`

### 3.1 `LeanMelearningZfcVsTg/Logic/Syntax.lean`

```lean
namespace SetTheory
namespace Logic

/-- First-order formulas in the language `{∈, =}` with named variables `Nat`. -/
inductive Formula : Type where
  | eq  : Nat → Nat → Formula
  | mem : Nat → Nat → Formula
  | not : Formula → Formula
  | and : Formula → Formula → Formula
  | ex  : Nat → Formula → Formula
  deriving DecidableEq

namespace Formula

def or (φ ψ : Formula) : Formula := not (and (not φ) (not ψ))
def imp (φ ψ : Formula) : Formula := or (not φ) ψ
def iff (φ ψ : Formula) : Formula := and (imp φ ψ) (imp ψ φ)
def all (x : Nat) (φ : Formula) : Formula := not (ex x (not φ))

def freeVars : Formula → Nat → Prop
  | .eq i j, v   => v = i ∨ v = j
  | .mem i j, v  => v = i ∨ v = j
  | .not φ, v    => freeVars φ v
  | .and φ ψ, v  => freeVars φ v ∨ freeVars ψ v
  | .ex x φ, v   => v ≠ x ∧ freeVars φ v

def rename (f : Nat → Nat) : Formula → Formula
  | .eq i j   => .eq (f i) (f j)
  | .mem i j  => .mem (f i) (f j)
  | .not φ    => .not (rename f φ)
  | .and φ ψ  => .and (rename f φ) (rename f ψ)
  | .ex x φ   => .ex (f x) (rename f φ)

end Formula
end Logic
end SetTheory
```

---

### 3.2 `LeanMelearningZfcVsTg/Logic/Satisfaction.lean`

```lean
import LeanMelearningZfcVsTg.Logic.Syntax

universe u

namespace SetTheory
namespace Logic

def update {S : Type u} (env : Nat → S) (x : Nat) (a : S) : Nat → S :=
  fun v => if v = x then a else env v

@[simp] theorem update_self {S : Type u} (env : Nat → S) (x : Nat) (a : S) :
    update env x a x = a := by
  simp [update]

@[simp] theorem update_ne {S : Type u} (env : Nat → S) {x v : Nat} (h : v ≠ x) (a : S) :
    update env x a v = env v := by
  simp [update, h]

theorem update_comp_inj {S : Type u} (env : Nat → S) {f : Nat → Nat}
    (hf : ∀ a b, f a = f b → a = b) (x : Nat) (a : S) :
    (fun v => update env (f x) a (f v)) = update (fun v => env (f v)) x a := by
  funext v
  by_cases hv : v = x
  · subst hv; simp
  · have hfv : f v ≠ f x := fun h => hv (hf v x h)
    simp [hv, hfv]

def Satisfies (S : Type u) [Membership S S] (env : Nat → S) : Formula → Prop
  | .eq i j   => env i = env j
  | .mem i j  => env i ∈ env j
  | .not φ    => ¬ Satisfies S env φ
  | .and φ ψ  => Satisfies S env φ ∧ Satisfies S env ψ
  | .ex x φ   => ∃ a : S, Satisfies S (update env x a) φ

variable {S : Type u} [Membership S S]

@[simp] theorem satisfies_eq (env : Nat → S) (i j : Nat) :
    Satisfies S env (.eq i j) ↔ env i = env j := Iff.rfl

@[simp] theorem satisfies_mem (env : Nat → S) (i j : Nat) :
    Satisfies S env (.mem i j) ↔ env i ∈ env j := Iff.rfl

@[simp] theorem satisfies_not (env : Nat → S) (φ : Formula) :
    Satisfies S env (.not φ) ↔ ¬ Satisfies S env φ := Iff.rfl

@[simp] theorem satisfies_and (env : Nat → S) (φ ψ : Formula) :
    Satisfies S env (.and φ ψ) ↔ Satisfies S env φ ∧ Satisfies S env ψ := Iff.rfl

@[simp] theorem satisfies_ex (env : Nat → S) (x : Nat) (φ : Formula) :
    Satisfies S env (.ex x φ) ↔ ∃ a : S, Satisfies S (update env x a) φ := Iff.rfl

@[simp] theorem satisfies_or (env : Nat → S) (φ ψ : Formula) :
    Satisfies S env (φ.or ψ) ↔ Satisfies S env φ ∨ Satisfies S env ψ := by
  simp only [Formula.or, satisfies_not, satisfies_and]
  exact Classical.not_and_not_iff_or_not_not

@[simp] theorem satisfies_imp (env : Nat → S) (φ ψ : Formula) :
    Satisfies S env (φ.imp ψ) ↔ (Satisfies S env φ → Satisfies S env ψ) := by
  simp only [Formula.imp, satisfies_or, satisfies_not]
  exact Classical.imp_iff_not_or.symm

@[simp] theorem satisfies_iff (env : Nat → S) (φ ψ : Formula) :
    Satisfies S env (φ.iff ψ) ↔ (Satisfies S env φ ↔ Satisfies S env ψ) := by
  simp only [Formula.iff, satisfies_and, satisfies_imp]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun h => ⟨h.mp, h.mpr⟩⟩

@[simp] theorem satisfies_all (env : Nat → S) (x : Nat) (φ : Formula) :
    Satisfies S env (φ.all x) ↔ ∀ a : S, Satisfies S (update env x a) φ := by
  simp only [Formula.all, satisfies_not, satisfies_ex]
  exact Classical.not_exists_not

theorem satisfies_congr {env₁ env₂ : Nat → S} (φ : Formula)
    (h : ∀ v, φ.freeVars v → env₁ v = env₂ v) :
    Satisfies S env₁ φ ↔ Satisfies S env₂ φ := by
  induction φ generalizing env₁ env₂ with
  | eq i j =>
    simp only [Satisfies]
    rw [h i (Or.inl rfl), h j (Or.inr rfl)]
  | mem i j =>
    simp only [Satisfies]
    rw [h i (Or.inl rfl), h j (Or.inr rfl)]
  | not φ ih =>
    simp only [Satisfies]
    exact not_congr (ih h)
  | and φ ψ ih₁ ih₂ =>
    simp only [Satisfies]
    exact and_congr (ih₁ fun v hv => h v (Or.inl hv)) (ih₂ fun v hv => h v (Or.inr hv))
  | ex x φ ih =>
    simp only [Satisfies]
    refine exists_congr fun a => ih fun v hv => ?_
    by_cases hvx : v = x
    · subst hvx; simp
    · simp [hvx, h v ⟨hvx, hv⟩]

theorem satisfies_rename {env : Nat → S} {f : Nat → Nat}
    (hf : ∀ a b, f a = f b → a = b) (φ : Formula) :
    Satisfies S env (φ.rename f) ↔ Satisfies S (fun v => env (f v)) φ := by
  induction φ generalizing env with
  | eq i j => rfl
  | mem i j => rfl
  | not φ ih => exact not_congr (ih env)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ env) (ih₂ env)
  | ex x φ ih =>
    simp only [Formula.rename, Satisfies]
    refine exists_congr fun a => ?_
    rw [ih (update env (f x) a), update_comp_inj env hf x a]

end Logic
end SetTheory
```

---

### 3.3 `LeanMelearningZfcVsTg/Logic/Replacement.lean`

```lean
import LeanMelearningZfcVsTg.Logic.Satisfaction
import LeanMelearningZfcVsTg.Basic.Axioms

universe u

namespace SetTheory
namespace Logic

variable (S : Type u) [Membership S S]

/-- Binary relation on `S` defined by formula `φ` (input var `0`, output var `1`, parameters in `env`). -/
def RelOfFormula (φ : Formula) (env : Nat → S) (x y : S) : Prop :=
  Satisfies S (update (update env 0 x) 1 y) φ

/-- First-order Replacement schema with parameters. -/
def ReplacementFO : Prop :=
  ∀ (φ : Formula) (env : Nat → S),
    (∀ x y₁ y₂ : S, RelOfFormula S φ env x y₁ → RelOfFormula S φ env x y₂ → y₁ = y₂) →
    ∀ a : S, ∃ b : S, ∀ y : S, y ∈ b ↔ ∃ x ∈ a, RelOfFormula S φ env x y

/-- First-order Separation schema with parameters (var `0` is the element). -/
def SeparationFO : Prop :=
  ∀ (ψ : Formula) (env : Nat → S) (a : S),
    ∃ b : S, ∀ y : S, y ∈ b ↔ y ∈ a ∧ Satisfies S (update env 0 y) ψ

/-- Explicit representability predicate for bridging FO Replacement back to second-order Replacement. -/
def FormulaRepresentable (φ : S → S → Prop) : Prop :=
  ∃ (ψ : Formula) (env : Nat → S), ∀ x y : S, φ x y ↔ RelOfFormula S ψ env x y

variable {S}

/-- First-order Replacement implies first-order Separation (shifting parameters to avoid var `1`). -/
theorem separationFO_of_replacementFO (hrep : ReplacementFO S) : SeparationFO S := by
  intro ψ env a
  let bump : Nat → Nat := fun n => if n = 0 then 0 else n + 1
  have hbump : ∀ a b, bump a = bump b → a = b := by
    intro x y hxy
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [bump, hx, hy] at hxy ⊢
    · exact hx.trans hy.symm
    · omega
  let ψ' : Formula := .and (ψ.rename bump) (.eq 1 0)
  let env' : Nat → S := fun n => if n ≤ 1 then env 0 else env (n - 1)
  have env_eq : ∀ x y : S,
      (fun v => update (update env' 0 x) 1 y (bump v)) = update env 0 x := by
    intro x y
    funext v
    by_cases hv : v = 0
    · subst hv; simp [bump]
    · have h1 : bump v ≠ 1 := by simp [bump, hv]; omega
      have h0 : bump v ≠ 0 := by simp [bump, hv]
      have hle : ¬ (bump v ≤ 1) := by simp [bump, hv]; omega
      simp [bump, hv, h0, h1, env', hle]
  have hrel : ∀ x y : S,
      RelOfFormula S ψ' env' x y ↔ Satisfies S (update env 0 x) ψ ∧ y = x := by
    intro x y
    simp only [RelOfFormula, ψ', satisfies_and, satisfies_eq]
    rw [satisfies_rename hbump, env_eq]
    simp
  have hfun : ∀ x y₁ y₂ : S, RelOfFormula S ψ' env' x y₁ → RelOfFormula S ψ' env' x y₂ → y₁ = y₂ := by
    intro x y₁ y₂ h₁ h₂
    rw [hrel] at h₁ h₂
    exact h₁.2.trans h₂.2.symm
  obtain ⟨b, hb⟩ := hrep ψ' env' hfun a
  refine ⟨b, fun y => (hb y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨x, hxa, hxy⟩
    obtain ⟨hx, rfl⟩ := (hrel x y).mp hxy
    exact ⟨hxa, hx⟩
  · rintro ⟨hya, hy⟩
    exact ⟨y, hya, (hrel y y).mpr ⟨hy, rfl⟩⟩

/-- Second-order `CoreZF` replacement implies first-order Replacement. -/
theorem replacementFO_of_coreZF (h : CoreZF S) : ReplacementFO S :=
  fun φ env hfun a => h.replacement (RelOfFormula S φ env) hfun a

/--
Converse direction: first-order Replacement recovers second-order Replacement
only for `FormulaRepresentable` relations.
-/
theorem replacement_of_replacementFO (hrep : ReplacementFO S)
    (φ : S → S → Prop) (hrepr : FormulaRepresentable S φ)
    (hfun : ∀ x y₁ y₂ : S, φ x y₁ → φ x y₂ → y₁ = y₂) (a : S) :
    ∃ b : S, ∀ y : S, y ∈ b ↔ ∃ x ∈ a, φ x y := by
  obtain ⟨ψ, env, hψ⟩ := hrepr
  have hfun' : ∀ x y₁ y₂ : S, RelOfFormula S ψ env x y₁ → RelOfFormula S ψ env x y₂ → y₁ = y₂ :=
    fun x y₁ y₂ h₁ h₂ => hfun x y₁ y₂ ((hψ x y₁).mpr h₁) ((hψ x y₂).mpr h₂)
  obtain ⟨b, hb⟩ := hrep ψ env hfun' a
  refine ⟨b, fun y => (hb y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨x, hxa, hxy⟩; exact ⟨x, hxa, (hψ x y).mp hxy⟩
  · rintro ⟨x, hxa, hxy⟩; exact ⟨x, hxa, (hψ x y).mpr hxy⟩

end Logic
end SetTheory
```

---

## Phase 4: First-Order Theories (`LeanMelearningZfcVsTg/TG/FOTG.lean`)

```lean
import LeanMelearningZfcVsTg.Logic.Replacement
import LeanMelearningZfcVsTg.Formalizations.Signatures
import LeanMelearningZfcVsTg.TG.Core

universe u

open scoped SetTheory

namespace SetTheory
open Logic

/-- First-order `CoreZF`: Replacement is restricted to `{∈, =}`-formulas with parameters. -/
structure CoreZF_FO (S : Type u) [Membership S S] : Prop where
  extensionality : ∀ x y : S, (∀ z : S, z ∈ x ↔ z ∈ y) → x = y
  regularity     : ∀ x : S, (∃ y : S, y ∈ x) → ∃ y ∈ x, ∀ z ∈ x, z ∉ y
  pairing        : ∀ a b : S, ∃ p : S, IsUnorderedPair a b p
  union          : ∀ x : S, ∃ u : S, IsUnion x u
  replacement    : ReplacementFO S

/-- First-order ZFC. -/
structure ZFC_FO (S : Type u) [Membership S S] : Prop extends CoreZF_FO S where
  empty    : ∃ e : S, IsEmpty e
  powerset : ∀ x : S, ∃ p : S, IsPowerset x p
  infinity : ∃ x : S, IsInductive x
  choice   : AxiomOfChoice S

/-- First-order TG (`CoreZF_FO` + `TarskisAxiom`). -/
structure TG_FO (S : Type u) [Membership S S] : Prop extends CoreZF_FO S where
  tarski : TarskisAxiom S

/-- Mizar/Metamath-style FOTG (`CoreZF_FO` + `MizarTarskiA`). -/
def FOTG (S : Type u) [Membership S S] : Prop :=
  CoreZF_FO S ∧ MizarTarskiA S

theorem CoreZF.toCoreZF_FO {S : Type u} [Membership S S] (h : CoreZF S) : CoreZF_FO S where
  extensionality := h.extensionality
  regularity := h.regularity
  pairing := h.pairing
  union := h.union
  replacement := replacementFO_of_coreZF h

theorem ZFC.toZFC_FO {S : Type u} [Membership S S] (h : ZFC S) : ZFC_FO S :=
  { h.toCoreZF.toCoreZF_FO with
    empty := h.empty
    powerset := h.powerset
    infinity := h.infinity
    choice := h.choice }

theorem TG.toTG_FO {S : Type u} [Membership S S] (h : TG S) : TG_FO S :=
  { h.toCoreZF.toCoreZF_FO with tarski := h.tarski }

theorem CoreZF_FO.separation {S : Type u} [Membership S S] (h : CoreZF_FO S) :
    SeparationFO S :=
  separationFO_of_replacementFO h.replacement

theorem CoreZF_FO.empty_of_nonempty {S : Type u} [Membership S S] [Nonempty S]
    (h : CoreZF_FO S) : ∃ e : S, IsEmpty e := by
  obtain ⟨a⟩ := ‹Nonempty S›
  -- `x ≠ x` is always false
  let absurd : Formula := .not (.eq 0 0)
  obtain ⟨e, he⟩ := h.separation absurd (fun _ => a) a
  refine ⟨e, fun y hy => ?_⟩
  have := (he y).mp hy
  simp [absurd] at this

theorem TG_FO_iff_FOTG {S : Type u} [Membership S S] :
    TG_FO S ↔ FOTG S := by
  constructor
  · intro t
    refine ⟨t.toCoreZF_FO, fun N => ?_⟩
    obtain ⟨u, hN, hs, hp, hc⟩ := t.tarski N
    refine ⟨u, hN, hs, fun X hX => ?_, hc⟩
    obtain ⟨p, pp, pu⟩ := hp X hX
    exact ⟨p, pu, fun Y hY => (pp Y).mpr hY⟩
  · rintro ⟨h, m⟩
    refine ⟨h, fun N => ?_⟩
    obtain ⟨u, hN, hs, hp, hc⟩ := m N
    refine ⟨u, hN, hs, fun X hX => ?_, hc⟩
    obtain ⟨Z, Zu, hZ⟩ := hp X hX
    -- `∀ z, z ∈ var 0 → z ∈ var 1`, with `var 1 := X`
    let subsetFormula : Formula := .all 2 (.imp (.mem 2 0) (.mem 2 1))
    obtain ⟨p, hp_spec⟩ := h.separation subsetFormula (fun _ => X) Z
    have hp_sub : ∀ y : S, y ∈ p ↔ Subset y X := by
      intro y
      rw [hp_spec]
      have hsat : Satisfies S (update (fun _ => X) 0 y) subsetFormula ↔ Subset y X := by
        simp [subsetFormula, Subset]
      rw [hsat]
      exact ⟨fun k => k.2, fun k => ⟨hZ y k, k⟩⟩
    exact ⟨p, hp_sub, hs Z Zu p fun y hy => ((hp_spec y).mp hy).1⟩

/--
Under an explicit formula-representability assumption for every relation `φ`,
first-order `TG_FO` recovers second-order `TG`.
(Without second-order Replacement or Choice, `CoreZF_FO` does not derive `AxiomOfChoice`.)
-/
theorem TG.of_TG_FO {S : Type u} [Membership S S] (h : TG_FO S)
    (hrepr : ∀ φ : S → S → Prop, FormulaRepresentable S φ) : TG S :=
  { extensionality := h.extensionality
    regularity := h.regularity
    pairing := h.pairing
    union := h.union
    replacement := fun φ hfun a => replacement_of_replacementFO h.replacement φ (hrepr φ) hfun a
    tarski := h.tarski }

end SetTheory
```

---

## Phase 5: Explicit `V_κ` Subtype `ZFC` Model (`Mathlib/ZFSet.lean`)

The `ZFC` half of the explicit `V_κ` subtype model depends **only** on the `Mathlib` lemmas already used in `Mathlib/ZFSet.lean` (plus `Derived/Lemmas.lean` and `Derived/CoreZF.lean`):

```lean
section SubtypeModels

/-- Subtype `S := {x : ZFSet.{v} // x ∈ U}` with restricted membership. -/
def InUniv (U : ZFSet.{v}) : Type (v + 1) := {x : ZFSet.{v} // x ∈ U}

instance (U : ZFSet.{v}) : Membership (InUniv U) (InUniv U) where
  mem x y := x.1 ∈ y.1

theorem inUniv_coreZF {U : ZFSet.{v}} (hU : IsGrothendieckUniverseHO U) :
    CoreZF (InUniv U) where
  extensionality x y hxy := by
    apply Subtype.ext
    apply ZFSet.ext
    intro z
    constructor
    · intro hzx
      exact (hxy ⟨z, hU.1 x.1 x.2 z hzx⟩).mp hzx
    · intro hzy
      exact (hxy ⟨z, hU.1 y.1 y.2 z hzy⟩).mpr hzy
  regularity x ⟨y, hyx⟩ := by
    obtain ⟨z, hzx, hzmin⟩ := ZFSet.regularity x.1 (fun h => ZFSet.notMem_empty y.1 (h ▸ hyx))
    refine ⟨⟨z, hU.1 x.1 x.2 z hzx⟩, hzx, fun w hwx hwz => ?_⟩
    exact ZFSet.notMem_empty w.1 (hzmin ▸ ZFSet.mem_inter.mpr ⟨hwx, hwz⟩)
  pairing a b := by
    have he : IsEmpty (∅ : ZFSet.{v}) := ZFSet.notMem_empty
    have heU : (∅ : ZFSet.{v}) ∈ U := empty_mem_of_inhabited_grothendieck he ⟨a.1, a.2⟩ hU
    obtain ⟨p, hp, hpU⟩ := zfClosed_upair_mem (fun _ _ k => ZFSet.ext k) he heU hU.2 a.2 b.2
    exact ⟨⟨p, hpU⟩, fun z => hp z.1⟩
  union x := by
    obtain ⟨u, hu, huU⟩ := hU.2.1 x.1 x.2
    refine ⟨⟨u, huU⟩, fun z => (hu z.1).trans ⟨?_, ?_⟩⟩
    · rintro ⟨y, hyx, hzy⟩
      exact ⟨⟨y, hU.1 x.1 x.2 y hyx⟩, hyx, hzy⟩
    · rintro ⟨y, hyx, hzy⟩
      exact ⟨y.1, hyx, hzy⟩
  replacement φ hfun a := by
    classical
    let F : ZFSet.{v} → ZFSet.{v} := fun x =>
      if hx : ∃ h : x ∈ U, ∃ y : InUniv U, φ ⟨x, h⟩ y then
        (Classical.choose hx.2).1
      else ∅
    have he : IsEmpty (∅ : ZFSet.{v}) := ZFSet.notMem_empty
    have heU : (∅ : ZFSet.{v}) ∈ U := empty_mem_of_inhabited_grothendieck he ⟨a.1, a.2⟩ hU
    have hFU : ∀ x ∈ a.1, F x ∈ U := by
      intro x hx
      by_cases k : ∃ h : x ∈ U, ∃ y : InUniv U, φ ⟨x, h⟩ y
      · simp only [F, dif_pos k]
        exact (Classical.choose k.2).2
      · simp only [F, dif_neg k]
        exact heU
    -- Separate the domain `d = {x ∈ a | ∃ y, φ x y}` inside `U` via `Powerset` + `IsTransSet`:
    obtain ⟨P, hP, hPU⟩ := hU.2.2.1 a.1 a.2
    let d : ZFSet.{v} := ZFSet.sep (fun x => ∃ h : x ∈ U, ∃ y : InUniv U, φ ⟨x, h⟩ y) a.1
    have hdU : d ∈ U := hU.1 P hPU d ((hP d).mpr fun z hz => (ZFSet.mem_sep.mp hz).1)
    have hdFU : ∀ x ∈ d, F x ∈ U := fun x hx => hFU x (ZFSet.mem_sep.mp hx).1
    obtain ⟨b, hb, hbU⟩ := hU.2.2.2 d hdU F hdFU
    refine ⟨⟨b, hbU⟩, fun y => (hb y.1).trans ⟨?_, ?_⟩⟩
    · rintro ⟨x, hxd, hy⟩
      obtain ⟨hxa, k⟩ := ZFSet.mem_sep.mp hxd
      simp only [F, dif_pos k] at hy
      have hy' : y = Classical.choose k.2 := Subtype.ext hy
      rw [hy']
      exact ⟨⟨x, hU.1 a.1 a.2 x hxa⟩, hxa, Classical.choose_spec k.2⟩
    · rintro ⟨x, hxa, hxy⟩
      have k : ∃ h : x.1 ∈ U, ∃ y : InUniv U, φ ⟨x.1, h⟩ y := ⟨x.2, y, hxy⟩
      refine ⟨x.1, ZFSet.mem_sep.mpr ⟨hxa, k⟩, ?_⟩
      simp only [F, dif_pos k]
      have eqy := hfun ⟨x.1, x.2⟩ y (Classical.choose k.2) hxy (Classical.choose_spec k.2)
      exact congrArg Subtype.val eqy

theorem inUniv_ZFC {U : ZFSet.{v}} (hU : IsGrothendieckUniverseHO U) (hω : ZFSet.omega ∈ U) :
    ZFC (InUniv U) :=
  letI : Nonempty (InUniv U) := ⟨⟨ZFSet.omega, hω⟩⟩
  { inUniv_coreZF hU with
    empty := (inUniv_coreZF hU).empty_of_nonempty
    powerset := fun x => by
      obtain ⟨p, hp, hpU⟩ := hU.2.2.1 x.1 x.2
      refine ⟨⟨p, hpU⟩, fun y => (hp y.1).trans ⟨fun h z hz => h z.1 hz, fun h z hz => ?_⟩⟩
      exact h ⟨z, hU.1 y.1 y.2 z hz⟩ hz
    infinity := by
      refine ⟨⟨ZFSet.omega, hω⟩, ⟨⟨∅, empty_mem_of_inhabited_grothendieck ZFSet.notMem_empty ⟨ZFSet.omega, hω⟩ hU⟩, ZFSet.notMem_empty, ZFSet.omega_zero⟩, ?_⟩
      intro y hy
      refine ⟨⟨insert y.1 y.1, ?_⟩, fun z => ?_, ZFSet.omega_succ hy⟩
      · exact hU.1 ZFSet.omega hω _ (ZFSet.omega_succ hy)
      · rw [show (z ∈ (⟨insert y.1 y.1, _⟩ : InUniv U)) ↔ z.1 ∈ insert y.1 y.1 from Iff.rfl]
        rw [ZFSet.mem_insert_iff, or_comm]
        rfl
    choice := (inUniv_coreZF hU).choice }

theorem vonNeumann_inaccessible_ZFC {κ : Cardinal.{v}} (hκ : κ.IsInaccessible) :
    ZFC (InUniv (ZFSet.vonNeumann κ.ord)) := by
  refine inUniv_ZFC (vonNeumann_universe hκ) ?_
  rw [ZFSet.mem_vonNeumann]
  -- `ZFSet.rank ZFSet.omega = Ordinal.omega0 < κ.ord`
  have hlt : Ordinal.omega0 < κ.ord := by
    rw [← Cardinal.ord_aleph0]
    exact Cardinal.ord_strictMono hκ.aleph0_lt
  simpa [ZFSet.rank_omega] using hlt

end SubtypeModels
```

### Gaps left to verify locally with `lake build` for Phase 5
Because I cannot invoke `lake build` or inspect Mathlib v4.38.0-rc2 files directly here, the remaining two pieces of Phase 5 need local compilation checks against Mathlib's exact lemma names:
1. **Converse rank / `¬ TG` step:** Verify the exact field names on `Cardinal.IsInaccessible` and `ZFSet.rank_omega` / `ZFSet.card_powerset` / `Ordinal.ord_strictMono` in Mathlib `v4.38.0-rc2` to finish:
   - `¬ TG (InUniv (ZFSet.vonNeumann κ₀.ord))` when `κ₀` is the least inaccessible cardinal (or the whole-`ZFSet` theorem `TG ZFSet.{v} → ∀ c, ∃ κ > c, κ.IsInaccessible`), and
   - `ConLecheOmegaChain (InUniv (ZFSet.vonNeumann κ.ord)) ∧ ¬ TG (InUniv (ZFSet.vonNeumann κ.ord))` when `κ` is the least inaccessible above an `ω`-chain of inaccessibles.
2. **FO extensions in `Mathlib/ZFSet.lean`:** Instantiate `zfset_ZFC_FO`, `zfset_TG_FO`, and `inUniv_ZFC_FO` from `ZFC.toZFC_FO` and `TG.toTG_FO` once `Logic/` and `TG/FOTG.lean` are added.
