### Minor observations / cleanup nits
1. **Leftover copy-paste comments:**
   - `Derived/CoreZF.lean` still has `/-! Additions: paste after your definitions (which must use \`S : Type u\`). -/`.
   - `Mathlib/ZFSet.lean` still has `-- Replace \`SetTheory\` below with the module name of your own file.`.
2. **Section header placement:**
   - `TG/Universes.lean` ends with `/-! ### TG ⇒ Egal HOTG (least universes) and ⇒ the ω-chain -/` right above `exists_least_universe`, while `toEgal` and `toConLeche` were split into `TG/Formalizers.lean`.
   - `Egal/WellOrdering.lean` carries the header `/-! ### Egal HOTG ⇒ Tarski's Axiom A, and the equivalence of the formalizations -/`, which originally introduced the whole equivalence file.
3. **Umbrella module (`LeanMelearningZfcVsTg.lean`):**
   - It only imports `Basic.Examples` and `Mathlib.ZFSet`. All other 17 modules are currently pulled in transitively via `Mathlib.ZFSet` → `TG.Grothendieck` → `Egal.Conversions`, so everything gets built by `defaultTargets`, though listing the top-level modules (`Formalizations.Bridges`, `Egal.Conversions`, `TG.Formalizers`, `Derived.Lemmas`, etc.) explicitly in `LeanMelearningZfcVsTg.lean` would make the root file less fragile.
4. **Implicit `[Nonempty S]` on `TG.pow` / `TG.mem_pow`:**
   - Because `TG/Core.lean` puts `variable (t : TG S) [Nonempty S]` at the top of `namespace TG` (matching `SetTheoryAdditions.lean`), `TG.pow` and `TG.mem_pow` pick up `[Nonempty S]` even though `TG.powerset` in `Basic/Axioms.lean` does not need it. Every current caller already has `[Nonempty S]`, so nothing breaks, but `pow` and `mem_pow` can omit `[Nonempty S]` if you ever call them without it.

---

## 2. Plan: What Else Is Needed to Prove

### Milestone 1: Close the remaining bridges between the 6 formalizations
1. **`ConLecheOmegaChain` → `ZFC` (`Formalizations/Bridges.lean` or `TG/Formalizers.lean`):**
   - `ConLecheOmegaChain.univChain_one_isInductive` is already proved; `h.univChain 0` already witnesses `Nonempty S`, so you can construct `ConLecheOmegaChain.toZFC : ZFC S` using `empty_of_nonempty`, `h.powerset`, `univChain_one_isInductive`, and `CoreZF.choice`.
2. **Mizar's first-order Grothendieck universes (`Egal/Core.lean` or `TG/Grothendieck.lean`):**
   - You have `EgalHOTG.zfClosed_HO_to_FO` (`IsZFClosedHO U → IsZFClosedFO U`).
   - Prove the converse under `CoreZF S` (or `EgalHOTG S`): `IsZFClosedFO U → IsZFClosedHO U` (binary/unary union comes from `FamUnion` of the identity graph on `X`; replacement image `{F x | x ∈ X}` comes from building the set-graph `{(x, {F x}) | x ∈ X}` via `CoreZF.replacement` and applying `IsFamUnionClosedFO`).
   - Deduce `TG S ↔ CoreZF S ∧ ∀ A : S, ∃ U : S, IsMizarGrothendieckOf A U`.
3. **MeTTapedia's `IsTarskiUniverseTypeEquiv` (`Formalizations/Signatures.lean` / `Bridges.lean`):**
   - Currently `IsTarskiUniverseTypeEquiv` has no theorems attached.
   - Prove `IsTarskiUniverseTypeEquiv U` is equivalent to `TarskisAxiom`-style local closure (relating `Nonempty (TypeBijection {x // x ∈ a} {x // x ∈ U})` to `EquinumerousHO a U` and `a ≈' U`, and `subsets_bounded` + `subset_mem` to `Power_closed`).
   - Deduce `TG S ↔ CoreZF S ∧ ∀ s : S, ∃ U : S, s ∈ U ∧ IsTarskiUniverseTypeEquiv U` (under `[Nonempty S]`).
4. **`FelixHOTG` & `CoqVerimathTG` round-trips (`Egal/Conversions.lean`):**
   - Add direct `CoqVerimathTG S ↔ Nonempty S ∧ TG S` (composing through `EgalHOTG`).
   - Investigate `FelixHOTG.toEgal`: right now it takes `InInduction S` as an external argument. Either prove/document that `FelixHOTG` without `in_ind` is strictly weaker (cannot prove `not_self_mem` / `regularity` by constructing a non-well-founded `ZFSet` variant or Quine-atom model), or add an `InInduction` variant if comparing full Egal/Felix.

### Milestone 2: Strictness / separation theorems (using subtype models of `ZFSet`)
For any transitive `U : ZFSet.{v}`, the subtype `S := {x : ZFSet.{v} // x ∈ U}` with `x ∈ y ↔ x.1 ∈ y.1` gives a concrete `[Membership S S]` carrier. Using that pattern:
1. **`ZFC` does not imply `TG` (`Mathlib/ZFSet.lean`):**
   - Assume an inaccessible `κ : Cardinal.{v}` exists, let `κ₀` be the **least** inaccessible cardinal, and take `S := {x : ZFSet.{v} // x ∈ ZFSet.vonNeumann κ₀.ord}`.
   - Prove `ZFC S` (since `vonNeumann κ₀.ord` is a Grothendieck universe containing `ω`), and prove `¬ TG S` (any Tarski universe `u ∈ S` containing `ω` would induce an inaccessible cardinal `< κ₀`, contradicting minimality of `κ₀`).
2. **`ConLecheOmegaChain` does not imply `TG` (`Mathlib/ZFSet.lean`):**
   - Assuming an `ω`-chain of inaccessibles `κ₀ < κ₁ < ...` with a next inaccessible `κ` above `⨆ n, κₙ`, take `S := {x : ZFSet.{v} // x ∈ ZFSet.vonNeumann κ.ord}`.
   - Prove `ConLecheOmegaChain S` (using `univChain n = V_{κₙ}`), and prove `¬ TG S` (no universe inside `V_κ` can contain `V_{⨆ n, κₙ}`, because the only inaccessibles `< κ` are the `κₙ`).

### Milestone 3: First-order `CoreZF_FO`, `ZFC_FO`, and `TG_FO`
Right now `CoreZF.replacement` is second-order (quantifying over all Lean relations `φ : S → S → Prop`), which makes `AxiomOfChoice` a theorem of `CoreZF` (`CoreZF.choice`) and gives `EgalHOTG.equip_iff_equipHO` and `TG_iff_universes` via ambient `Classical.epsilon`. To model true first-order ZFC/TG (as in Mizar and Metamath):
1. Define a first-order `{∈}`-formula AST `Formula : Type` (variables, `=`, `∈`, `¬`, `∧`, `∃`) and Tarski satisfaction `Satisfies (S : Type u) [Membership S S] (env : Nat → S) : Formula → Prop`.
2. Define `CoreZF_FO`, `ZFC_FO`, and `TG_FO` where Replacement is restricted to `φ` definable by a `Formula` with parameters in `S`.
3. Prove the embeddings `CoreZF S → CoreZF_FO S`, `ZFC S → ZFC_FO S`, `TG S → TG_FO S`, and note/separate where second-order Replacement was needed (e.g., `CoreZF_FO` no longer proves `AxiomOfChoice` or `TG_iff_universes` without global choice).
