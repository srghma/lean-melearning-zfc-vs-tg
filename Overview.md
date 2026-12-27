## 2. Which Ones Are Equal vs. Related

### A. Mutually Equivalent (Equal Strength, given `Nonempty S`)
All 9 formalizations in the green cluster are **inter-provable** (under 2nd-order Replacement):
1. `TG S` (`CoreZF + TarskisAxiom`)
2. `CoreZF S ∧ MizarTarskiA S` *(proved: `TG_iff_mizar`)*
3. `CoreZF S ∧ MetamathGroth S` *(proved via `metamath_iff_mizar`)*
4. `CoreZF S ∧ ∀ N, ∃ U ∋ N, IsGrothendieckUniverseHO U` *(proved: `TG_iff_universes`)*
5. `EgalHOTG S` *(proved: `TG_iff_egal`, with `Empty` providing `Nonempty S`)*
6. `CoqVerimathTG S` *(translations `toEgal`/`toCoq` proved; `TG_iff_coq` is a 2-line Phase 2 wrapper)*
7. `CoreZF S ∧ EgalTarskiA_HO S` *(Egal→TarskiA proved; direct converse via `CoreZF.equip_iff_equipHO` in Phase 2)*
8. `CoreZF S ∧ ∀ A, ∃ U, IsMizarGrothendieckOf A U` *(HO→FO proved; FO→HO via `CoreZF.zfClosed_FO_to_HO` in Phase 2)*
9. `CoreZF S ∧ ∀ s, ∃ U ∋ s, IsTarskiUniverseTypeEquiv U` *(via `TypeBijection` in Phase 2)*

*(Note on **internal closure predicates**: `IsZFClosedHO U` and `IsZFClosedFO U` are equivalent inside `CoreZF` via `CoreZF.zfClosed_HO_to_FO` and `CoreZF.zfClosed_FO_to_HO`, and `X ≈' Y ↔ EquinumerousHO X Y ↔ Nonempty (TypeBijection ...)`.)*

### B. Related but Not Equal (Strict Hierarchy or Missing Axiom)
- **`FelixHOTG S` vs `EgalHOTG S`:** `EgalHOTG → FelixHOTG` is unconditional (`EgalHOTG.toFelix`), whereas `FelixHOTG → EgalHOTG` currently requires an external `InInduction S` hypothesis because `FelixHOTG` omits Regularity / `∈`-induction.
- **`TG S` > `ConLecheOmegaChain S` > `ZFC S` > `CoreZF S`:**
  - `TG` proves `ConLecheOmegaChain` (`TG.toConLeche`) and `ZFC` (`TG.toZFC`).
  - `ConLecheOmegaChain` proves `ZFC` (Phase 2 `toZFC`), using `univChain 0` for `Nonempty` and `univChain 1` for Infinity.
  - `TG` is strictly stronger than `ConLecheOmegaChain` (`ZFC + ω` inaccessibles), which is strictly stronger than `ZFC` (Phase 5 countermodels via `V_κ`).
  - Because `CoreZF` currently uses 2nd-order Replacement, `CoreZF` **already proves** `AxiomOfChoice` (`CoreZF.choice`), `Separation` (`CoreZF.sep_ex`), and `Empty` (if `Nonempty S`).
- **2nd-order (`TG`, `ZFC`, `CoreZF`) vs. 1st-order (`TG_FO`, `ZFC_FO`, `CoreZF_FO`):**
  - 2nd-order implies 1st-order immediately (`replacementFO_of_coreZF`), while the converse holds **only** under an explicit `FormulaRepresentable` assumption.
  - In `CoreZF_FO`, `AxiomOfChoice` is **not** derivable, matching textbook first-order ZF/ZFC/Mizar/Metamath.

---

## 3. Idea Behind Each Structure & Helper

### Base & Axiom Structures (`Basic/`)
| Structure / Predicate | Core Idea |
|---|---|
| **`CoreZF S`** | Shared ZF base: Extensionality, Regularity, Pairing, Union, and **2nd-order** Replacement (`φ : S → S → Prop`). |
| **`ZFC S`** | `CoreZF S` + Empty Set + Powerset + Infinity (`IsInductive`) + `AxiomOfChoice S`. |
| **`TG S`** | `CoreZF S` + `TarskisAxiom S` (every `s` lies in a universe `u` closed under subsets, powersets `𝒫(x) ∈ u`, and `< \|u\|` subsets). Infinity, Powerset, Empty, and Choice are all theorems. |
| **`InInduction S`** | `∈`-induction principle (used by Egal/Coq instead of Regularity; `regularity_of_InInd` proves the forward implication). |
| **`IsZFClosedHO` / `IsGrothendieckUniverseHO`** | Egal-style universe: transitive set closed under `Union`, `Power`, and **higher-order** `Repl` (`F : S → S`). |
| **`IsZFClosedFO` / `IsGrothendieckUniverseFO`** | Mizar-style universe: transitive set closed under `Power` and **first-order** `FamUnion` (`IsFamUnionClosedFO`, indexed by a set of Kuratowski pairs `f`). |

### External Proof-Assistant Formalizations (`Formalizations/Signatures.lean`)
| Structure / Predicate | Source System & Core Idea |
|---|---|
| **`MizarTarskiA`** / **`IsMizarGrothendieckOf`** | Mizar (`TARSKI_A:1` & §6): Tarski axiom asks for *some* `Z ∈ M` containing all subsets of `X` (avoiding `IsPowerset` in the axiom); Mizar's universe mode uses `IsGrothendieckUniverseFO`. |
| **`MetamathGroth`** | Metamath (`set.mm` `ax-groth`): logically identical to `MizarTarskiA`, grouping subset-closure and bounding `Z ∈ y` inside `∀ z ∈ y`. |
| **`EgalHOTG`** / **`EgalTarskiA_HO`** | Egal (`theoremprover-museum/egal`, Brown & Pąk): replaces Tarski's cardinality clause with a **least** Grothendieck universe operator `UnivOf : S → S`, uses `InInduction` and Hilbert choice `Eps`, and proves `EgalTarskiA_HO` via Zermelo well-ordering + rank levels `R x` (Theorem 5.5). |
| **`CoqVerimathTG`** | Coq `verimath/set` (`TG0.v`): direct Coq port of `EgalHOTG` (`GU` = `UnivOf`), adds primitive `UPair` and drops `Eps`. |
| **`FelixHOTG`** | Felix (`felixprover/felix`): HOTG with `UnivOf` and `Sep`, but keeps ordered pairs **opaque** (`pair`, `fst`, `snd`) instead of Kuratowski pairs, exposes set-level `choice`, and omits `InInduction`/Regularity. |
| **`ConLecheOmegaChain`** | Lean `leanprover/con-leche`: `CoreZF` + `powerset` + an explicit `Nat`-indexed chain `univChain n ∈ univChain (n+1)` of `IsGrothendieckUniverseHO` sets—calibrated to Lean's own consistency strength (`ω` inaccessibles). |
| **`TypeBijection`** / **`IsTarskiUniverseTypeEquiv`** | `zariuq/MeTTapedia`: local Tarski universe predicate using Lean type-level equivalence (`{x // x ∈ a} ≃ {x // x ∈ U}`) instead of set-of-pairs `Equinumerous`. |

### Concrete Models & Planned First-Order Layer
| Structure / Predicate | Core Idea |
|---|---|
| **`ZFSet.{v}`** (`Mathlib/ZFSet.lean`) | Concrete `PSet`-quotient model: unconditionally satisfies `ZFC`, has a universe containing `ω` in `ZFSet.{v+1}`, and satisfies `TG` given unboundedly many inaccessible cardinals. |
| **`InUniv U`** (`Mathlib/ZFSet.lean`, Phase 5) | Subtype `{x : ZFSet.{v} // x ∈ U}` with restricted `∈`—used to build explicit countermodels `V_{κ₀}` (`ZFC ∧ ¬ TG`) and `V_κ` (`ConLecheOmegaChain ∧ ¬ TG`). |
| **`Formula` / `Satisfies` / `ReplacementFO`** (`Logic/`, Phase 3) | Deep-embedded `{∈, =}` first-order syntax, Tarski satisfaction with `env : Nat → S`, and formula-restricted Replacement (`SeparationFO` derived from `ReplacementFO`). |
| **`CoreZF_FO` / `ZFC_FO` / `TG_FO` / `FOTG`** (`TG/FOTG.lean`, Phase 4) | First-order counterparts of `CoreZF`, `ZFC`, `TG`, and Mizar's FOTG, separating genuine first-order provability from ambient Lean higher-order Replacement. |

---

## 4. What Should Be Implemented & What Is Already in the Plan

Every remaining item is already captured in the merged 5-phase plan:

| Target / Gap | Why It Matters | Where in Merged Plan |
|---|---|---|
| **1. `AxiomCheck.lean` + `check_axioms.sh`, `sep_ex` wrapper, header/import cleanups** | Locks in no-`sorryAx` regressions and finishes the module refactor cleanly | **Phase 1** |
| **2. `ConLecheOmegaChain.toZFC`** | Closes the missing link `ConLecheOmegaChain → ZFC` (`univChain 1` inductive is already proved) | **Phase 2.2** |
| **3. `IsGrothendieckUniverseFO` / `IsMizarGrothendieckOf` bridges (`zfClosed_FO_to_HO`)** | Connects Mizar's FO Grothendieck universes (currently unused declarations) bidirectionally to `TG` | **Phase 2.4** |
| **4. `TypeBijection` / `IsTarskiUniverseTypeEquiv` bridges** | Connects MeTTapedia's formalization (currently unused declarations) bidirectionally to `TG` | **Phase 2.5** |
| **5. `TG.inInduction` / `CoreZF.inInduction_of_transClosure`, `TG_iff_coq`, `MizarTarskiA ↔ EgalTarskiA_HO`, `FelixHOTG` without `InInduction`** | Finishes the remaining 2nd-order equivalences and documents Felix's missing Foundation axiom | **Phase 2.1, 2.3, 2.6** |
| **6. `Logic/{Syntax,Satisfaction,Replacement}.lean`** | Removes the 2nd-order Replacement loophole (`CoreZF ⊢ AC`) by defining `{∈, =}`-formulas and `ReplacementFO` | **Phase 3** |
| **7. `TG/FOTG.lean` (`CoreZF_FO`, `ZFC_FO`, `TG_FO ↔ FOTG`)** | Gives the faithful first-order formalization matching Mizar & Metamath (`FormulaRepresentable` gated explicitly) | **Phase 4** |
| **8. `InUniv (ZFSet.vonNeumann κ.ord)` strictness theorems (`ZFC ⊬ TG`, `ConLecheOmegaChain ⊬ TG`)** | Proves `TG` is strictly stronger than both `ZFC` and `ConLecheOmegaChain` inside `Mathlib/ZFSet.lean` | **Phase 5** |
