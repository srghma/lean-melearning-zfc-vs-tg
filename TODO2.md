## Recommended formalization order

### 1. Add a regression harness and small cleanup first

These are relatively quick, high-value tasks:

- Add a permanent CI/script check for `#print axioms` on the major theorems, failing on `sorryAx`. The current checks were ad hoc.
- In `Derived/Lemmas.lean`, keep both `CoreZF.separation` and `CoreZF.sep_ex`, but make `separation` a thin wrapper around the stronger `sep_ex` from `Derived/CoreZF.lean`. Preserve both APIs and comments.
- Prove the missing converse of `regularity_of_InInd`:
  ```lean
  CoreZF S → InInduction S
  ```
  Currently only `InInduction S → Regularity` is a standalone theorem; the converse is embedded in `TG.toEgal`.
- Add direct bridges for currently unused declarations:
  - `IsGrothendieckUniverseFO` in `Basic/Closure.lean`
  - `IsMizarGrothendieckOf`, `TypeBijection`, and `IsTarskiUniverseTypeEquiv` in `Formalizations/Signatures.lean`

### 2. Formalize first-order logic in a new `Logic/` directory

Suggested split:

```text
Logic/
  Syntax.lean        — variables, terms, formulas, free variables, substitution
  Satisfaction.lean  — assignments and satisfaction for ∈ and =
  Replacement.lean   — formula functionality, images, and Replacement schema
```

Use named variables or de Bruijn variables consistently, and include parameters through assignments. Prove basic satisfaction lemmas for equality, membership, connectives, and quantifiers before defining Replacement.

**Important dependency direction:** the existing relation-based `CoreZF.replacement` implies formula Replacement by turning satisfaction into a relation. The converse is not generally valid: it requires every ambient relation `φ : S → S → Prop` to be representable by a formula. That representability assumption must be stated explicitly rather than hidden.

### 3. Add FOTG and prove the FO/HO bridges

Create `TG/FOTG.lean` containing:

- First-order Tarski/Grothendieck axioms.
- A first-order Replacement schema with parameters.
- A first-order TG/FOTG structure.
- The appropriate implications between the current `TG`, `MizarTarskiA`, and the new FOTG formulation.

Then prove:

- `TG.exists_universe` gives an `IsGrothendieckUniverseFO` universe, using extensionality and classical choice as needed.
- General HO-to-FO closure under appropriate extensionality assumptions.
- FO-to-HO closure only with explicit function-representability or ambient-choice hypotheses. The current `EgalHOTG.zfClosed_HO_to_FO` is only one direction.
- Direct connections between `TypeBijection`/`IsTarskiUniverseTypeEquiv` and set-level `Equinumerous`.
- Direct `MizarTarskiA ↔ EgalTarskiA_HO` results where the current development only has indirect equivalences.

### 4. Prove strictness with an explicit model

The current conditional `zfset_TG` does not itself prove `ZFC ⊬ TG`. Choose one of these routes:

**Whole-`ZFSet` route:**

1. Prove a converse rank characterization for `ZFSet.vonNeumann`.
2. Derive the target:
   ```lean
   TG ZFSet.{v} → ∀ c, ∃ κ > c, κ.IsInaccessible
   ```
3. Under a bounded-inaccessibles hypothesis, combine `zfset_ZFC` with the resulting `¬ TG ZFSet` to obtain a strictness witness.

**Alternative `V_κ` route:**

Assume an inaccessible `κ`, construct the restricted membership structure on `ZFSet.vonNeumann κ.ord`, prove its `ZFC` instance, and refute TG inside it. This is more work but gives an explicit model.

Any inaccessible-cardinal or boundedness hypothesis should remain visible in the theorem statement.

An optional deeper result is `TG ⊢ Con(ZFC)` using a set model inside a Grothendieck universe, followed by a Gödel-II argument. That is a separate metamathematical route, not a substitute for the explicit model construction.

### 5. Extend the Mathlib model and lock in regressions

After the logic layer exists:

- Extend `Mathlib/ZFSet.lean` with FO universe and FOTG results.
- Add permanent axiom checks for `zfset_ZFC`, `zfset_TG`, `TG_iff_universes`, `TG.toZFC`, and the new strictness theorems.
- Keep all existing declarations and comments; add new modules rather than rewriting the current proof development.

**Suggested next concrete step:** implement `Logic/Syntax.lean` and `Logic/Satisfaction.lean` with basic satisfaction lemmas, while doing the small `sep_ex` cleanup and permanent axiom-check harness in parallel.
