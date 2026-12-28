# Comparing `Cardinal`, `Ordinal`, and `Real` Representations

## 0. Big-Picture Ceiling Table

| Family | Representation | Type / Universe | Computable (`#eval`)? | Ceiling (what it can reach) | First thing it **cannot** represent |
|---|---|---|---|---|---|
| **Cardinal** | `Cardinals/FiniteCardinality` (`HasCard α n`) | `Nat` | ✅ Yes | all finite cardinals $0, 1, 2, \dots$ | $\aleph_0$ (`ℕ`) |
| **Cardinal** | `Cardinals/MiniMathlib` (Mathlib `Cardinal.{u}`) | `Type (u + 1)` | ❌ No | all cardinalities of types in `Type u` | `#Type u` (strictly in `Cardinal.{u+1}`), Grothendieck / proper-class cardinals |
| **Cardinal** | `Cardinals/LargeCardinals` (`IsOrd`, `HasReinhardt`, `IsBerkeley`) | `Prop` over `SetModel` | ❌ No | states consistency frontiers (Reinhardt, Berkeley) | not a number type; Reinhardt contradicts ZFC, Berkeley is reported to contradict ZF |
| **Ordinal** | `Ordinals/Cantor` (`CNF`) | `Type` | ✅ Yes | all ordinals $< \varepsilon_0$ | $\varepsilon_0$ (fixed point of $\alpha \mapsto \omega^\alpha$) |
| **Ordinal** | `Ordinals/VeblenOrdinal` (`Veblen`, binary $\varphi$) | `Type` | ✅ Yes | all ordinals $< \Gamma_0$ | $\Gamma_0$ (least $\gamma$ with $\varphi(\gamma, 0) = \gamma$) |
| **Ordinal** | `Ordinals/BuchholzOrdinal` (`BTerm`, $\psi_a$) | `Type` | ✅ Yes | all countable notations $< \psi_0(\Omega_\omega)$ (plus formal $\Omega_1, \Omega_2, \dots$) | $\psi_0(\Omega_\omega)$ (and actual uncountable sets — $\Omega_n$ are formal symbols) |
| **Ordinal** | `Ordinals/BMSOrdinal` (1-row PrSS `expand1Row`) | `Type` | ✅ Yes | 1-row PrSS: $< \varepsilon_0$ | $\varepsilon_0$ (1-row only; multi-row BMS syntax goes far past $\psi_0(\Omega_\omega)$, well into $Z_2$, once multi-row expansion is added) |
| **Ordinal** | `Ordinals/BrouwerOrdinal` (`BOrd`, `Nat → BOrd`) | `Type` | ⚠️ Constructive (not decidable `<`) | all countable ordinals $< \omega_1$ (computable ones: $< \omega_1^{\mathrm{CK}}$) | $\omega_1$ (uncountable ordinal; branching is fixed to `Nat`) |
| **Ordinal** | `Ordinals/Inductive` (`POrd` / `Ordinal`) | `Type (u + 1)` | ❌ No | all ordinals in `Type u` (same as Mathlib `Ordinal.{u}`) | `Ordinal.{u}` itself (lives in `Type (u + 1)`) |
| **Ordinal** | `Ordinals/MiniMathlib` (Mathlib `Ordinal.{u}`) | `Type (u + 1)` | ❌ No | all well-orders in `Type u` | `Ordinal.{u}` itself, non-well-founded orders (like $\mathbb{Z}, \mathbb{Q}, \mathbb{R}$) |
| **Real** | `Reals/MiniMathlib` (Mathlib `Real`) | `Type` | ❌ No | complete Archimedean ordered field $\mathbb{R}$ | infinitesimals / $\omega$ (hyperreals/surreals), complex $i$ |
| **Real** | `Reals/Dedekind` (classical 1-sided cut) | `Type` | ❌ No | complete Archimedean ordered field $\mathbb{R}$ (same as Mathlib `ℝ` classically) | constructive apartness/locatedness (without `LEM`), infinitesimals, $i$ |
| **Real** | `Reals/Computable` (Bishop regular Cauchy) | `Type` | ✅ Yes (given computable `approx`) | all computable reals (rationals, $\sqrt{2}, e, \pi, \dots$) | *uncomputable* reals (e.g. Chaitin's $\Omega$, halting indicator) as computable terms; decidable `=` / `<` |
| **Real** | `Reals/LPOReal` (Bishop regular + `LPO`) | `Type` | ❌ No (`LPO` is non-constructive) | same $\mathbb{R}$ as Bishop + decidable sign / zero test | full `LEM` statements unrelated to $\Sigma^0_1$ (still weaker than classical logic) |
| **Real** | `Reals/EudoxusReal` (`ℤ → ℤ` almost-hom) | `Type` | ⚠️ Pre-reals computable; `EReal` is `Quotient` | complete Archimedean ordered field $\mathbb{R}$ (no `ℚ` needed!) | infinitesimals, decidable `=`, $i$ |
| **Real** | `Reals/BinNatReal` (`PosBin → PosFrac → HReal → SignedReal`) | `Type` | ❌ No (`HReal` cuts) | complete Archimedean ordered field $\mathbb{R}$ (once `HReal.add` + quotient completed) | infinitesimals, $i$; note `HReal` alone cannot represent negative reals (`-1`) |
| **Real** | `Reals/SignedDigitReal` (`Nat → {-1, 0, +1}`) | `Type` | ✅ Yes | **only $[-1, 1]$** (without a scaling exponent / integer part!) | **any real with $|x| > 1$** (e.g. $2, \pi, \sqrt{2}$), unique normal forms (`0.1000… = 0.0111…`) |
| **Real** | `Reals/RealClosedField` (`RCF` typeclass) | `class` | — | **any** real closed field: $\mathbb{R}_{\mathrm{alg}}, \mathbb{R}, {}^*\mathbb{R}, \mathrm{No}$ | NOT unique! Does *not* force completeness or Archimedean property |
| **Both** | `Surreal` (`PGame`, `IsNumeric`) | `Type (u + 1)` | ❌ No (`PGame.rec` is `noncomputable`) | **ALL ordinals in `Type u` + ALL reals + infinitesimals $\varepsilon$ + $\omega/2, \sqrt{\omega}, \dots$** | non-numeric games (like $* = \{0 \mid 0\}$, $\uparrow = \{0 \mid *\}$), proper-class `No` |

---

## 1. Ordinals: Representability Matrix

| Concrete Ordinal | `Cantor` (`< ε₀`) | `Veblen` (`< Γ₀`) | `Buchholz` (`< ψ₀(Ω_ω)`) | `BMS` 1-row / multi-row | `Brouwer` (`Nat → BOrd`) | `Inductive` / `MiniMathlib` | `Surreal` (`PGame`) | `Cardinal` |
|---|---|---|---|---|---|---|---|---|
| `0` | ✅ `.zero` | ✅ `.zero` | ✅ `.zero` | ✅ `[]` | ✅ `zero` | ✅ `zero` | ✅ `{ \| }` | ✅ `0` |
| `1`, `2`, `n` | ✅ `ofNat n` | ✅ `ofNat n` | ✅ `psi 0 0` repeated | ✅ `[[0], …]` | ✅ `ofNat n` | ✅ `ofNat n` (`Inductive` only) | ✅ `ofNat n` | ✅ `n` |
| `ω` | ✅ `omega0` | ✅ `φ(0, 1)` | ✅ `ψ₀(ψ₀(0))` | ✅ `[[0], [1]]` | ✅ `lim ofNat` | ✅ `omega0` | ✅ `{0, 1, 2, … \| }` | ⚠️ collapses to `ℵ₀` |
| `1 + ω` vs `ω` | ✅ **equal** (`= ω`) | ✅ **equal** (`= ω`) | ✅ **equal** (`= ω`) | ✅ equal | ✅ equiv (different trees!) | ✅ **equal** (`one_add_omega0`) | ✅ equiv | ⚠️ `1 + ℵ₀ = ℵ₀` |
| `ω + 1` | ✅ distinct from `ω` | ✅ distinct | ✅ distinct | ✅ `[[0],[1],[0]]` | ✅ distinct | ✅ distinct | ✅ `{ω \| }` | ❌ collapses to `ℵ₀` |
| `ω · 2` | ✅ `oadd 1 2 0` | ✅ `vadd 0 1 2 0` | ✅ `ψ₀(1) + ψ₀(1)` | ✅ `[[0],[1],[0],[1]]` | ✅ `add ω ω` | ✅ `add ω ω` | ✅ `{ω+n \| }` | ❌ collapses to `ℵ₀` |
| `ω²` | ✅ `oadd 2 1 0` | ✅ `φ(0, 2)` | ✅ `ψ₀(1+1)` | ✅ `[[0],[1],[1]]` | ✅ `mul ω ω` | ✅ (no `mul` defined) | ✅ | ❌ collapses to `ℵ₀` |
| `ω^ω` | ✅ `oadd ω 1 0` | ✅ `φ(0, ω)` | ✅ `ψ₀(ω)` | ✅ `[[0],[1],[2]]` | ✅ `pow ω ω` | ✅ | ✅ | ❌ collapses to `ℵ₀` |
| `ε₀` (`ω^ε₀ = ε₀`) | ❌ **NO** | ✅ `φ(1, 0)` | ✅ `ψ₀(Ω₁)` | ❌ 1-row / ✅ 2-row `[[0,0],[1,1]]` | ✅ `lim (ω, ω^ω, …)` | ✅ | ✅ | ❌ collapses to `ℵ₀` |
| `ε₀ · ω` | ❌ | ✅ `φ(0, ε₀ + 1)` | ✅ `ψ₀(Ω₁ + 1)` | ❌ 1-row / ✅ 2-row | ✅ | ✅ | ✅ | ❌ collapses to `ℵ₀` |
| `ε₁` | ❌ | ✅ `φ(1, 1)` | ✅ `ψ₀(Ω₁ + Ω₁)` | ❌ 1-row / ✅ 2-row | ✅ | ✅ | ✅ | ❌ collapses to `ℵ₀` |
| `ζ₀` (`ε_{ζ₀} = ζ₀`) | ❌ | ✅ `φ(2, 0)` | ✅ `psi 0 (psi 1 (Omega 0))` | ❌ 1-row / ✅ 2-row | ✅ | ✅ | ✅ | ❌ collapses to `ℵ₀` |
| `Γ₀` (`φ(Γ₀, 0) = Γ₀`) | ❌ | ❌ **NO** | ✅ (strictly below `ψ₀(Ω₂)`) | ❌ 1-row / ✅ 2-row | ✅ | ✅ | ✅ | ❌ collapses to `ℵ₀` |
| `ψ₀(Ω₂)` | ❌ | ❌ | ✅ `psi 0 (Omega 1)` | ❌ 1-row / ✅ 2-row | ✅ (countable!) | ✅ | ✅ | ❌ collapses to `ℵ₀` |
| `ψ₀(Ω_ω)` (Buchholz's ordinal) | ❌ | ❌ | ❌ **NO** (limit of syntax) | ❌ 1-row / ✅ 3-row | ✅ (countable!) | ✅ | ✅ | ❌ collapses to `ℵ₀` |
| `ω₁ᶜᴷ` (first non-computable) | ❌ | ❌ | ❌ | ❌ | ❌ (for computable `f`) / ✅ (non-computable `f`) | ✅ | ✅ | ❌ collapses to `ℵ₀` |
| `ω₁` (first uncountable) | ❌ | ❌ | ⚠️ formal `Ω₁` symbol only | ❌ (not a set) | ❌ **NO** (`Nat → BOrd` too small!) | ✅ (`Type (u+1)`) | ✅ (`Type (u+1)`) | ✅ `ℵ₁` (as initial ordinal) |
| `ω_ω`, `κ` inaccessible | ❌ | ❌ | ⚠️ formal `Ω_n` only | ❌ | ❌ | ✅ (in sufficiently high universe / axiom) | ✅ | ✅ `ℵ_ω`, etc. |
| `Ordinal.{u}` itself | ❌ | ❌ | ❌ | ❌ | ❌ | ❌ (lives in `Type (u+1)`) | ❌ (lives in `Type (u+1)`) | ❌ (`Cardinal.{u+1}`) |
| Non-well-founded `ℤ`, `ℚ`, `ℝ` | ❌ | ❌ | ❌ | ❌ | ❌ | ❌ (`IsWellOrder` fails!) | ✅ (`ℝ` lives in `Surreal`!) | ⚠️ only their *size* (`ℵ₀`, `2^ℵ₀`) |

### Key "Not Representable" Rules for Ordinals
- **Order-type vs. cardinality:** Every infinite countable ordinal (`ω`, `ω + 1`, `ω²`, `ω^ω`, `ε₀`, `Γ₀`, `ψ₀(Ω₂)`) is **distinct** in `Ordinal` / `Cantor` / `Veblen` / `Buchholz` / `Brouwer` / `Inductive` / `Surreal`, but **all collapse to `ℵ₀`** in `Cardinal`.
- **Syntax vs. semantics:** `Cantor`, `Veblen`, `Buchholz`, and `BMS` are **countable computable notations** — they can never name every countable ordinal (there are $2^{\aleph_0}$ countable ordinals, only $\aleph_0$ finite syntax trees). Even `Omega 0` in `Buchholz` is just a formal symbol, not an uncountable type.
- **Branching ceiling:** `Brouwer` can only take `Nat`-indexed limits (`ω₁ᶜᴷ` if computable, `ω₁` if arbitrary Lean functions `Nat → BOrd`), so it can **never** form `ω₁` itself — you need arbitrary type-indexed `sup : (ι : Type u) → (ι → POrd) → POrd` (`Inductive`) or `WellOrder` (`MiniMathlib`).
- **The `pow 0 ω` trap:** In `BrouwerOrdinal`, `pow zero omega0` evaluates to `1` instead of `0` unless guarded for `a ≥ 1`.

---

## 2. Reals (and Ordered Fields): Representability Matrix

| Concrete Number / Property | `MiniMathlib` (Cauchy) | `Dedekind` (1-sided cut) | `Computable` (Bishop regular) | `LPOReal` (regular + `LPO`) | `Eudoxus` (`ℤ → ℤ`) | `BinNatReal` (`PosBin` cuts) | `SignedDigit` (`[-1, 1]`) | `RCF` (typeclass) | `Surreal` (`PGame`) |
|---|---|---|---|---|---|---|---|---|---|
| `0` | ✅ `ofRat 0` | ✅ `ofRat 0` | ✅ `ofRat 0` | ✅ | ✅ `ofInt 0` | ✅ `⟨zero, zero⟩` | ✅ `fun _ => .zero` | ✅ `0` | ✅ `{ \| }` |
| `1`, `-1` | ✅ | ✅ | ✅ | ✅ | ✅ `ofInt ±1` | ✅ `SignedReal` (`HReal` only has `1`, not `-1`!) | ✅ `1 = .111…`, `-1 = .(-1)(-1)…` | ✅ `1`, `-1` | ✅ `{0 \| }`, `{ \| 0}` |
| `2`, `100`, `π` | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ❌ **NO** ($|x| > 1$!) | ✅ (in `ℝ`; `π` **missing** in `ℝ_alg`!) | ✅ |
| `1/2` (dyadic) | ✅ | ✅ | ✅ | ✅ | ✅ `n ↦ n / 2` | ✅ | ✅ `0.1000…` **and** `0.0111…` | ✅ | ✅ `{0 \| 1}` (finite day 2!) |
| `1/3` (non-dyadic rational) | ✅ | ✅ | ✅ | ✅ | ✅ `n ↦ n / 3` | ✅ | ✅ `0.010101…` | ✅ | ✅ (needs **infinite** option sets!) |
| `√2` (real algebraic) | ✅ | ✅ | ✅ (`sqrt2Iter`) | ✅ | ✅ `n ↦ ⌊√2·n⌋` | ✅ | ❌ **NO** (`√2 > 1`) | ✅ (guaranteed by `exists_sqrt`) | ✅ (infinite cut) |
| `√2 / 2` (algebraic in `[-1, 1]`) | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| `π`, `e` (transcendental computable) | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ⚠️ `e/4`, `π/4` only (not `e`, `π`) | ❌ **not** forced (absent in `ℝ_alg`) | ✅ |
| Uncomputable real (e.g. Chaitin's `Ω`) | ✅ (noncomputable) | ✅ (noncomputable) | ❌ **NO** as computable term | ⚠️ exists non-constructively | ✅ (noncomputable) | ✅ (noncomputable) | ❌ if restricted to computable stream | ⚠️ depends on model (`ℝ` yes, `ℝ_alg` no) | ✅ (noncomputable) |
| Decidable `x = y` / `x < y` | ❌ (uses `Classical`) | ❌ | ❌ (undecidable!) | ✅ (using `LPO`) | ❌ | ❌ | ❌ (redundancy!) | depends on model (decidable for `ℝ_alg`) | ❌ |
| Trivial `sSup` (Dedekind completeness) | ⚠️ needs proof | ✅ **union of cuts** | ❌ fails constructively for arbitrary `S` | ⚠️ restricted | ⚠️ needs proof | ✅ (on `HReal`) | ❌ | ❌ **NO** (`ℝ_alg` is incomplete!) | ❌ (e.g. `ℕ` is bounded by `ω` but has no least upper bound) |
| Archimedean (`∀ x, ∃ n : ℕ, x < n`) | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ (trivially: `x ≤ 1`) | ❌ **NO** (hyperreals/`No` are RCF!) | ❌ **NO** (`ω > n` for all `n`) |
| Infinitesimal `ε > 0` with `∀ n, ε < 1/n` | ❌ **NO** | ❌ **NO** | ❌ **NO** | ❌ **NO** | ❌ **NO** | ❌ **NO** | ❌ **NO** | ✅ (in non-Archimedean models) | ✅ `{0 \| 1, 1/2, 1/4, …}` |
| `ω`, `ω - 1`, `ω / 2`, `√ω` | ❌ **NO** | ❌ **NO** | ❌ **NO** | ❌ **NO** | ❌ **NO** | ❌ **NO** | ❌ **NO** | ✅ (in `No`) | ✅ (in `Surreal`) |
| Complex `i` (`i² = -1`) | ❌ **NO** | ❌ **NO** | ❌ **NO** | ❌ **NO** | ❌ **NO** | ❌ **NO** | ❌ **NO** | ❌ **NO** (`sq_nonneg` forbids `-1 = y²`!) | ❌ **NO** |

### Key "Not Representable" Rules for Reals
- **Range limit:** `SignedDigitReal` only encodes **`[-1, 1]`** (without adding an integer/exponent field). Everything outside `[-1, 1]` (`2`, `√2`, `π`, `e`) is impossible directly.
- **Sign limit:** `HReal` in `BinNatReal` only encodes **`[0, ∞)`** — you need the Grothendieck pair `SignedReal = (pos, neg)` to get negative numbers.
- **Computability limit:** `MiniMathlibReal`, `Dedekind`, and `EudoxusReal` contain *all* $2^{\aleph_0}$ reals (including uncomputable ones like Chaitin's $\Omega$), paying the price of being noncomputable. `Computable` and `SignedDigitReal` let you `#eval`, paying the price that equality is undecidable and uncomputable reals can't be written as computable terms.
- **Logic limit:** `Dedekind` (1-sided) agrees with `MiniMathlibReal` classically, but constructively lacks `located` apartness. `LPOReal` sits in between: adding only `LPO` (weaker than full `LEM`) restores sign trichotomy on regular sequences.
- **Completeness / Archimedean limit:** `RCF` captures the **first-order theory** of `ℝ` (so Tarski quantifier elimination holds), which *cannot* distinguish `ℝ` from `ℝ_alg` (incomplete, missing `π`) or from hyperreals/`No` (non-Archimedean, containing `ω` and `ε`).
- **Quotient vs. redundancy:** `MiniMathlibReal`, `EudoxusReal`, and `BinNatReal` quotient out duplicate representations; `Computable` and `SignedDigitReal` keep duplicates (`0.1000…` vs `0.0111…`) and expose an `equiv` relation so computation never stalls.
- **Finite vs. infinite `Surreal`:** Dyadic rationals (`k / 2^n`) have *finite* day-`n` surreal trees; non-dyadic rationals (`1/3`), irrationals (`√2`, `π`), `ω`, and `ε` all require *infinite* option sets — which is why `Surreal.lean` allows arbitrary `L, R : Type u`.

---

## 3. Cardinals: Representability Matrix

| Concrete Cardinal | `FiniteCardinality` (`HasCard α n`) | `MiniMathlib` (`Cardinal.{u}`) | `LargeCardinals` (`SetModel`) | `Ordinal` (via initial ordinal) | `Surreal` |
|---|---|---|---|---|---|
| `0`, `1`, `2`, `n` | ✅ `Fin n` | ✅ `#(Fin n)` | — | ✅ finite ordinals | ✅ finite `ofNat n` |
| `ℵ₀ = #ℕ` | ❌ **NO** | ✅ `aleph0` | — | ✅ `ω` | ⚠️ `ω` is an ordinal, not a cardinal |
| `ℵ₁`, `2^ℵ₀` (continuum) | ❌ | ✅ `#(ULift ℝ)` / `power two aleph0` | — | ✅ `ω₁` (needs AC for `2^ℵ₀`) | ❌ (not distinguished from `ω₁ + 1`) |
| `ℵ_ω`, `ℶ_ω` | ❌ | ✅ (in `Type u` containing them) | — | ✅ | ❌ |
| `#(Type u)` | ❌ | ❌ (lives in `Cardinal.{u+1}`) | — | ❌ (`Ordinal.{u}` in `Type (u+1)`) | ❌ |
| Reinhardt (`j : V → V`) | ❌ | ❌ | ⚠️ statable (`HasReinhardt`); **inconsistent with ZFC** (Kunen) | ❌ | ❌ |
| Berkeley (`∀ T ∋ δ, j : T → T`) | ❌ | ❌ | ⚠️ statable (`IsBerkeley`); **reported inconsistent with ZF** (Dec 2026, not yet peer reviewed) | ❌ | ❌ |

---

## 4. Quick Rule of Thumb (What Lives Where)

* **Need exact `#eval`?**
  * Ordinals $< \varepsilon_0$ → `Cantor`. Up to $\Gamma_0$ → `VeblenOrdinal`. Past $\Gamma_0$ → `BuchholzOrdinal` (`BMSOrdinal` only expands 1-row, so stays below $\varepsilon_0$).
  * Reals with digits / rational precision → `Computable` (unbounded) or `SignedDigitReal` ($[-1, 1]$ only).
  * Finite cardinals → `FiniteCardinality`.
* **Need full classical sets / no syntax ceiling (for a fixed universe `Type u`)?**
  * Cardinals → `Cardinals/MiniMathlib`.
  * Ordinals → `Ordinals/MiniMathlib` or `Ordinals/Inductive`.
  * Reals → `Reals/MiniMathlib` (easiest ring proofs), `Reals/Dedekind` (easiest `sSup`), or `Reals/EudoxusReal` (no `ℚ` needed).
* **Need ordinals AND reals AND infinitesimals together in one type?**
  * `Surreal` (the only one containing `0`, `1/2`, `√2`, `π`, `ε`, and `ω` simultaneously — at the cost of losing `sSup` completeness and computability).
* **Need to compare *why* something is NOT representable?**
  * **Syntax / cardinality gap:** `Cantor`/`Veblen`/`Buchholz`/`BMS` can't hit every countable ordinal.
  * **Branching / universe gap:** `Brouwer` can't hit $\omega_1$; `MiniMathlib.{u}` can't contain `#Type u` or `Ordinal.{u}`.
  * **Domain gap:** `HReal` misses negatives; `SignedDigitReal` misses $|x| > 1$; `FiniteCardinality` misses $\aleph_0$.
  * **Axiom gap:** `RCF` can't force `π` or forbid `ε`; `MiniMathlibReal` can't hold `ε` or `ω`; `Real` can't hold `i` ($i^2 = -1$); `ZFC` can't hold Reinhardt/Berkeley cardinals.
