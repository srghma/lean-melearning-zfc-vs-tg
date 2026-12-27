import LeanMelearningZfcVsTg.Basic.Axioms
import LeanMelearningZfcVsTg.Basic.Closure

universe u

open scoped SetTheory

namespace SetTheory
variable {S : Type u} [Membership S S]

/-! ### 1️⃣ Mizar `TARSKI_A:1` (FOTG — Brown & Pąk Figure 1) -/

/--
Exact shape of Mizar's `TARSKI_A:1`:
note clause (3) asks for *some* `Z ∈ M` containing all subsets of `X`, rather than `𝒫(X)` directly.
-/
def MizarTarskiA (S : Type u) [Membership S S] : Prop :=
  ∀ N : S, ∃ M : S,
    N ∈ M ∧
    (∀ X ∈ M, ∀ Y : S, Y ⊆' X → Y ∈ M) ∧
    (∀ X ∈ M, ∃ Z ∈ M, ∀ Y : S, Y ⊆' X → Y ∈ Z) ∧
    (∀ X : S, X ⊆' M → X ≈' M ∨ X ∈ M)

/-- ✅ Our `TG` immediately implies Mizar's `TARSKI_A:1`. -/
theorem TG.toMizarTarskiA {S : Type u} [Membership S S] (h : TG S) :
    MizarTarskiA S := by
  intro s
  obtain ⟨u, hsu, hsub, hpow, hcard⟩ := h.tarski s
  refine ⟨u, hsu, hsub, ?_, hcard⟩
  intro x hx
  obtain ⟨p, hp, hpu⟩ := hpow x hx
  exact ⟨p, hpu, fun y hy => (hp y).mpr hy⟩

/-- Mizar's `mode Grothendieck of A` (Brown & Pąk §6). -/
def IsMizarGrothendieckOf (A U : S) : Prop :=
  A ∈ U ∧ IsGrothendieckUniverseFO U

/-! ### 2️⃣ Egal HOTG (`theoremprover-museum/egal`, Brown & Pąk §3) -/

/--
Egal's higher-order Tarski–Grothendieck set theory:
uses `In_ind`, higher-order `Repl : (S → S) → S → S`, and a **least** Grothendieck universe
operator `UnivOf : S → S` (replacing Tarski's cardinality clause `|x| < |u| → x ∈ u`).
-/
structure EgalHOTG (S : Type u) [Membership S S] where
  -- Primitive constants
  Empty  : S
  Union  : S → S
  Power  : S → S
  Repl   : S → (S → S) → S
  UnivOf : S → S
  /-- ☝️ Hilbert choice operator `ε` on sets (`EpsR`). -/
  Eps    : (S → Prop) → S
  -- Axioms
  eps_spec        : ∀ (P : S → Prop) (x : S), P x → P (Eps P)
  set_ext         : ∀ X Y : S, X ⊆' Y → Y ⊆' X → X = Y
  in_ind          : InInduction S
  empty_ax        : ¬ ∃ x : S, x ∈ Empty
  union_eq        : ∀ X x : S, x ∈ Union X ↔ ∃ Y : S, x ∈ Y ∧ Y ∈ X
  power_eq        : ∀ X Y : S, Y ∈ Power X ↔ Y ⊆' X
  repl_eq         : ∀ (X : S) (F : S → S) (y : S), y ∈ Repl X F ↔ ∃ x ∈ X, y = F x
  univOf_in       : ∀ N : S, N ∈ UnivOf N
  univOf_trans    : ∀ N : S, IsTransSet (UnivOf N)
  univOf_zfClosed : ∀ N : S, IsZFClosedHO (UnivOf N)
  univOf_min      : ∀ N U : S, N ∈ U → IsTransSet U → IsZFClosedHO U → UnivOf N ⊆' U

/-- Egal's higher-order statement of Tarski's Axiom A (Theorem 5.5 of Brown & Pąk). -/
def EgalTarskiA_HO (S : Type u) [Membership S S] : Prop :=
  ∀ N : S, ∃ M : S,
    N ∈ M ∧
    (∀ X ∈ M, ∀ Y : S, Y ⊆' X → Y ∈ M) ∧
    (∀ X ∈ M, ∃ Z ∈ M, ∀ Y : S, Y ⊆' X → Y ∈ Z) ∧
    (∀ X : S, X ⊆' M → EquinumerousHO X M ∨ X ∈ M)

/-! ### 3️⃣ Coq `verimath/set` (`Module Type TG` in `src/TG0.v`) -/

/--
Direct mirror of Coq's `verimath/set/src/TG0.v`:
a direct port of Egal's `UnivOf` formulation called `GU : S → S`, with `UPair` as a primitive.
-/
structure CoqVerimathTG (S : Type u) [Membership S S] where
  Empty : S
  UPair : S → S → S
  Union : S → S
  Repl  : (S → S) → S → S
  Power : S → S
  GU    : S → S
  set_ext : ∀ X Y : S, X ⊆' Y → Y ⊆' X → X = Y
  in_ind  : InInduction S
  emptyE  : ∀ x : S, x ∉ Empty
  upairI1 : ∀ y z : S, y ∈ UPair y z
  upairI2 : ∀ y z : S, z ∈ UPair y z
  upairE  : ∀ x y z : S, x ∈ UPair y z → x = y ∨ x = z
  unionI  : ∀ X x Y : S, x ∈ Y → Y ∈ X → x ∈ Union X
  unionE  : ∀ X x : S, x ∈ Union X → ∃ Y : S, x ∈ Y ∧ Y ∈ X
  replI   : ∀ X (F : S → S) x, x ∈ X → F x ∈ Repl F X
  replE   : ∀ X (F : S → S) y, y ∈ Repl F X → ∃ x ∈ X, y = F x
  powerI  : ∀ X Y : S, Y ⊆' X → Y ∈ Power X
  powerE  : ∀ X Y : S, Y ∈ Power X → Y ⊆' X
  guIn    : ∀ N : S, N ∈ GU N
  guTrans : ∀ N X Y : S, X ∈ GU N → Y ∈ X → Y ∈ GU N
  guUPair : ∀ N X Y : S, X ∈ GU N → Y ∈ GU N → UPair X Y ∈ GU N
  guPower : ∀ N X : S, X ∈ GU N → Power X ∈ GU N
  guUnion : ∀ N X : S, X ∈ GU N → Union X ∈ GU N
  guRepl  : ∀ N X (F : S → S), X ∈ GU N → (∀ x ∈ X, F x ∈ GU N) → Repl F X ∈ GU N
  guMin   : ∀ N U : S, N ∈ U → IsTransSet U → IsZFClosedHO U → GU N ⊆' U

/-! ### 4️⃣ Felix (`felixprover/felix` — `docs/foundation.md`) -/

/--
Felix's higher-order TG signature:
notably keeps ordered pairs **opaque** (`pair`, `fst`, `snd` with injectivity + projections,
no Kuratowski encoding!), separates set-level global `choice` (FOF) from logical `Select` (TH0),
and adds `UnivOf` (`\cumul{A}`).
-/
structure FelixHOTG (S : Type u) [Membership S S] where
  Empty  : S
  UPair  : S → S → S
  pair   : S → S → S
  fst    : S → S
  snd    : S → S
  Union  : S → S
  Power  : S → S
  Sep    : S → (S → Prop) → S
  Repl   : S → (S → S) → S
  UnivOf : S → S
  /-- ☝️ Set-level global choice `\choice{A}` (FOF law). -/
  choice : S → S
  set_ext          : ∀ X Y : S, (∀ z : S, z ∈ X ↔ z ∈ Y) → X = Y
  empty_spec       : ∀ x : S, x ∉ Empty
  upair_spec       : ∀ a b x : S, x ∈ UPair a b ↔ x = a ∨ x = b
  pair_inj         : ∀ a₁ b₁ a₂ b₂ : S, pair a₁ b₁ = pair a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂
  fst_pair         : ∀ a b : S, fst (pair a b) = a
  snd_pair         : ∀ a b : S, snd (pair a b) = b
  union_spec       : ∀ A x : S, x ∈ Union A ↔ ∃ Y ∈ A, x ∈ Y
  power_spec       : ∀ A Y : S, Y ∈ Power A ↔ Y ⊆' A
  sep_spec         : ∀ A (P : S → Prop) x, x ∈ Sep A P ↔ x ∈ A ∧ P x
  repl_spec        : ∀ A (F : S → S) y, y ∈ Repl A F ↔ ∃ x ∈ A, y = F x
  choice_member    : ∀ A x : S, x ∈ A → choice A ∈ A
  univOf_contains  : ∀ A : S, A ∈ UnivOf A
  univOf_trans     : ∀ A : S, IsTransSet (UnivOf A)
  univOf_union     : ∀ A : S, IsUnionClosed (UnivOf A)
  univOf_power     : ∀ A : S, IsPowerClosed (UnivOf A)
  univOf_repl      : ∀ A : S, IsReplClosedHO (UnivOf A)
  univOf_minimal   : ∀ A U : S, A ∈ U → IsTransSet U → IsZFClosedHO U → UnivOf A ⊆' U

/-! ### 5️⃣ Lean `leanprover/con-leche` (`ZF⁻` + ω-chain of Grothendieck universes) -/

/--
`con-leche` started with full TG, then calibrated down to **ZF⁻ + an ω-chain of Grothendieck universes**
to match Lean's own consistency strength (`OmegaInaccessibles`).
Note: `univChain 0` may be `∅` (vacuously a universe), so `univChain 1` is the first inductive level!
-/
structure ConLecheOmegaChain (S : Type u) [Membership S S] extends CoreZF S where
  powerset       : ∀ x : S, ∃ p : S, p =ₚ 𝒫 x
  univChain      : Nat → S
  univChain_step : ∀ n : Nat, univChain n ∈ univChain (n + 1)
  univChain_univ : ∀ n : Nat, IsGrothendieckUniverseHO (univChain n)

/-! ### 6️⃣ `zariuq/MeTTapedia` (`IsTarskiUniverse` via type-level equivalence) -/

/-- Standalone equivalent of Mathlib's `α ≃ β` so this file needs no external imports. -/
structure TypeBijection (α β : Type u) where
  toFun    : α → β
  invFun   : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/--
MeTTapedia's local Tarski universe predicate (`ZFSetTarskiUniverses.lean`):
expresses equinumerosity using a Lean-level bijection between the subtypes `{x // x ∈ a}` and `{x // x ∈ U}`.
-/
structure IsTarskiUniverseTypeEquiv (U : S) : Prop where
  subset_mem         : ∀ {a b : S}, a ∈ U → b ⊆' a → b ∈ U
  subsets_bounded    : ∀ {a : S}, a ∈ U → ∃ b ∈ U, ∀ c : S, c ⊆' a → c ∈ b
  subset_alternative : ∀ {a : S}, a ⊆' U →
    Nonempty (TypeBijection {x : S // x ∈ a} {x : S // x ∈ U}) ∨ a ∈ U


end SetTheory
