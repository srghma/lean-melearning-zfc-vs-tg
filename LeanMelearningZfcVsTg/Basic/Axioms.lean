import LeanMelearningZfcVsTg.Basic.Predicates

universe u

open scoped SetTheory

namespace SetTheory
variable {S : Type u} [Membership S S]

/-! ### 🏛️ Common ZFC / TG axioms -/

/--
Shared axioms between ZFC and TG (with Replacement stated as a Lean schema
over functional relations `φ : S → S → Prop`).
-/
structure CoreZF (S : Type u) [Membership S S] : Prop where
  /-- 🪞 Extensionality: two sets are identical if they have the exact same members. -/
  extensionality : ∀ x y : S, (∀ z : S, z ∈ x ↔ z ∈ y) → x = y
  /--
  🚫 Regularity (Foundation): no set contains itself, and no infinite descending `∈`-chains exist.
  -/
  regularity : ∀ x : S, (∃ y : S, y ∈ x) → ∃ y ∈ x, ∀ z ∈ x, z ∉ y
  /-- 👯 Pairing: for any two sets `a` and `b`, the unordered pair `{a, b}` exists. -/
  pairing : ∀ a b : S, ∃ p : S, IsUnorderedPair a b p
  /-- 🧺 Union: for any set of sets `x`, its union `⋃ x` exists. -/
  union : ∀ x : S, ∃ u : S, IsUnion x u
  /--
  🔄 Replacement schema: if `φ` behaves like a class function on a set `a`,
  then its image `{y | ∃ x ∈ a, φ x y}` is also a set.
  -/
  replacement
    : ∀ (φ : S → S → Prop),
      (∀ x y₁ y₂ : S, φ x y₁ → φ x y₂ → y₁ = y₂) → ∀ a : S, ∃ b : S, ∀ y : S, y ∈ b ↔ ∃ x ∈ a, φ x y

/-! ### 📐 ZFC (Zermelo–Fraenkel set theory with Choice) -/

/--
☝️ Axiom of Choice: every family of nonempty sets has a choice function picking one member from each.
-/
def AxiomOfChoice (S : Type u) [Membership S S] : Prop :=
  ∀ X : S,
    (∀ x ∈ X, ∃ y : S, y ∈ x)
      → ∃ f : S,
        (∀ p ∈ f, ∃ x ∈ X, ∃ y ∈ x, IsOrderedPair x y p)
          ∧ (∀ x ∈ X, ∃ y ∈ x, ∃ p ∈ f, IsOrderedPair x y p)
          ∧ (∀ x y₁ y₂ p₁ p₂,
            p₁ ∈ f → p₂ ∈ f → IsOrderedPair x y₁ p₁ → IsOrderedPair x y₂ p₂ → y₁ = y₂)

/-- Standard ZFC extends `CoreZF` with Empty Set, Powerset, Infinity, and Choice. -/
structure ZFC (S : Type u) [Membership S S] : Prop extends CoreZF S where
  /-- 🕳️ Empty set axiom -/
  empty : ∃ e : S, IsEmpty e
  /-- 📦 Powerset axiom -/
  powerset : ∀ x : S, ∃ p : S, IsPowerset x p
  /-- ♾️ Infinity axiom -/
  infinity : ∃ x : S, IsInductive x
  /-- ☝️ Axiom of Choice -/
  choice : AxiomOfChoice S

/-! ### 🪐 Tarski–Grothendieck (TG) set theory -/

/--
🌟 Tarski's axiom:
For every set `s`, there exists a "Tarski universe" `u` such that:
1. 📍 `s ∈ u`: it contains `s`
2. 📂 Every subset of every member of `u` is in `u`
3. 📦 The powerset of every member of `u` is in `u`
4. 📏 Every subset of `u` not equinumerous to `u` (i.e. `|x| < |u|`) is in `u`

In short: `u` acts like a mini "universal set" around `s` (closed under subsets
and powersets), without being a member of itself — and each `u` sits inside an even larger one!
-/
def TarskisAxiom (S : Type u) [Membership S S] : Prop :=
  ∀ s : S, ∃ u : S,
    s ∈ u ∧ (∀ x ∈ u, ∀ y : S, y ⊆' x → y ∈ u) ∧ (∀ x ∈ u, ∃ p : S, IsPowerset x p ∧ p ∈ u)
      ∧ (∀ x : S, x ⊆' u → Equinumerous x u ∨ x ∈ u)

/--
🪐 Tarski–Grothendieck (TG) set theory:
Just `CoreZF` + `TarskisAxiom`!
Infinity, Choice, and Powerset are all *theorems* of TG (not separate axioms).
It also implies the existence of strongly inaccessible cardinals.
-/
structure TG (S : Type u) [Membership S S] : Prop extends CoreZF S where
  /-- 🌟 Tarski's universe axiom -/
  tarski : TarskisAxiom S

/-! ### ✨ Simple consequence: TG immediately implies the Power Set axiom -/

/--
🚀 Given any `x`, grab its Tarski universe `u`; by condition (3), `𝒫(x)` exists (and is even in `u`!).
-/
theorem TG.powerset {S : Type u} [Membership S S] (h : TG S)
    : ∀ x : S, ∃ p : S, IsPowerset x p := by
  intro x
  obtain ⟨u, hxu, _, hpow, _⟩ := h.tarski x
  obtain ⟨p, hp, _⟩ := hpow x hxu
  exact ⟨p, hp⟩

/-! ### 🧩 Note on Metamath's formulation of Tarski's axiom (`ax-groth`) -/

/--
Equivalent axiom used in Metamath's `set.mm`:
instead of stating `𝒫(z) ∈ y` directly, it says there is some `w ∈ y` containing all subsets of `z`.
Since condition (2) closes `y` under subsets, `𝒫(z)` can then be carved out inside `y`.
-/
def MetamathGroth (S : Type u) [Membership S S] : Prop :=
  ∀ x : S, ∃ y : S,
    x ∈ y ∧ (∀ z ∈ y, (∀ w : S, w ⊆' z → w ∈ y) ∧ (∃ w ∈ y, ∀ v : S, v ⊆' z → v ∈ w))
      ∧ (∀ z : S, z ⊆' y → Equinumerous z y ∨ z ∈ y)

/-! ### 🌌 Grothendieck's formulation: ZFC + Universes (equivalent to TG) -/

/--
A set `u` is a **Grothendieck universe** if it is:
1. 🔄 **Transitive**: every member of a member of `u` is in `u`
2. 👯 **Closed under pairing**: if `a, b ∈ u`, then `{a, b} ∈ u`
3. 📦 **Closed under powersets**: if `x ∈ u`, then `𝒫(x) ∈ u`
4. 🧺 **Closed under indexed unions**: for any index set `I ∈ u` and any
   functional family `φ` sending each `i ∈ I` to a set in `u`, the union
   `⋃ {y | ∃ i ∈ I, φ i y}` is in `u`
   (stated as a schema matching `CoreZF.replacement`).
-/
def IsGrothendieckUniverse {S : Type u} [Membership S S] (u : S) : Prop :=
  (∀ x ∈ u, ∀ y ∈ x, y ∈ u) ∧ (∀ a ∈ u, ∀ b ∈ u, ∃ p ∈ u, IsUnorderedPair a b p)
    ∧ (∀ x ∈ u, ∃ p ∈ u, IsPowerset x p)
    ∧ (∀ (φ : S → S → Prop),
      (∀ i y₁ y₂ : S, φ i y₁ → φ i y₂ → y₁ = y₂)
        → ∀ I ∈ u,
          (∀ i ∈ I, ∃ y ∈ u, φ i y) → ∃ w ∈ u, ∀ z : S, z ∈ w ↔ ∃ i ∈ I, ∃ y : S, φ i y ∧ z ∈ y)

/--
🌌 Grothendieck's Universe Axiom:
Every set belongs to some Grothendieck universe.
-/
def GrothendiecksAxiom (S : Type u) [Membership S S] : Prop :=
  ∀ s : S, ∃ u : S, s ∈ u ∧ IsGrothendieckUniverse u

/--
Grothendieck's way of stating TG: standard `ZFC` plus `GrothendiecksAxiom`
(often called **ZFC + Universes** or **ZFCU**).
Unlike `TarskisAxiom`, Grothendieck's axiom is added on top of `ZFC` rather
than `CoreZF`, since it does not imply Choice or Infinity by itself.
-/
structure ZFCU (S : Type u) [Membership S S] : Prop extends ZFC S where
  /-- 🌌 Grothendieck's universe axiom -/
  grothendieck : GrothendiecksAxiom S

/-- `CoreZF` plus Choice (ZFC without Empty, Powerset, and Infinity). -/
structure CoreZFC (S : Type u) [Membership S S] : Prop extends CoreZF S where
  /-- ☝️ Axiom of Choice -/
  choice : AxiomOfChoice S

/--
Minimal Grothendieck formulation: `CoreZFC` + `GrothendiecksAxiom`.
(Empty, Powerset, and Infinity become theorems, assuming `Nonempty S`.)
-/
structure MinimalZFCU (S : Type u) [Membership S S] : Prop extends CoreZFC S where
  /-- 🌌 Grothendieck's universe axiom -/
  grothendieck : GrothendiecksAxiom S

end SetTheory
