import ZfcVsTg.Basic.Predicates
import ZfcVsTg.Basic.Closure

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
4. 🧺 **Closed under indexed unions**: for any index set `I ∈ u` and any set
   function `f : I → u` (a set of Kuratowski pairs), `⋃ rng f` is in `u`.
-/
def IsGrothendieckUniverse {S : Type u} [Membership S S] (u : S) : Prop :=
  (∀ x ∈ u, ∀ y ∈ x, y ∈ u) ∧ (∀ a ∈ u, ∀ b ∈ u, ∃ p ∈ u, IsUnorderedPair a b p)
    ∧ (∀ x ∈ u, ∃ p ∈ u, IsPowerset x p) ∧ IsFamUnionClosedFO u

/--
🌌 Grothendieck's Universe Axiom:
Every set belongs to some Grothendieck universe.
-/
def GrothendiecksAxiom (S : Type u) [Membership S S] : Prop :=
  ∀ s : S, ∃ u : S, s ∈ u ∧ IsGrothendieckUniverse u

/--
Grothendieck's axiom is traditionally added on top of `ZFC`. Over `CoreZF`
(with `Nonempty S`) it already implies Empty, Powerset, and Infinity, but not
Choice; see `MinimalZFCU`.
-/
structure ZFCU (S : Type u) [Membership S S] : Prop extends ZFC S where
  /-- 🌌 Grothendieck's universe axiom -/
  grothendieck : GrothendiecksAxiom S

/-- Minimal Grothendieck formulation (assuming `Nonempty S`). -/
structure MinimalZFCU (S : Type u) [Membership S S] : Prop where
  extensionality : ∀ x y : S, (∀ z : S, z ∈ x ↔ z ∈ y) → x = y
  regularity : ∀ x : S, (∃ y : S, y ∈ x) → ∃ y ∈ x, ∀ z ∈ x, z ∉ y
  replacement
    : ∀ (φ : S → S → Prop), -- This makes our definition of set theory SOL. to make FOL - need to define using Formula
      (∀ x y₁ y₂ : S, φ x y₁ → φ x y₂ → y₁ = y₂) → ∀ a : S, ∃ b : S, ∀ y : S, y ∈ b ↔ ∃ x ∈ a, φ x y
  choice : AxiomOfChoice S
  grothendieck : GrothendiecksAxiom S

theorem MinimalZFCU.powerset (h : MinimalZFCU S) (x : S) : ∃ p : S, IsPowerset x p := by
  obtain ⟨u, hxu, _, _, hpow, _⟩ := h.grothendieck x
  obtain ⟨p, _, hp⟩ := hpow x hxu
  exact ⟨p, hp⟩

theorem MinimalZFCU.pairing (h : MinimalZFCU S) (a b : S) : ∃ r : S, IsUnorderedPair a b r := by
  obtain ⟨e, he⟩ := h.replacement (fun _ _ => False) (fun _ _ _ f _ => f.elim) a
  have he' : ∀ y, y ∉ e := fun y hy => by
    obtain ⟨_, _, f⟩ := (he y).mp hy
    exact f
  obtain ⟨p, hp⟩ := h.powerset e
  obtain ⟨q, hq⟩ := h.powerset p
  have hep : e ∈ p := (hp e).mpr fun _ hz => hz
  have heq : e ∈ q := (hq e).mpr fun z hz => absurd hz (he' z)
  have hpq : p ∈ q := (hq p).mpr fun _ hz => hz
  have hne : p ≠ e := fun c => by
    rw [c] at hep
    exact he' e hep
  obtain ⟨r, hr⟩ :=
    h.replacement
      (fun x y => (x = e ∧ y = a) ∨ (x = p ∧ y = b))
      (by
        rintro x y₁ y₂ (⟨h₁, k₁⟩ | ⟨h₁, k₁⟩) (⟨h₂, k₂⟩ | ⟨h₂, k₂⟩)
        · exact k₁.trans k₂.symm
        · exact absurd (h₂.symm.trans h₁) hne
        · exact absurd (h₁.symm.trans h₂) hne
        · exact k₁.trans k₂.symm)
      q
  refine ⟨r, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨x, _, (⟨_, k⟩ | ⟨_, k⟩)⟩ := (hr z).mp hz
    · exact Or.inl k
    · exact Or.inr k
  · rintro (k | k)
    · exact (hr z).mpr ⟨e, heq, Or.inl ⟨rfl, k⟩⟩
    · exact (hr z).mpr ⟨p, hpq, Or.inr ⟨rfl, k⟩⟩

theorem MinimalZFCU.union (h : MinimalZFCU S) (x : S) : ∃ w : S, IsUnion x w := by
  obtain ⟨u, hxu, htr, _, _, hU⟩ := h.grothendieck x
  -- Ordered pairs `(a, a)` exist by `h.pairing` (which only uses `replacement` + `powerset`).
  have mkPair : ∀ a : S, ∃ p : S, IsOrderedPair a a p := fun a => by
    obtain ⟨s₁, hs₁⟩ := h.pairing a a
    obtain ⟨p, hp⟩ := h.pairing s₁ s₁
    exact ⟨p, s₁, s₁, fun z => (hs₁ z).trans ⟨fun k => k.elim id id, Or.inl⟩, hs₁, hp⟩
  -- Uniqueness of `(a, a)` by extensionality.
  have pair_uniq : ∀ a p₁ p₂ : S, IsOrderedPair a a p₁ → IsOrderedPair a a p₂ → p₁ = p₂ := by
    rintro a p₁ p₂ ⟨s₁, s₂, hs₁, hs₂, hp₁⟩ ⟨t₁, t₂, ht₁, ht₂, hp₂⟩
    have hst₁ : s₁ = t₁ := h.extensionality s₁ t₁ fun z => (hs₁ z).trans (ht₁ z).symm
    have hst₂ : s₂ = t₂ := h.extensionality s₂ t₂ fun z => (hs₂ z).trans (ht₂ z).symm
    subst hst₁ hst₂
    exact h.extensionality p₁ p₂ fun z => (hp₁ z).trans (hp₂ z).symm
  -- Build the identity function `f = {(a, a) | a ∈ x}` via `replacement`.
  obtain ⟨f, hf⟩ := h.replacement (fun a p => IsOrderedPair a a p) pair_uniq x
  obtain ⟨w, _, hw⟩ :=
    hU x hxu f
      (fun p hp => by
        obtain ⟨a, ha, hp'⟩ := (hf p).mp hp
        exact ⟨a, ha, a, htr x hxu a ha, hp'⟩)
      (fun a ha => by
        obtain ⟨p, hp⟩ := mkPair a
        exact ⟨a, htr x hxu a ha, p, (hf p).mpr ⟨a, ha, hp⟩, hp⟩)
      (fun a b₁ b₂ p₁ p₂ hp₁ hp₂ h₁ h₂ => by
        obtain ⟨a₁, _, hp₁'⟩ := (hf p₁).mp hp₁
        obtain ⟨a₂, _, hp₂'⟩ := (hf p₂).mp hp₂
        have ⟨ea₁, eb₁⟩ := orderedPair_inj h.extensionality h₁ hp₁'
        have ⟨ea₂, eb₂⟩ := orderedPair_inj h.extensionality h₂ hp₂'
        exact eb₁.trans (ea₁.symm.trans (ea₂.trans eb₂.symm)))
  refine ⟨w, fun z => (hw z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨a, _, X, _, ⟨p, hp, hpaX⟩, hz⟩
    obtain ⟨a', ha', hp'⟩ := (hf p).mp hp
    have ⟨_, eX⟩ := orderedPair_inj h.extensionality hpaX hp'
    rw [eX] at hz
    exact ⟨a', ha', hz⟩
  · rintro ⟨y, hy, hz⟩
    obtain ⟨p, hp⟩ := mkPair y
    exact ⟨y, hy, y, htr x hxu y hy, ⟨p, (hf p).mpr ⟨y, hy, hp⟩, hp⟩, hz⟩

theorem MinimalZFCU.empty [Nonempty S] (h : MinimalZFCU S) : ∃ e : S, IsEmpty e := by
  obtain ⟨a⟩ := ‹Nonempty S›
  obtain ⟨e, he⟩ := h.replacement (fun _ _ => False) (fun _ _ _ f _ => f.elim) a
  exact ⟨
    e,
    fun y hy => by
      obtain ⟨_, _, f⟩ := (he y).mp hy
      exact f
  ⟩

theorem MinimalZFCU.infinity [Nonempty S] (h : MinimalZFCU S) : ∃ x : S, IsInductive x := by
  obtain ⟨e, he⟩ := h.empty
  obtain ⟨u, heu, _, hpair, _, hU⟩ := h.grothendieck e
  -- Build a 2-element index set `two = {e, {e}} ∈ u`
  obtain ⟨se, hse_u, hse⟩ := hpair e heu e heu
  obtain ⟨two, htwo_u, htwo⟩ := hpair e heu se hse_u
  have hse_mem : e ∈ se := (hse e).mpr (Or.inl rfl)
  have hne : se ≠ e := fun c => by
    rw [c] at hse_mem
    exact he e hse_mem
  have he_two : e ∈ two := (htwo e).mpr (Or.inl rfl)
  have hse_two : se ∈ two := (htwo se).mpr (Or.inr rfl)
  -- Helper: Kuratowski ordered pairs exist via `h.pairing`
  have mkOP : ∀ a b : S, ∃ p : S, IsOrderedPair a b p := fun a b => by
    obtain ⟨s₁, hs₁⟩ := h.pairing a a
    obtain ⟨s₂, hs₂⟩ := h.pairing a b
    obtain ⟨p, hp⟩ := h.pairing s₁ s₂
    exact ⟨p, s₁, s₂, fun z => (hs₁ z).trans ⟨fun k => k.elim id id, Or.inl⟩, hs₂, hp⟩
  -- Show `u` itself is inductive: `e ∈ u` and `y ∈ u → y ∪ {y} ∈ u`
  refine ⟨u, ⟨e, he, heu⟩, fun y hy => ?_⟩
  obtain ⟨sy, hsy_u, hsy⟩ := hpair y hy y hy
  obtain ⟨p₁, hp₁⟩ := mkOP e y
  obtain ⟨p₂, hp₂⟩ := mkOP se sy
  obtain ⟨f, hf⟩ := h.pairing p₁ p₂
  have hp₁f : p₁ ∈ f := (hf p₁).mpr (Or.inl rfl)
  have hp₂f : p₂ ∈ f := (hf p₂).mpr (Or.inr rfl)
  obtain ⟨w, hw_u, hw⟩ :=
    hU two htwo_u f
      (fun p hp => by
        rcases (hf p).mp hp with rfl | rfl
        · exact ⟨e, he_two, y, hy, hp₁⟩
        · exact ⟨se, hse_two, sy, hsy_u, hp₂⟩)
      (fun i hi => by
        rcases (htwo i).mp hi with rfl | rfl
        · exact ⟨y, hy, p₁, hp₁f, hp₁⟩
        · exact ⟨sy, hsy_u, p₂, hp₂f, hp₂⟩)
      (fun a b₁ b₂ q₁ q₂ hq₁ hq₂ h₁ h₂ => by
        rcases (hf q₁).mp hq₁ with rfl | rfl <;> rcases (hf q₂).mp hq₂ with rfl | rfl
        · exact (orderedPair_inj h.extensionality h₁ h₂).2
        · have ea₁ := (orderedPair_inj h.extensionality h₁ hp₁).1
          have ea₂ := (orderedPair_inj h.extensionality h₂ hp₂).1
          exact absurd (ea₂.symm.trans ea₁) hne
        · have ea₁ := (orderedPair_inj h.extensionality h₁ hp₂).1
          have ea₂ := (orderedPair_inj h.extensionality h₂ hp₁).1
          exact absurd (ea₁.symm.trans ea₂) hne
        · exact (orderedPair_inj h.extensionality h₁ h₂).2)
  refine ⟨w, fun z => ⟨fun hz => ?_, ?_⟩, hw_u⟩
  · obtain ⟨_, _, X, _, ⟨p, hp, hpaX⟩, hzX⟩ := (hw z).mp hz
    rcases (hf p).mp hp with rfl | rfl
    · have eX := (orderedPair_inj h.extensionality hpaX hp₁).2
      rw [eX] at hzX
      exact Or.inl hzX
    · have eX := (orderedPair_inj h.extensionality hpaX hp₂).2
      rw [eX] at hzX
      exact Or.inr (((hsy z).mp hzX).elim id id)
  · rintro (hzy | rfl)
    · exact (hw z).mpr ⟨e, he_two, y, hy, ⟨p₁, hp₁f, hp₁⟩, hzy⟩
    · exact (hw z).mpr ⟨se, hse_two, sy, hsy_u, ⟨p₂, hp₂f, hp₂⟩, (hsy z).mpr (Or.inl rfl)⟩

end SetTheory
