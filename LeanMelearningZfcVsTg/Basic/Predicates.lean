universe u

namespace SetTheory
variable {S : Type u} [Membership S S]

-- 🌌 Everything in our universe `S` is a set (the "Set axiom"):
--    quantified variables range over sets alone, with a membership relation `∈`.

/-! ### 🧱 Basic set-theoretic definitions -/

/-- 📂 Subset: `x ⊆' y` means every member of `x` is also a member of `y`. -/
def Subset (x y : S) : Prop :=
  ∀ z : S, z ∈ x → z ∈ y

local infix:50 " ⊆' " => Subset

/-- 🕳️ Empty set: a set with no members at all. -/
def IsEmpty (e : S) : Prop :=
  ∀ x : S, x ∉ e

/-- 🎯 Singleton `{a}`: a set whose only member is `a`. -/
def IsSingleton (a s : S) : Prop :=
  ∀ x : S, x ∈ s ↔ x = a

/-- 👯 Unordered pair `{a, b}`: contains exactly `a` and `b` (order doesn't matter). -/
def IsUnorderedPair (a b p : S) : Prop :=
  ∀ x : S, x ∈ p ↔ x = a ∨ x = b

/--
➡️ Kuratowski ordered pair `(a, b) = {{a}, {a, b}}`.
Unlike `{a, b}`, this remembers which element came first, so `(a, b) ≠ (b, a)` when `a ≠ b`.
-/
def IsOrderedPair (a b p : S) : Prop :=
  ∃ s₁ s₂ : S, IsSingleton a s₁ ∧ IsUnorderedPair a b s₂ ∧ IsUnorderedPair s₁ s₂ p

/-- 🧺 Union `⋃ x`: the set of all members of any member of `x`. -/
def IsUnion (x u : S) : Prop :=
  ∀ z : S, z ∈ u ↔ ∃ y ∈ x, z ∈ y

/-- 📦 Powerset `𝒫(x)`: the set of all subsets of `x`. -/
def IsPowerset (x p : S) : Prop :=
  ∀ y : S, y ∈ p ↔ y ⊆' x

/-- ➕ Von Neumann successor `y ∪ {y}`: used to build natural numbers `0, 1, 2, ...`. -/
def IsSuccessor (y s : S) : Prop :=
  ∀ z : S, z ∈ s ↔ z ∈ y ∨ z = y

/-- ♾️ Inductive set: contains `∅` and is closed under taking successors (gives us an infinite set). -/
def IsInductive (x : S) : Prop :=
  (∃ e : S, IsEmpty e ∧ e ∈ x) ∧
  ∀ y ∈ x, ∃ s : S, IsSuccessor y s ∧ s ∈ x

/--
🔁 `R` is a set of ordered pairs representing a bijection (1-to-1 and onto map) from `x` to `y`.
Encoding `R` as a set in `S` keeps cardinality comparison strictly set-theoretic.
-/
def IsBijection (R x y : S) : Prop :=
  (∀ p ∈ R, ∃ a ∈ x, ∃ b ∈ y, IsOrderedPair a b p) ∧      -- 🎯 every pair maps `x → y`
  (∀ a ∈ x, ∃ b ∈ y, ∃ p ∈ R, IsOrderedPair a b p) ∧      -- 📥 total on `x`
  (∀ a b₁ b₂ p₁ p₂, p₁ ∈ R → p₂ ∈ R →
    IsOrderedPair a b₁ p₁ → IsOrderedPair a b₂ p₂ → b₁ = b₂) ∧ -- ✅ single-valued (function)
  (∀ b ∈ y, ∃ a ∈ x, ∃ p ∈ R, IsOrderedPair a b p) ∧      -- 📤 surjective (onto `y`)
  (∀ a₁ a₂ b p₁ p₂, p₁ ∈ R → p₂ ∈ R →
    IsOrderedPair a₁ b p₁ → IsOrderedPair a₂ b p₂ → a₁ = a₂)   -- 🔒 injective (one-to-one)

/-- ⚖️ Equinumerosity `|x| = |y|` (written `x ≈ y` in Metamath). -/
def Equinumerous (x y : S) : Prop :=
  ∃ R : S, IsBijection R x y

/--
🔒 **Kuratowski ordered pair injectivity:**
if `p` represents both `(a₁, b₁)` and `(a₂, b₂)`, then `a₁ = a₂` and `b₁ = b₂`.
-/
theorem orderedPair_inj
    (hext : ∀ x y : S, (∀ z : S, z ∈ x ↔ z ∈ y) → x = y)
    {a₁ b₁ a₂ b₂ p : S}
    (h₁ : IsOrderedPair a₁ b₁ p) (h₂ : IsOrderedPair a₂ b₂ p) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨s₁, s₂, hs₁, hs₂, hp₁⟩ := h₁
  obtain ⟨t₁, t₂, ht₁, ht₂, hp₂⟩ := h₂
  -- Helper: `{x} = {y}` implies `x = y`
  have sing_inj : ∀ {x y s t : S}, IsSingleton x s → IsSingleton y t → s = t → x = y := by
    intro x y s t hx hy hst
    exact (hy x).mp (hst ▸ (hx x).mpr rfl)
  -- Helper: `{x} = {y, z}` implies `x = y` and `x = z`
  have sing_eq_pair : ∀ {x y z s t : S}, IsSingleton x s → IsUnorderedPair y z t → s = t → y = x ∧ z = x := by
    intro x y z s t hx hyz hst
    exact ⟨(hx y).mp (hst.symm ▸ (hyz y).mpr (Or.inl rfl)),
           (hx z).mp (hst.symm ▸ (hyz z).mpr (Or.inr rfl))⟩
  -- Step 1: prove `a₁ = a₂`
  have ha : a₁ = a₂ := by
    have hs₁p : s₁ ∈ p := (hp₁ s₁).mpr (Or.inl rfl)
    cases (hp₂ s₁).mp hs₁p with
    | inl hst => exact sing_inj hs₁ ht₁ hst
    | inr hst => exact (sing_eq_pair hs₁ ht₂ hst).1.symm
  -- Step 2: prove `b₁ = b₂`
  refine ⟨ha, ?_⟩
  by_cases hab : a₁ = b₁
  · subst hab
    have hs₁₂ : s₁ = s₂ := hext s₁ s₂ fun z => by
      rw [hs₁, hs₂]; exact ⟨fun h => Or.inl h, fun h => h.elim id id⟩
    have ht₂p : t₂ ∈ p := (hp₂ t₂).mpr (Or.inr rfl)
    have ht₂s₁ : t₂ = s₁ := by
      cases (hp₁ t₂).mp ht₂p with
      | inl h => exact h
      | inr h => exact h.trans hs₁₂.symm
    exact (sing_eq_pair hs₁ ht₂ ht₂s₁.symm).2.symm
  · have hs₂p : s₂ ∈ p := (hp₁ s₂).mpr (Or.inr rfl)
    have hs₂_eq_t₂ : s₂ = t₂ := by
      cases (hp₂ s₂).mp hs₂p with
      | inl hs₂t₁ =>
        have hb₁t₁ : b₁ ∈ t₁ := hs₂t₁ ▸ (hs₂ b₁).mpr (Or.inr rfl)
        have hb₁a₂ : b₁ = a₂ := (ht₁ b₁).mp hb₁t₁
        exact False.elim (hab (ha.trans hb₁a₂.symm))
      | inr h => exact h
    have hb₁t₂ : b₁ ∈ t₂ := hs₂_eq_t₂ ▸ (hs₂ b₁).mpr (Or.inr rfl)
    cases (ht₂ b₁).mp hb₁t₂ with
    | inl hba₂ => exact False.elim (hab (ha.trans hba₂.symm))
    | inr h => exact h

/-! ### ✏️ Notation support (activate with `open SetTheory`) -/

/-- 📂 Subset notation: `x ⊆' y` -/
scoped infix:50 " ⊆' " => Subset

/-- ⚖️ Equinumerosity notation: `x ≈' y` (same as `|x| = |y|`, or `x ≈ y` in Metamath) -/
scoped infix:50 " ≈' " => Equinumerous

/-- 📦 Powerset relation notation: `p =ₚ 𝒫 x` means `p` is the powerset of `x` -/
scoped notation:50 p:51 " =ₚ " "𝒫 " x:51 => IsPowerset x p

/-- 🧺 Union relation notation: `u =ᵤ ⋃ x` means `u` is the union of `x` -/
scoped notation:50 u:51 " =ᵤ " "⋃ " x:51 => IsUnion x u

/-- 👯 Unordered pair relation notation: `p =₂ {a, b}` -/
scoped notation:50 p:51 " =₂ " "{" a ", " b "}" => IsUnorderedPair a b p

/-- 🎯 Singleton relation notation: `s =₁ {a}` -/
scoped notation:50 s:51 " =₁ " "{" a "}" => IsSingleton a s

end SetTheory
