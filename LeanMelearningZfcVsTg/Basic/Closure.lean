import LeanMelearningZfcVsTg.Basic.Predicates

universe u

open scoped SetTheory

namespace SetTheory
variable {S : Type u} [Membership S S]

/-! ### 🧬 Shared helper predicates from Brown & Pąk ("A Tale of Two Set Theories", arXiv:1907.08368) -/

/-- 🔁 Membership induction (`In_ind`), used in Egal & Coq `verimath/set` instead of Regularity. -/
def InInduction (S : Type u) [Membership S S] : Prop :=
  ∀ P : S → Prop, (∀ X : S, (∀ x ∈ X, P x) → P X) → ∀ X : S, P X

/-- ✅ `In_ind` directly implies the Regularity (Foundation) axiom (classically). -/
theorem regularity_of_InInd {S : Type u} [Membership S S] (hInd : InInduction S) :
    ∀ x : S, (∃ y : S, y ∈ x) → ∃ y ∈ x, ∀ z ∈ x, z ∉ y := by
  intro x hne
  apply Classical.byContradiction
  intro hno
  have hmem : ∀ a : S, a ∉ x := hInd (fun a => a ∉ x) fun a ih ha =>
    hno ⟨a, ha, fun z hzx hza => ih z hza hzx⟩
  obtain ⟨y, hy⟩ := hne
  exact hmem y hy

/-- 🌊 Transitive set (`TransSet` / `epsilon-transitive`): every member of a member is a member. -/
def IsTransSet (U : S) : Prop :=
  ∀ X ∈ U, X ⊆' U

/-- 🧺 Closure under unary union (`Union_closed` / `union-closed`). -/
def IsUnionClosed (U : S) : Prop :=
  ∀ X ∈ U, ∃ u : S, u =ᵤ ⋃ X ∧ u ∈ U

/-- 📦 Closure under powersets (`Power_closed` / `power-closed`). -/
def IsPowerClosed (U : S) : Prop :=
  ∀ X ∈ U, ∃ p : S, p =ₚ 𝒫 X ∧ p ∈ U

/--
🔄 Higher-order closure under replacement (`Repl_closed` in Egal / Felix):
quantifies over ambient Lean functions `F : S → S`.
-/
def IsReplClosedHO (U : S) : Prop :=
  ∀ X ∈ U, ∀ F : S → S, (∀ x ∈ X, F x ∈ U) →
    ∃ R : S, (∀ y : S, y ∈ R ↔ ∃ x ∈ X, y = F x) ∧ R ∈ U

/-- 🏛️ `ZF_closed` in Egal's higher-order sense. -/
def IsZFClosedHO (U : S) : Prop :=
  IsUnionClosed U ∧ IsPowerClosed U ∧ IsReplClosedHO U

/--
🧩 `FamUnion-closed` in Mizar's first-order sense (Brown & Pąk §4 & §6):
`f` is a set of Kuratowski pairs representing a function `A → U`, and `⋃ rng f ∈ U`.
-/
def IsFamUnionClosedFO (U : S) : Prop :=
  ∀ A ∈ U, ∀ f : S,
    (∀ p ∈ f, ∃ a ∈ A, ∃ b ∈ U, IsOrderedPair a b p) →
    (∀ a ∈ A, ∃ b ∈ U, ∃ p ∈ f, IsOrderedPair a b p) →
    (∀ a b₁ b₂ p₁ p₂, p₁ ∈ f → p₂ ∈ f →
      IsOrderedPair a b₁ p₁ → IsOrderedPair a b₂ p₂ → b₁ = b₂) →
    ∃ W ∈ U, ∀ w : S, w ∈ W ↔ ∃ a ∈ A, ∃ X ∈ U, (∃ p ∈ f, IsOrderedPair a X p) ∧ w ∈ X

/-- 🏛️ `ZF_closed` in Mizar's first-order sense (`power-closed` + `FamUnion-closed`). -/
def IsZFClosedFO (U : S) : Prop :=
  IsPowerClosed U ∧ IsFamUnionClosedFO U

/-- 🌌 A Grothendieck universe in Egal's sense (transitive + higher-order `ZF_closed`). -/
def IsGrothendieckUniverseHO (U : S) : Prop :=
  IsTransSet U ∧ IsZFClosedHO U

/-- 🌌 A Grothendieck universe in Mizar's sense (transitive + first-order `ZF_closed`). -/
def IsGrothendieckUniverseFO (U : S) : Prop :=
  IsTransSet U ∧ IsZFClosedFO U

/-- 🔁 Higher-order bijection `bij X Y f` (Egal, Brown & Pąk §4). -/
def IsBijectionHO (X Y : S) (f : S → S) : Prop :=
  (∀ u ∈ X, f u ∈ Y) ∧
  (∀ u ∈ X, ∀ v ∈ X, f u = f v → u = v) ∧
  (∀ w ∈ Y, ∃ u ∈ X, f u = w)

/-- ⚖️ Higher-order equinumerosity using `f : S → S`. -/
def EquinumerousHO (X Y : S) : Prop :=
  ∃ f : S → S, IsBijectionHO X Y f


end SetTheory
