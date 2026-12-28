-- Sum.Lex N N is `{0, 1, 2, ..., 0, 1, 2, ...}`.
--    in this example can construct Acc for second 0 from first 0?
-- Sum.Lex N Z is `{0, 1, 2, ..., ..., -1, 0, 1, 2, ...}`.
--    in this example can construct Acc for second 0 from first 0?

/-!
# Accessibility (`Acc`) for `Sum.Lex ℕ ℕ` vs `Sum.Lex ℕ ℤ`

Recall:
  inductive Acc {α : Sort u} (r : α → α → Prop) : α → Prop where
    | intro (x : α) (h : (y : α) → r y x → Acc r y) : Acc r x

`Sum.Lex` has three constructors:
  - `Sum.Lex.inl h`   : `inl a₁ < inl a₂` when `a₁ < a₂`
  - `Sum.Lex.inr h`   : `inr b₁ < inr b₂` when `b₁ < b₂`
  - `Sum.Lex.sep a b` : `inl a  < inr b`  always
-/

-- ============================================================================
-- PART 1: Sum.Lex ℕ ℕ   ({0_L, 1_L, 2_L, ..., 0_R, 1_R, 2_R, ...})
-- ============================================================================
namespace LexNN

/-- The lexicographic order on `ℕ ⊕ ℕ`. -/
abbrev r : ℕ ⊕ ℕ → ℕ ⊕ ℕ → Prop := Sum.Lex (· < ·) (· < ·)

/-- Base case: `0_L` has nothing smaller than it, so `h` is vacuous. -/
def acc_inl0 : Acc r (Sum.inl 0) :=
  Acc.intro _ fun _ hy => by
    cases hy with
    | inl h => exact absurd h (Nat.not_lt_zero _)

/-- Every `n_L` on the left side is accessible (built starting from `acc_inl0`). -/
def acc_inl : (n : ℕ) → Acc r (Sum.inl n)
  | 0 => acc_inl0
  | n + 1 =>
    Acc.intro _ fun _ hy => by
      cases hy with
      | inl h =>
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
        | inl hlt => exact (acc_inl n).inv (Sum.Lex.inl hlt)
        | inr heq => exact heq ▸ acc_inl n

/--
Proof that the second `0` (`0_R = Sum.inr 0`) is accessible (`Acc`).
-/
def acc_inr0 : Acc r (Sum.inr 0) :=
  Acc.intro (Sum.inr 0) fun y hy => by
    -- `y`  : the number before 0_R, some googol number
    cases hy with
    | sep a _ => -- XXX: Crux, from 0_R - down - no where to go, THEREFORE very first jump must land on some number in the first list. THE a is THAT googol number
      -- the _ is our 0_R number

      -- Case 1: The player jumped into the FIRST list, landing on `y = Sum.inl a`.
      -- `a` is whatever number they picked (could be `5`, or a googol `10^100`).
      -- We answer with `acc_inl a`: from `a`, you can only count down at most `a`
      -- steps before hitting `0_L` and stopping.
      exact acc_inl a
    | inr h =>
      -- Case 2: The player tried to stay in the SECOND list, jumping to some `Sum.inr b`
      -- with proof `h : b < 0`.
      -- There is NO natural number smaller than `0`!
      -- So `h` is impossible, and this case vanishes by contradiction.
      exact absurd h (Nat.not_lt_zero _)

/-- Extensible: every `m_R` on the right side is accessible too! -/
def acc_inr : (m : ℕ) → Acc r (Sum.inr m)
  | 0 => acc_inr0
  | m + 1 =>
    Acc.intro _ fun _ hy => by
      cases hy with
      | sep a _ => exact acc_inl a
      | inr h =>
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
        | inl hlt => exact (acc_inr m).inv (Sum.Lex.inr hlt)
        | inr heq => exact heq ▸ acc_inr m

/-- Therefore `Sum.Lex ℕ ℕ` is completely well-founded. -/
def wf : WellFounded r :=
  ⟨fun
    | Sum.inl n => acc_inl n
    | Sum.inr m => acc_inr m⟩

#check acc_inl0 -- Acc r (Sum.inl 0)
#check acc_inr0 -- Acc r (Sum.inr 0)
#check wf -- WellFounded r

end LexNN

-- ============================================================================
-- PART 2: Sum.Lex ℕ ℤ   ({0_L, 1_L, 2_L, ..., ..., -2_R, -1_R, 0_R, 1_R, ...})
-- ============================================================================
namespace LexNZ

/-- The lexicographic order on `ℕ ⊕ ℤ`. -/
abbrev r : ℕ ⊕ ℤ → ℕ ⊕ ℤ → Prop := Sum.Lex (· < ·) (· < ·)

/-- The left side (`ℕ`) is STILL accessible, just like before. -/
def acc_inl : (n : ℕ) → Acc r (Sum.inl n)
  | 0 =>
    Acc.intro _ fun _ hy => by
      cases hy with
      | inl h => exact absurd h (Nat.not_lt_zero _)
  | n + 1 =>
    Acc.intro _ fun _ hy => by
      cases hy with
      | inl h =>
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
        | inl hlt => exact (acc_inl n).inv (Sum.Lex.inl hlt)
        | inr heq => exact heq ▸ acc_inl n

/--
NO element on the right side (`ℤ`) is accessible!

Because `z - 1 < z`, if `inr z` were accessible, we could keep stepping
down forever: `0_R > -1_R > -2_R > -3_R > ...`, contradicting that `Acc`
only allows finite descending paths.
-/
theorem not_acc_inr : ∀ z : ℤ, ¬ Acc r (Sum.inr z) := by
  suffices ∀ x : ℕ ⊕ ℤ, Acc r x → ∀ z : ℤ, x = Sum.inr z → False by
    intro z hacc
    exact this (Sum.inr z) hacc z rfl
  intro x hacc
  induction hacc with
  | intro _ _ ih =>
    intro z hx
    subst hx
    have hlt : z - 1 < z := by omega
    exact ih (Sum.inr (z - 1)) (Sum.Lex.inr hlt) (z - 1) rfl

/-- Specifically, `0_R = Sum.inr 0` is NOT accessible. -/
theorem not_acc_inr0 : ¬ Acc r (Sum.inr 0) := not_acc_inr 0

/-- Therefore `Sum.Lex ℕ ℤ` is NOT well-founded. -/
theorem not_wf : ¬ WellFounded r := fun hwf => not_acc_inr0 (hwf.apply (Sum.inr 0))

#check acc_inl 0 -- Acc r (Sum.inl 0)   (left side IS accessible)
#check not_acc_inr0 -- ¬ Acc r (Sum.inr 0) (second 0 is NOT accessible)
#check not_wf -- ¬ WellFounded r

end LexNZ
