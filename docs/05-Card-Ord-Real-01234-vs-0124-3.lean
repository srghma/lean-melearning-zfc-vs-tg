-- using lean mathlib , write code for lean live , show that sets {0,1,2,3,4....} and {0,1,2,4....3} have same cardinality but different ordinalities

module

import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic

open Cardinal Ordinal

/-! ### 1. Define the two ordered sequences as distinct types 📦 -/

/-- `{0, 1, 2, 3, 4, ...}` 🔢 -/
structure Seq1 where
  val : ℕ

/-- `{0, 1, 2, 4, ..., 3}` 🔀 -/
structure Seq2 where
  val : ℕ

-- Allow writing numeric literals like `0`, `1`, `2`, `3`, `4` as `Seq1` or `Seq2`. ✨
instance (n : ℕ) : OfNat Seq1 n := ⟨⟨n⟩⟩
instance (n : ℕ) : OfNat Seq2 n := ⟨⟨n⟩⟩

-- Standard `<` on `Seq1`: 0 < 1 < 2 < 3 < 4 < ... ➡️
instance : LT Seq1 where
  lt a b := a.val < b.val

-- Reordered `<` on `Seq2`: 0 < 1 < 2 < 4 < ... < 3 ↪️
instance : LT Seq2 where
  lt a b :=
    if a.val = 3 then
      False
    else if b.val = 3 then
      True
    else
      a.val < b.val

-- Make `<` decidable so we can test concrete examples with `decide`. ✅
instance : DecidableRel ((· < ·) : Seq1 → Seq1 → Prop) := fun a b =>
  inferInstanceAs (Decidable (a.val < b.val))

instance : DecidableRel ((· < ·) : Seq2 → Seq2 → Prop) := fun a b =>
  inferInstanceAs (Decidable
    (if a.val = 3 then
       False
     else if b.val = 3 then
       True
     else
       a.val < b.val))

-- Quick sanity checks using real `<` notation: 🧪
example : (2 : Seq1) < 3 := by decide
example : (3 : Seq1) < 4 := by decide

example : (2 : Seq2) < 4 := by decide
example : (4 : Seq2) < 3 := by decide
example : (100 : Seq2) < 3 := by decide
example : ¬((3 : Seq2) < 4) := by decide

/-! ### 2. Show both are well-orders 📐 -/

instance : IsWellOrder Seq1 (· < ·) where
  trichotomous a b hab hba := by
    cases a with
    | mk a =>
      cases b with
      | mk b =>
        change ¬ a < b at hab
        change ¬ b < a at hba
        congr 1
        omega
  wf := InvImage.wf Seq1.val wellFounded_lt

instance : IsWellOrder Seq2 (· < ·) where
  trichotomous a b hab hba := by
    cases a with
    | mk a =>
      cases b with
      | mk b =>
        change ¬(if a = 3 then
                   False
                 else if b = 3 then
                   True
                 else
                   a < b)
          at hab
        change ¬(if b = 3 then
                   False
                 else if a = 3 then
                   True
                 else
                   b < a)
          at hba
        congr 1
        split_ifs at hab hba <;> simp_all
        omega
  wf := by
    have acc_ne_three : ∀ n, n ≠ 3 → Acc ((· < ·) : Seq2 → Seq2 → Prop) (Seq2.mk n) := fun n =>
      Nat.strongRecOn n fun k ih hk =>
        Acc.intro (Seq2.mk k) fun c hc => by
          change
              (if c.val = 3 then
                 False
               else if k = 3 then
                 True
               else
                 c.val < k)
            at hc
          by_cases hc3 : c.val = 3
          · simp [hc3] at hc
          · simp [hc3, hk] at hc
            exact ih c.val hc hc3
    refine ⟨fun a => ?_⟩
    cases a with
    | mk n =>
      by_cases hn : n = 3
      · subst hn
        refine Acc.intro (Seq2.mk 3) fun b hb => ?_
        change
            (if b.val = 3 then
               False
             else if 3 = 3 then
               True
             else
               b.val < 3)
          at hb
        have hb3 : b.val ≠ 3 := by intro h; simp [h] at hb
        exact acc_ne_three b.val hb3
      · exact acc_ne_three n hn

/-- The empty relation on `Unit` (always `False`). ∅ -/
abbrev unitLt : Unit → Unit → Prop := fun _ _ => False

#check emptyRelation -- could use this instead

/--
`unitLt` (always `False`) is a well-order on `Unit` because `Unit`
has only one element `()`. 1️⃣
-/
instance : IsWellOrder Unit unitLt where
  -- Trichotomy: given any `a, b : Unit`, both must be `()`, so `a = b`. 🤝
  trichotomous a b _ _ := by cases a; cases b; rfl
  -- Well-foundedness: every `u : Unit` is accessible (`Acc.intro`) because it
  -- has no smaller elements (`h : unitLt _ u` is `False`). 🎯
  wf := ⟨fun u => Acc.intro u fun _ h => False.elim h⟩

/-! ### 3. Same cardinality ⚖️ -/

/-- Explicit bijection between `Seq1` and `Seq2`. 🔄 -/
def seqBijection : Seq1 ≃ Seq2 where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

/--
Two types connected by a bijection (`Equiv`) have the same cardinality.
`Cardinal.mk_congr` turns `seqBijection : Seq1 ≃ Seq2` into `#Seq1 = #Seq2`. ♾️
-/
theorem same_cardinality : #Seq1 = #Seq2 := Cardinal.mk_congr seqBijection

/--
`Seq1` is in bijection with `ℕ` (via `Seq1.val` and `Seq1.mk`), so
1. `Cardinal.mk_congr` rewrites `#Seq1` to `#ℕ`, and
2. `Cardinal.mk_nat` rewrites `#ℕ` to `ℵ₀`. 🔢➡️ℵ₀
-/
theorem seq1_card : #Seq1 = ℵ₀ := by
  rw [Cardinal.mk_congr ⟨Seq1.val, Seq1.mk, fun _ => rfl, fun _ => rfl⟩, Cardinal.mk_nat]

/--
Since `#Seq1 = #Seq2` (using `←` to rewrite `#Seq2` to `#Seq1`) and
`#Seq1 = ℵ₀`, we also have `#Seq2 = ℵ₀`. ✅
-/
theorem seq2_card : #Seq2 = ℵ₀ := by rw [← same_cardinality, seq1_card] -- reusing

/-! ### 4. Different ordinalities (and their exact values) 📊 -/

/-- `(Seq1, <)` is order-isomorphic to `(ℕ, <)`. 🪞 -/
def seq1Iso : ((· < ·) : Seq1 → Seq1 → Prop) ≃r ((· < ·) : ℕ → ℕ → Prop) where
  toFun x := x.val
  invFun n := ⟨n⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/--
`(Seq2, <)` is order-isomorphic to `(ℕ ⊕ Unit, <)`, where `<` is the
lexicographic order `Sum.Lex`: all elements of `(ℕ, <)` come first,
followed by `Unit` (which corresponds to `3` at the end). 📖
-/
def seq2Iso : ((· < ·) : Seq2 → Seq2 → Prop) ≃r Sum.Lex ((· < ·) : ℕ → ℕ → Prop) unitLt where
  toFun x :=
    if x.val < 3 then
      Sum.inl x.val
    else if x.val = 3 then
      Sum.inr ()
    else
      Sum.inl (x.val - 1)
  invFun
    | Sum.inl k => ⟨if k < 3 then k else k + 1⟩
    | Sum.inr () => ⟨3⟩
  left_inv x := by
    cases x with
    | mk n =>
      dsimp
      split_ifs <;> simp_all
      split_ifs <;> omega
  right_inv y := by
    cases y with
    | inl k =>
      dsimp
      by_cases h : k < 3
      · simp [h]
      · have h1 : ¬ k + 1 < 3 := by omega
        have h2 : k + 1 ≠ 3 := by omega
        simp [h, h1, h2]
    | inr u =>
      cases u
      simp
  map_rel_iff' := by
    intro a b
    change Sum.Lex (· < ·) unitLt
        (if a.val < 3 then
           Sum.inl a.val
         else if a.val = 3 then
           Sum.inr ()
         else
           Sum.inl (a.val - 1))
        (if b.val < 3 then
           Sum.inl b.val
         else if b.val = 3 then
           Sum.inr ()
         else
           Sum.inl (b.val - 1))
      ↔ (if a.val = 3 then
           False
         else if b.val = 3 then
           True
         else
           a.val < b.val)
    split_ifs <;> simp [unitLt] <;> omega

/--
Or we could prove this instead

`(Seq2, <)` is order-isomorphic to `Set.Iio (ω + 1)` (the ordinals `< ω + 1`):
- `n < 3` maps to `(n : Ordinal)`
- `3` maps to `ω` (at the very end!)
- `n > 3` maps to `(n - 1 : Ordinal)`. 🌊
-/
noncomputable def seq2ToOrdIso
    : ((· < ·) : Seq2 → Seq2 → Prop)
      ≃r ((· < ·) : Set.Iio (ω + 1 : Ordinal.{0}) → Set.Iio (ω + 1 : Ordinal.{0}) → Prop) where
  toFun x := sorry
  invFun o := sorry
  left_inv x := sorry
  right_inv o := sorry
  map_rel_iff' := sorry

/-- `(Unit, unitLt)` is order-isomorphic to `(Fin 1, <)`. 1️⃣ -/
def unitFin1Iso : unitLt ≃r ((· < ·) : Fin 1 → Fin 1 → Prop) where
  toFun _ := 0
  invFun _ := ()
  left_inv u := by cases u; rfl
  right_inv i := Subsingleton.elim 0 i
  map_rel_iff' := by intro a b; simp [unitLt]

/-- The ordinality of `{0, 1, 2, 3, 4, ...}` is `ω`. 🌊 -/
theorem ordinal_seq1 : Ordinal.type ((· < ·) : Seq1 → Seq1 → Prop) = ω := by
  -- 1. `Ordinal.type_eq.mpr ⟨seq1Iso⟩`: order-isomorphic sets have the same ordinal type,
  --    so `type (Seq1, <) = type (ℕ, <)`. 🔁
  -- 2. `Ordinal.type_nat_lt`: by theorem, `type (ℕ, <) = ω`. 🌟
  rw [Ordinal.type_eq.mpr ⟨seq1Iso⟩, Ordinal.type_nat_lt]

/-- The ordinality of `{0, 1, 2, 4, ..., 3}` is `ω + 1`. 🌊➕1️⃣ -/
theorem ordinal_seq2 : Ordinal.type ((· < ·) : Seq2 → Seq2 → Prop) = ω + 1 := by
  -- A 1-element well-order (`Unit`) has the same ordinal type as `Fin 1`, which is `1`. 1️⃣
  have hunit : Ordinal.type unitLt = 1 := by
    rw [Ordinal.type_eq.mpr ⟨unitFin1Iso⟩]
    simp only [type_fintype, Fintype.card_unique, Nat.cast_one]
  -- 1. Replace `type (Seq2, <)` with the type of its isomorphic copy `Sum.Lex`. 🔁
  -- 2. `Ordinal.type_sum_lex`: turn the lexicographic sum into ordinal addition. ➕
  -- 3. `Ordinal.type_nat_lt`: replace `type (ℕ, <)` with `ω`. 🌊
  -- 4. `hunit`: replace `type unitLt` with `1`. 1️⃣
  rw [Ordinal.type_eq.mpr ⟨seq2Iso⟩, Ordinal.type_sum_lex, Ordinal.type_nat_lt, hunit]

/--
Therefore, `{0, 1, 2, 3, 4, ...}` and `{0, 1, 2, 4, ..., 3}` have
different ordinalities (`ω ≠ ω + 1`). 🚫
-/
theorem different_ordinality
    : Ordinal.type ((· < ·) : Seq1 → Seq1 → Prop)
      ≠ Ordinal.type ((· < ·) : Seq2 → Seq2 → Prop) := by
  -- Replace the left side with `ω` and the right side with `ω + 1`. 🔄
  rw [ordinal_seq1, ordinal_seq2]
  -- `simp` closes `ω ≠ ω + 1` directly. 🎉
  simp only [ne_eq, left_eq_add, one_ne_zero, not_false_eq_true]

-- or we could say just

/-- Standard order on ℕ: {0, 1, 2, 3, 4, ...} -/
abbrev stdLt : ℕ → ℕ → Prop := (· < ·)

/--
Reordered ℕ: {0, 1, 2, 4, ..., 3}, where `3` is strictly greater
than every other natural number.
-/
def weirdLt (a b : ℕ) : Prop :=
  if a = 3 then
    False
  else if b = 3 then
    True
  else
    a < b

/-- Proof that `weirdLt` is a well-order on `ℕ`. -/
instance : IsWellOrder ℕ weirdLt where
  trichotomous a b := by
    unfold weirdLt
    by_cases ha : a = 3 <;> by_cases hb : b = 3 <;> simp [ha, hb] <;> omega
  wf := by
    -- Every element ≠ 3 is accessible by strong induction on ℕ.
    have acc_ne_three : ∀ n, n ≠ 3 → Acc weirdLt n := fun n =>
      Nat.strongRecOn n fun k ih hk =>
        Acc.intro k fun c hc => by
          unfold weirdLt at hc
          by_cases hc3 : c = 3
          · simp [hc3] at hc
          · simp [hc3, hk] at hc
            exact ih c hc hc3
    -- `3` is then accessible because every predecessor is ≠ 3.
    refine ⟨fun a => ?_⟩
    by_cases ha : a = 3
    · subst ha
      refine Acc.intro 3 fun b hb => ?_
      have hb3 : b ≠ 3 := by unfold weirdLt at hb; simp_all
      exact acc_ne_three b hb3
    · exact acc_ne_three a ha

theorem different_ordinality2 : Ordinal.type stdLt ≠ Ordinal.type weirdLt := by sorry
