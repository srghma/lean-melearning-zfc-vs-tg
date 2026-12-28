-- 1. `Sum.Lex ℕ ℤ` is `{0,1,2,3.....-1,0,1...}` and is not an ordinal, bc fails WellFounded, thus fails IsWellOrder.

--    In general linear-order notation (not ordinals), its order type is written: $$\omega + \zeta = \omega + (\omega^* + \omega)$$ where $\omega^*$ is $\omega$ reversed.

-- 2. By contrast, `Sum.Lex ℕ ℕ` = `{ 0, 1, 2, ..., 0, 1, 2, ... }` has no infinite descending chain, so it IS an ordinal: `ω+ω=ω⋅2`

-- > eli5 why {0,1,2,3.....-1,0,1...} is not wellFounded, but { 0, 1, 2, ..., 0, 1, 2, ... } is? WellFounded means all elements are accessible through all elements (does it imply that there is a (or maybe many) minimal element?). so why the 0 from Z is NOT accessible from 0 from N `{[0],1,2,3.....-1,[0],1...}` but 0 from N is accessible from 0 from N { [0], 1, 2, ..., [0], 1, 2, ... }?

-- 1. No, Acc does not mean "can reach x from 0". It means
--   If I drop you on this element and you walk downward (to smaller elements), you are guaranteed to stop in finitely many steps.

-- 2. You can jump back in `Sum.Lex N Z`

-- > why I can jump? why this jump is finite? If I am in a second 0 in  {0, 1, 2, ..., 0, 1, 2, ...} and I do 1 step back - where a appear?
-- You will appear in SOME number in first N

-- ==========

-- ℕ ⊕ₗ ℕ → has LinearOrder, WellFoundedLT, and IsWellOrder (· < ·)
-- ℕ ⊕ₗ ℤ → has LinearOrder, does NOT have WellFoundedLT or IsWellOrder (· < ·)

-- class LinearOrder (α : Type u_2) extends PartialOrder α, Min α, Max α, Ord α : Type u_2 where ...
-- class IsLinearOrder (α : Sort u_1) (r : α → α → Prop) extends IsPartialOrder α r, Std.Total r : Prop where ...

import Aesop
import Mathlib.Data.Sum.Order
import Mathlib.Order.RelIso.Basic

/--
* `ℕ` represents $\omega$
* `ℤ` represents $\zeta$
* `ℕᵒᵈ` (the order dual of `ℕ`, with `<` reversed) represents $\omega^*$

So $\omega + \zeta = \omega + (\omega^* + \omega)$ is stated as an order isomorphism:
$$\text{Sum.Lex } \mathbb{N}\ \mathbb{Z} \;\simeq_r\; \text{Sum.Lex } \mathbb{N}\ (\text{Sum.Lex } \mathbb{N}^{\text{od}}\ \mathbb{N})$$

`ζ ≅ ω* + ω`:
`ℤ` is order-isomorphic to `Sum.Lex ℕᵒᵈ ℕ`:
- Negative integers `Int.negSucc k` (`-1, -2, -3, ...`) map to `inl (toDual k)`
  in reversed order (`... < toDual 2 < toDual 1 < toDual 0`).
- Non-negative integers `Int.ofNat n` (`0, 1, 2, ...`) map to `inr n`
  in usual order (`0 < 1 < 2 < ...`). 🔁
-/
def zetaIso
    : ((· < ·) : ℤ → ℤ → Prop)
      ≃r Sum.Lex ((· < ·) : ℕᵒᵈ → ℕᵒᵈ → Prop) ((· < ·) : ℕ → ℕ → Prop) where
  toFun
    | Int.negSucc k => Sum.inl (OrderDual.toDual k)
    | Int.ofNat n => Sum.inr n
  invFun
    | Sum.inl k => Int.negSucc (OrderDual.ofDual k)
    | Sum.inr n => Int.ofNat n
  left_inv z := by cases z <;> rfl
  right_inv x := by cases x <;> rfl
  map_rel_iff' := by
    intro a b
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n => simp -- `m < n ↔ m < n` 🔢
      | negSucc k =>
        grind only [= Equiv.coe_fn_mk, = Function.LeftInverse.eq_1, ← Sum.lex_inr_inl,
          = Sum.lex_inr_inr, #6191, #efe0, #adb5, #7041] -- `ofNat m < negSucc k` is `False` 🚫
    | negSucc k =>
      cases b with
      | ofNat n =>
        -- `negSucc k < ofNat n` is `True` ✅
        aesop?
      | negSucc j =>
        -- `-(k+1) < -(j+1) ↔ j < k ↔ toDual k < toDual j` 🔄
        simp only [Int.ofNat_eq_natCast, Equiv.coe_fn_mk, Sum.lex_inl_inl,
          OrderDual.toDual_lt_toDual]
        omega

/--
`ω + ζ ≅ ω + (ω* + ω)`:
Keep `ℕ` (`ω`) unchanged on the left, and apply `zetaIso` (`ζ ≅ ω* + ω`) on the right. 🔗
-/
def omegaPlusZetaIso
    : Sum.Lex ((· < ·) : ℕ → ℕ → Prop) ((· < ·) : ℤ → ℤ → Prop) ≃r Sum.Lex ((· < ·) : ℕ → ℕ → Prop)
      (Sum.Lex ((· < ·) : ℕᵒᵈ → ℕᵒᵈ → Prop) ((· < ·) : ℕ → ℕ → Prop)) where
  toFun
    | Sum.inl n => Sum.inl n
    | Sum.inr z => Sum.inr (zetaIso z)
  invFun
    | Sum.inl n => Sum.inl n
    | Sum.inr x => Sum.inr (zetaIso.symm x)
  left_inv x := by
    cases x with
    | inl n => rfl
    | inr z => simp
  right_inv y := by
    cases y with
    | inl n => rfl
    | inr x => simp
  map_rel_iff' := by
    intro a b
    cases a with
    | inl m =>
      cases b with
      | inl n => simp
      | inr z => simp
    | inr z =>
      cases b with
      | inl n => simp
      | inr w => aesop?

/-- Bonus: `Sum.Lex ℕ ℤ` is NOT well-founded (so it is NOT an ordinal). ❌ -/
theorem sum_lex_nat_int_not_well_founded
    : ¬ WellFounded (Sum.Lex ((· < ·) : ℕ → ℕ → Prop) ((· < ·) : ℤ → ℤ → Prop)) := by
  intro hwf
  -- No element of the form `Sum.inr z` can be accessible, because `Sum.inr (z - 1)` is below it.
  have bad
      : ∀ x,
        Acc (Sum.Lex ((· < ·) : ℕ → ℕ → Prop) ((· < ·) : ℤ → ℤ → Prop)) x
          → ∀ z : ℤ, x = Sum.inr z → False := by
    intro x hacc
    induction hacc with
    | intro y _ ih =>
      intro z hy
      subst hy
      exact ih (Sum.inr (z - 1)) (Sum.Lex.inr (by omega)) (z - 1) rfl
  exact bad (Sum.inr 0) (hwf.apply (Sum.inr 0)) 0 rfl
