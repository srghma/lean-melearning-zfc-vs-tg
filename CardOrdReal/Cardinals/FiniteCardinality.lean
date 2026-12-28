/-!
# FiniteCardinality

Finite type cardinality reasoning, inspired by `tchajed/cardinality` (Coq).

Unlike `MiniMathlibCardinal` (which uses `Quotient (Type u)` for *all* cardinals),
here we define `HasCard α n := Nonempty (α ≃ Fin n)` and prove:
- Pigeonhole principle (`Fin m` injects into `Fin n` implies `m ≤ n`)
- Uniqueness of finite cardinality (`HasCard α m → HasCard α n → m = n`)
- Additivity (`HasCard α m → HasCard β n → HasCard (α ⊕ β) (m + n)`)
-/

namespace FiniteCardinality

/-- Minimal equivalence (bijection with explicit inverse). -/
structure Equiv (α : Type _) (β : Type _) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

infixl:25 " ≃ " => Equiv

def Equiv.symm {α β} (e : α ≃ β) : β ≃ α :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

def Equiv.trans {α β γ} (e₁ : α ≃ β) (e₂ : β ≃ γ) : α ≃ γ :=
  ⟨fun x => e₂.toFun (e₁.toFun x),
   fun z => e₁.invFun (e₂.invFun z),
   fun x => by simp [e₂.left_inv, e₁.left_inv],
   fun z => by simp [e₁.right_inv, e₂.right_inv]⟩

/-- `α` has finite cardinality `n` iff it is in bijection with `Fin n`. -/
def HasCard (α : Type _) (n : Nat) : Prop :=
  Nonempty (α ≃ Fin n)

/-- Injectivity helper. -/
def Injective {α β : Type _} (f : α → β) : Prop :=
  ∀ x y, f x = f y → x = y

/-- **Pigeonhole Principle**: if `f : Fin m → Fin n` is injective, then `m ≤ n`. -/
theorem fin_inj_le : ∀ {m n : Nat} (f : Fin m → Fin n), Injective f → m ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.succ_pos m⟩)
  | m + 1, n + 1, f, hf => by
    -- Remove `last` element `⟨m, _⟩` by redirecting any hit on `⟨n, _⟩` to `f last`.
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let lastVal : Fin (n + 1) := f last
    let g : Fin m → Fin n := fun i =>
      let y := f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩
      if h : y.val = n then
        -- since `y ≠ lastVal` (by injectivity), `lastVal.val < n`
        have hne : lastVal.val ≠ n := fun heq => by
          have : y = lastVal := Fin.ext (h.trans heq.symm)
          have hi : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩ : Fin (m + 1)) = last :=
            hf _ _ this
          have := congrArg Fin.val hi
          exact Nat.ne_of_lt i.isLt this
        ⟨lastVal.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp lastVal.isLt) hne⟩
      else
        ⟨y.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp y.isLt) h⟩
    have hg : Injective g := by
      intro i₁ i₂ heq
      have hval := congrArg Fin.val heq
      dsimp only [g] at hval
      by_cases h1 : (f ⟨i₁.val, Nat.lt_trans i₁.isLt (Nat.lt_succ_self m)⟩).val = n <;>
      by_cases h2 : (f ⟨i₂.val, Nat.lt_trans i₂.isLt (Nat.lt_succ_self m)⟩).val = n
      · simp only [h1, h2, dite_true] at hval
        have hi := hf _ _ (Fin.ext (h1.trans h2.symm))
        exact Fin.ext (by simpa using congrArg Fin.val hi)
      · simp only [h1, h2, dite_true, dite_false] at hval
        have hi := hf _ _ (Fin.ext hval.symm)
        have := congrArg Fin.val hi
        exact absurd this (Nat.ne_of_lt i₂.isLt)
      · simp only [h1, h2, dite_true, dite_false] at hval
        have hi := hf _ _ (Fin.ext hval)
        have := congrArg Fin.val hi
        exact absurd this (Nat.ne_of_lt i₁.isLt)
      · simp only [h1, h2, dite_false] at hval
        have hi := hf _ _ (Fin.ext hval)
        exact Fin.ext (by simpa using congrArg Fin.val hi)
    exact Nat.succ_le_succ (fin_inj_le g hg)

/-- **Uniqueness of finite cardinality**. -/
theorem hasCard_unique {α : Type _} {m n : Nat} (hm : HasCard α m) (hn : HasCard α n) :
    m = n := by
  obtain ⟨em⟩ := hm
  obtain ⟨en⟩ := hn
  have e₁ : Fin m ≃ Fin n := em.symm.trans en
  have h1 : m ≤ n := fin_inj_le e₁.toFun fun x y h => by
    have := congrArg e₁.invFun h
    simpa [e₁.left_inv] using this
  have h2 : n ≤ m := fin_inj_le e₁.invFun fun x y h => by
    have := congrArg e₁.toFun h
    simpa [e₁.right_inv] using this
  exact Nat.le_antisymm h1 h2

/-- Disjoint union of `Fin m` and `Fin n` is equivalent to `Fin (m + n)`. -/
def finSumEquiv (m n : Nat) : (Fin m ⊕ Fin n) ≃ Fin (m + n) where
  toFun
    | .inl i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩
    | .inr j => ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩
  invFun k :=
    if h : k.val < m then .inl ⟨k.val, h⟩
    else .inr ⟨k.val - m, by omega⟩
  left_inv
    | .inl i => by simp [i.isLt]
    | .inr j => by
      have : ¬ (m + j.val < m) := by omega
      simp [this]
  right_inv k := by
    by_cases h : k.val < m
    · simp [h]
    · simp [h]; apply Fin.ext; dsimp; omega

/-- Additivity of finite cardinality: `#(α ⊕ β) = m + n`. -/
theorem hasCard_sum {α β : Type _} {m n : Nat} (hm : HasCard α m) (hn : HasCard β n) :
    HasCard (α ⊕ β) (m + n) := by
  obtain ⟨em⟩ := hm
  obtain ⟨en⟩ := hn
  refine ⟨Equiv.trans ?_ (finSumEquiv m n)⟩
  exact
    { toFun := fun | .inl a => .inl (em.toFun a) | .inr b => .inr (en.toFun b)
      invFun := fun | .inl i => .inl (em.invFun i) | .inr j => .inr (en.invFun j)
      left_inv := fun | .inl a => by simp [em.left_inv] | .inr b => by simp [en.left_inv]
      right_inv := fun | .inl i => by simp [em.right_inv] | .inr j => by simp [en.right_inv] }

end FiniteCardinality
