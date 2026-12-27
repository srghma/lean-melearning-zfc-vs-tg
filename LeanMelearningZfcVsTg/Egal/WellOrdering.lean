universe u

namespace SetTheory
open Classical

/-! ### Egal HOTG ⇒ Tarski's Axiom A, and the equivalence of the formalizations -/

/-- Zermelo's well-ordering theorem (Lean core has no version without Mathlib). -/
theorem exists_wellOrder (α : Type u) [Nonempty α] :
    ∃ r : α → α → Prop, WellFounded r ∧ ∀ a b, r a b ∨ a = b ∨ r b a := by
  let g : (α → Prop) → α := fun s => epsilon (fun a => ¬ s a)
  have gspec : ∀ s : α → Prop, (∃ a, ¬ s a) → ¬ s (g s) := fun s k => epsilon_spec k
  let succ : (α → Prop) → (α → Prop) := fun s x => s x ∨ x = g s
  let Tow : (α → Prop) → Prop := fun s => ∀ T : (α → Prop) → Prop,
    (∀ s, T s → T (succ s)) →
    (∀ C : (α → Prop) → Prop, (∀ s, C s → T s) → T (fun x => ∃ s, C s ∧ s x)) → T s
  have tsucc : ∀ s, Tow s → Tow (succ s) := fun s hs T a b => a s (hs T a b)
  have tsup : ∀ C : (α → Prop) → Prop, (∀ s, C s → Tow s) → Tow (fun x => ∃ s, C s ∧ s x) :=
    fun C hC T a b => b C (fun s cs => hC s cs T a b)
  have ind : ∀ Q : (α → Prop) → Prop, (∀ s, Tow s → Q s → Q (succ s)) →
      (∀ C : (α → Prop) → Prop, (∀ s, C s → Tow s ∧ Q s) → Q (fun x => ∃ s, C s ∧ s x)) →
      ∀ s, Tow s → Q s := fun Q a b s hs =>
    (hs (fun s => Tow s ∧ Q s) (fun s k => ⟨tsucc s k.1, a s k.1 k.2⟩)
      (fun C k => ⟨tsup C (fun s cs => (k s cs).1), b C k⟩)).2
  have ext : ∀ s t : α → Prop, (∀ x, s x → t x) → (∀ x, t x → s x) → s = t :=
    fun s t a b => funext fun x => propext ⟨a x, b x⟩
  let Extr : (α → Prop) → Prop := fun c => ∀ d, Tow d → (∀ x, d x → c x) →
    ¬ (∀ x, c x → d x) → ∀ x, succ d x → c x
  have cmp : ∀ c, Tow c → Extr c → ∀ d, Tow d → (∀ x, d x → c x) ∨ (∀ x, succ c x → d x) := by
    intro c tc ec
    apply ind
    · intro d td ih
      rcases ih with h1 | h1
      · by_cases h2 : ∀ x, c x → d x
        · have : d = c := ext _ _ h1 h2
          subst this; exact Or.inr fun _ k => k
        · exact Or.inl (ec d td h1 h2)
      · exact Or.inr fun x k => Or.inl (h1 x k)
    · intro C ih
      by_cases h : ∀ s, C s → ∀ x, s x → c x
      · exact Or.inl fun x ⟨s, cs, sx⟩ => h s cs x sx
      · obtain ⟨s, hs⟩ := Classical.not_forall.mp h
        obtain ⟨cs, ns⟩ := Classical.not_imp.mp hs
        rcases (ih s cs).2 with k | k
        · exact (ns k).elim
        · exact Or.inr fun x hx => ⟨s, cs, k x hx⟩
  have allExtr : ∀ c, Tow c → Extr c := by
    apply ind
    · intro c tc ec d td dsub nsub x hx
      rcases cmp c tc ec d td with h1 | h1
      · by_cases h2 : ∀ y, c y → d y
        · have : d = c := ext _ _ h1 h2
          subst this; exact hx
        · exact Or.inl (ec d td h1 h2 x hx)
      · exact (nsub h1).elim
    · intro C ih d td _ nsub x hx
      obtain ⟨e, he⟩ : ∃ e, C e ∧ ¬ ∀ y, e y → d y := by
        apply Classical.byContradiction
        intro no
        refine nsub fun y ⟨e, ce, ey⟩ => Classical.byContradiction fun ny => ?_
        exact no ⟨e, ce, fun k => ny (k y ey)⟩
      obtain ⟨ce, ne⟩ := he
      obtain ⟨te, ee⟩ := ih e ce
      rcases cmp e te ee d td with h1 | h1
      · exact ⟨e, ce, ee d td h1 ne x hx⟩
      · exact (ne fun y ey => h1 y (Or.inl ey)).elim
  -- `seg a`: the largest tower stage that does not contain `a`
  let seg : α → α → Prop := fun a x => ∃ s, (Tow s ∧ ¬ s a) ∧ s x
  have tseg : ∀ a, Tow (seg a) := fun a => tsup _ (fun s k => k.1)
  have nseg : ∀ a, ¬ seg a a := fun a ⟨_, k, sa⟩ => k.2 sa
  have gseg : ∀ a, g (seg a) = a := by
    intro a
    have : succ (seg a) a := by
      apply Classical.byContradiction
      intro no
      have m : seg a (g (seg a)) := ⟨_, ⟨tsucc _ (tseg a), no⟩, Or.inr rfl⟩
      exact gspec (seg a) ⟨a, nseg a⟩ m
    rcases this with k | k
    · exact (nseg a k).elim
    · exact k.symm
  refine ⟨fun a b => seg b a, ⟨fun a => ?_⟩, fun a b => ?_⟩
  · apply Classical.byContradiction
    intro na
    let s : α → Prop := fun x => ∃ t, (Tow t ∧ ∀ y, t y → Acc (fun a b => seg b a) y) ∧ t x
    have ts : Tow s := tsup _ (fun t k => k.1)
    have sacc : ∀ y, s y → Acc (fun a b => seg b a) y := fun y ⟨_, k, ty⟩ => k.2 y ty
    have nacc : ¬ Acc (fun a b => seg b a) (g s) := by
      intro ag
      have sub : ∀ x, succ s x → s x := fun x hx =>
        ⟨succ s, ⟨tsucc _ ts, fun y k => k.elim (sacc y) (fun e => e ▸ ag)⟩, hx⟩
      exact gspec s ⟨a, fun k => na (sacc a k)⟩ (sub _ (Or.inr rfl))
    apply nacc
    refine Acc.intro _ fun b hb => sacc b ?_
    rcases cmp s ts (allExtr s ts) (seg (g s)) (tseg _) with k | k
    · exact k b hb
    · exact (nseg _ (k _ (Or.inr rfl))).elim
  · by_cases h1 : seg b a
    · exact Or.inl h1
    by_cases h2 : seg a b
    · exact Or.inr (Or.inr h2)
    refine Or.inr (Or.inl ?_)
    have e : seg a = seg b := ext _ _
      (fun x hx => ⟨seg a, ⟨tseg a, h2⟩, hx⟩)
      (fun x hx => ⟨seg b, ⟨tseg b, h1⟩, hx⟩)
    rw [← gseg a, ← gseg b, e]


end SetTheory
