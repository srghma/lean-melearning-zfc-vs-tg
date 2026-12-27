import LeanMelearningZfcVsTg.Egal.Basics
import LeanMelearningZfcVsTg.Egal.WellOrdering
import LeanMelearningZfcVsTg.Egal.Core
import LeanMelearningZfcVsTg.Formalizations.Signatures
import LeanMelearningZfcVsTg.Basic.Closure

universe u

open scoped SetTheory

namespace SetTheory
open Classical

namespace EgalHOTG
variable {S : Type u} [Membership S S]

theorem R_mem_univ (h : EgalHOTG S) {U : S} (tr : IsTransSet U) (zf : IsZFClosedHO U) (x : S) :
    x ∈ U → h.R x ∈ U := by
  refine h.in_ind (fun x => x ∈ U → h.R x ∈ U) (fun x ih xU => ?_) x
  have pw : ∀ a ∈ U, h.Power a ∈ U := fun a aU => by
    obtain ⟨p, pp, pU⟩ := zf.2.1 a aU
    have : p = h.Power a := h.ext_iff fun z => (pp z).trans (h.power_eq _ _).symm
    exact this ▸ pU
  let F : S → S := fun y => if y ∈ x then h.Power (h.R y) else x
  obtain ⟨Q, hQ, QU⟩ := zf.2.2 x xU F fun y yx => by
    simp only [F, ite_eq_left yx]; exact pw _ (ih y yx (tr x xU y yx))
  obtain ⟨w, ww, wU⟩ := zf.1 Q QU
  have : w = h.R x := h.ext_iff fun z => by
    rw [ww, h.mem_R]
    constructor
    · rintro ⟨Y, YQ, zY⟩
      obtain ⟨y, yx, rfl⟩ := (hQ Y).mp YQ
      simp only [F, ite_eq_left yx] at zY
      exact ⟨y, yx, (h.power_eq _ _).mp zY⟩
    · rintro ⟨y, yx, zy⟩
      exact ⟨h.Power (h.R y), (hQ _).mpr ⟨y, yx, by simp only [F, ite_eq_left yx]⟩,
        (h.power_eq _ _).mpr zy⟩
  exact this ▸ wU

/-- A subset of a universe `U` either belongs to `U` or is equinumerous with `U`. -/
theorem univ_size (h : EgalHOTG S) {U : S} (tr : IsTransSet U) (zf : IsZFClosedHO U)
    {X : S} (XU : Subset X U) : EquinumerousHO X U ∨ X ∈ U := by
  by_cases nX : X ∈ U
  · exact Or.inr nX
  refine Or.inl ?_
  have : Nonempty S := ⟨h.Empty⟩
  obtain ⟨w, wwf, wtri⟩ := exists_wellOrder S
  -- order sets by level first, then by the arbitrary well-order
  let lex := Prod.lex ⟨_, h.wf_mem⟩ ⟨w, wwf⟩
  let lt : S → S → Prop := fun a b => lex.rel (h.R a, a) (h.R b, b)
  have ltwf : WellFounded lt := InvImage.wf (fun a => (h.R a, a)) lex.wf
  have tri : ∀ a b, lt a b ∨ a = b ∨ lt b a := by
    intro a b
    rcases h.R_tri a b with k | k | k
    · exact Or.inl (Prod.Lex.left _ _ k)
    · rcases wtri a b with m | m | m
      · refine Or.inl ?_
        show Prod.Lex _ _ (h.R a, a) (h.R b, b)
        rw [k]; exact Prod.Lex.right _ m
      · exact Or.inr (Or.inl m)
      · refine Or.inr (Or.inr ?_)
        show Prod.Lex _ _ (h.R b, b) (h.R a, a)
        rw [k]; exact Prod.Lex.right _ m
    · exact Or.inr (Or.inr (Prod.Lex.left _ _ k))
  have below : ∀ a b, lt a b → Subset a (h.R b) := by
    intro a b k z za
    have hz := h.sub_R a z za
    have : ∀ p q : S × S, Prod.Lex (fun a b : S => a ∈ b) w p q → p.1 ∈ q.1 ∨ p.1 = q.1 := by
      intro p q m
      cases m with
      | inl m => exact Or.inl m
      | inr m => exact Or.inr m.1
    rcases this _ _ k with m | m
    · exact h.R_mono (show h.R a ∈ h.R b from m) z hz
    · have e : h.R a = h.R b := m
      exact e ▸ hz
  -- recursively choose a new element of `X` for every `b`
  let f : S → S := ltwf.fix fun b ih =>
    epsilon fun x => x ∈ X ∧ ∀ a, a ∈ U → ∀ k : lt a b, ih a k ≠ x
  have f_eq : ∀ b, f b = epsilon fun x => x ∈ X ∧ ∀ a, a ∈ U → lt a b → f a ≠ x :=
    fun b => WellFounded.fix_eq _ _ b
  have fspec : ∀ b, b ∈ U → f b ∈ X ∧ ∀ a, a ∈ U → lt a b → f a ≠ f b := by
    intro b
    refine ltwf.induction (C := fun b => b ∈ U → f b ∈ X ∧ ∀ a, a ∈ U → lt a b → f a ≠ f b)
      b (fun b ih bU => ?_)
    have ex : ∃ x, x ∈ X ∧ ∀ a, a ∈ U → lt a b → f a ≠ x := by
      apply Classical.byContradiction
      intro no
      apply nX
      obtain ⟨p, pp, pU⟩ := zf.2.1 _ (h.R_mem_univ tr zf b bU)
      have inD : ∀ a, lt a b → a ∈ p := fun a k => (pp a).mpr (below a b k)
      -- the predecessors of `b`, as a set in `U`
      obtain ⟨q, qq, qU⟩ := zf.2.1 p pU
      let D := h.toSep p (fun a => lt a b)
      have memD : ∀ a, a ∈ D ↔ a ∈ p ∧ lt a b := h.mem_toSep p _
      have DU : D ∈ U := tr q qU D ((qq D).mpr fun a k => ((memD a).mp k).1)
      have fX : ∀ a ∈ D, f a ∈ X := fun a aD => by
        have k := ((memD a).mp aD).2
        have aU : a ∈ U := tr p pU a ((memD a).mp aD).1
        exact (ih a k aU).1
      obtain ⟨I, hI, IU⟩ := zf.2.2 D DU f (fun a aD => XU _ (fX a aD))
      have : I = X := h.ext_iff fun x => by
        rw [hI]
        constructor
        · rintro ⟨a, aD, rfl⟩; exact fX a aD
        · intro xX
          apply Classical.byContradiction
          intro nx
          exact no ⟨x, xX, fun a _ k e => nx ⟨a, (memD a).mpr ⟨inD a k, k⟩, e.symm⟩⟩
      exact this ▸ IU
    rw [f_eq b]
    exact epsilon_spec ex
  have inj : ∀ a, a ∈ U → ∀ b, b ∈ U → f a = f b → a = b := by
    intro a aU b bU e
    rcases tri a b with k | k | k
    · exact ((fspec b bU).2 a aU k e).elim
    · exact k
    · exact ((fspec a aU).2 b bU k e.symm).elim
  -- Schröder–Bernstein for `f : U → X` and the inclusion `X ⊆ U`
  let C : S → Prop := fun y => ∀ P : S → Prop,
    (∀ u, u ∈ U → u ∉ X → P u) → (∀ u, u ∈ U → P u → P (f u)) → P y
  have Cbase : ∀ u, u ∈ U → u ∉ X → C u := fun u a b P p _ => p u a b
  have Cstep : ∀ u, u ∈ U → C u → C (f u) := fun u a c P p q => q u a (c P p q)
  have Cinv : ∀ y, C y → (y ∈ U ∧ y ∉ X) ∨ ∃ u, u ∈ U ∧ C u ∧ f u = y := by
    intro y c
    refine (c (fun y => C y ∧ ((y ∈ U ∧ y ∉ X) ∨ ∃ u, u ∈ U ∧ C u ∧ f u = y)) ?_ ?_).2
    · exact fun u a b => ⟨Cbase u a b, Or.inl ⟨a, b⟩⟩
    · exact fun u a k => ⟨Cstep u a k.1, Or.inr ⟨u, a, k.1, rfl⟩⟩
  let g : S → S := fun u => if C u then f u else u
  have gX : ∀ u, u ∈ U → g u ∈ X := by
    intro u uU
    by_cases c : C u
    · simp only [g, ite_eq_left c]; exact (fspec u uU).1
    · simp only [g, ite_eq_right c]
      exact Classical.byContradiction fun n => c (Cbase u uU n)
  have ginj : ∀ a, a ∈ U → ∀ b, b ∈ U → g a = g b → a = b := by
    intro a aU b bU e
    by_cases ca : C a <;> by_cases cb : C b <;> simp only [g, ca, cb, ite_true, ite_false] at e
    · exact inj a aU b bU e
    · exact (cb (e ▸ Cstep a aU ca)).elim
    · exact (ca (e.symm ▸ Cstep b bU cb)).elim
    · exact e
  have gsurj : ∀ x, x ∈ X → ∃ u, u ∈ U ∧ g u = x := by
    intro x xX
    by_cases c : C x
    · rcases Cinv x c with ⟨_, n⟩ | ⟨u, uU, cu, e⟩
      · exact (n xX).elim
      · exact ⟨u, uU, by simp only [g, ite_eq_left cu]; exact e⟩
    · exact ⟨x, XU x xX, by simp only [g, ite_eq_right c]⟩
  let inv : S → S := fun x => epsilon fun u => u ∈ U ∧ g u = x
  have inv_spec : ∀ x ∈ X, inv x ∈ U ∧ g (inv x) = x := fun x xX => epsilon_spec (gsurj x xX)
  refine ⟨inv, fun x xX => (inv_spec x xX).1, fun a aX b bX e => ?_, fun u uU => ?_⟩
  · rw [← (inv_spec a aX).2, ← (inv_spec b bX).2, e]
  · have k := inv_spec (g u) (gX u uU)
    exact ⟨g u, gX u uU, ginj _ k.1 u uU k.2⟩

/-- Brown & Pąk Theorem 5.5: Egal HOTG proves Tarski's Axiom A. -/
theorem tarskiA (h : EgalHOTG S) : EgalTarskiA_HO S := by
  intro N
  have tr := h.univOf_trans N
  have zf := h.univOf_zfClosed N
  have pw : ∀ X ∈ h.UnivOf N, h.Power X ∈ h.UnivOf N := fun X XU => by
    obtain ⟨p, pp, pU⟩ := zf.2.1 X XU
    have : p = h.Power X := h.ext_iff fun z => (pp z).trans (h.power_eq _ _).symm
    exact this ▸ pU
  refine ⟨h.UnivOf N, h.univOf_in N, fun X XU Y YX => ?_, fun X XU => ?_,
    fun X XU => h.univ_size tr zf XU⟩
  · exact tr _ (pw X XU) Y ((h.power_eq _ _).mpr YX)
  · exact ⟨h.Power X, pw X XU, fun Y YX => (h.power_eq _ _).mpr YX⟩

end EgalHOTG

end SetTheory
