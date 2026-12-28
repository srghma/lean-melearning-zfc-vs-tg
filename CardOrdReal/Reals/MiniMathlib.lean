/-!
# MiniMathlibReal

A standalone (zero-Mathlib) mirror of `Mathlib.Basic.Real.Basic`.
Constructs `Real` (`ℝ`) as the quotient of Cauchy sequences of rationals
(`Rat`, from Lean 4 core) by the equivalence relation `LimZero (f - g)`.
-/

namespace MiniReal

/-- Absolute value on Lean 4 core `Rat`. -/
def qabs (q : Rat) : Rat :=
  if q < 0 then -q else q

/-- A sequence `f : Nat → Rat` is Cauchy if for every `ε > 0`,
there exists `N` such that `∀ n ≥ N, |f n - f N| < ε`.
(Matches `Mathlib`'s `IsCauSeq abs f`.) -/
def IsCauSeq (f : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → qabs (f n - f N) < ε

/-- Bundled Cauchy sequence of rationals. -/
structure CauSeq where
  val : Nat → Rat
  isCau : IsCauSeq val

namespace CauSeq

/-- Sequence converging to `0`. -/
def LimZero (f : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → qabs (f n) < ε

/-- Equivalence relation on Cauchy sequences: `f ≈ g ↔ LimZero (f - g)`. -/
instance setoid : Setoid CauSeq where
  r f g := LimZero (fun n => f.val n - g.val n)
  iseqv :=
    ⟨by
        intro f ε hε
        refine ⟨0, fun n _ => ?_⟩
        show qabs (f.val n - f.val n) < ε
        unfold qabs
        grind,
     by
        intro f g h ε hε
        obtain ⟨N, hN⟩ := h ε hε
        refine ⟨N, fun n hn => ?_⟩
        have hfg := hN n hn
        change qabs (g.val n - f.val n) < ε
        change qabs (f.val n - g.val n) < ε at hfg
        unfold qabs at hfg ⊢
        grind,
     by
        intro f g k hfg hgk ε hε
        have hε2 : 0 < ε / 2 := by grind
        obtain ⟨N1, h1⟩ := hfg (ε / 2) hε2
        obtain ⟨N2, h2⟩ := hgk (ε / 2) hε2
        refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
        have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
        have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
        have ha := h1 n hn1
        have hb := h2 n hn2
        change qabs (f.val n - k.val n) < ε
        change qabs (f.val n - g.val n) < ε / 2 at ha
        change qabs (g.val n - k.val n) < ε / 2 at hb
        unfold qabs at ha hb ⊢
        grind⟩

/-- Constant Cauchy sequence for a rational number. -/
def const (q : Rat) : CauSeq where
  val _ := q
  isCau ε hε := ⟨0, fun _ _ => by
    unfold qabs
    grind⟩

/-- Pointwise addition of Cauchy sequences (zero `sorry`s!). -/
def add (f g : CauSeq) : CauSeq where
  val n := f.val n + g.val n
  isCau ε hε := by
    have hε4 : 0 < ε / 4 := by grind
    obtain ⟨N1, h1⟩ := f.isCau (ε / 4) hε4
    obtain ⟨N2, h2⟩ := g.isCau (ε / 4) hε4
    let M := Nat.max N1 N2
    refine ⟨M, fun n hn => ?_⟩
    have hM1 : N1 ≤ M := Nat.le_max_left _ _
    have hM2 : N2 ≤ M := Nat.le_max_right _ _
    have ha := h1 n (Nat.le_trans hM1 hn)
    have hb := h1 M hM1
    have hc := h2 n (Nat.le_trans hM2 hn)
    have hd := h2 M hM2
    unfold qabs at ha hb hc hd ⊢
    grind

/-- Pointwise negation of a Cauchy sequence. -/
def neg (f : CauSeq) : CauSeq where
  val n := -f.val n
  isCau ε hε := by
    obtain ⟨N, hN⟩ := f.isCau ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    unfold qabs at h ⊢
    grind

end CauSeq

/-- `Real` (`ℝ`): Cauchy completion of `ℚ`, mirroring `Mathlib.Basic.Real.Basic`. -/
structure Real where
  ofCauchy ::
  cauchy : Quotient CauSeq.setoid

notation "ℝ" => Real

namespace Real

def mk (f : CauSeq) : ℝ := ⟨Quotient.mk CauSeq.setoid f⟩

def ofRat (q : Rat) : ℝ := mk (CauSeq.const q)

def zero : ℝ := ofRat 0
def one : ℝ := ofRat 1

instance : Zero ℝ := ⟨zero⟩
instance : One ℝ := ⟨one⟩

def add (x y : ℝ) : ℝ :=
  ⟨Quotient.lift₂ (fun f g => Quotient.mk CauSeq.setoid (CauSeq.add f g))
    (fun f₁ g₁ f₂ g₂ hf hg => Quotient.sound fun ε hε => by
      have hε2 : 0 < ε / 2 := by grind
      obtain ⟨N1, h1⟩ := hf (ε / 2) hε2
      obtain ⟨N2, h2⟩ := hg (ε / 2) hε2
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      have ha := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have hb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
      change qabs ((f₁.val n + g₁.val n) - (f₂.val n + g₂.val n)) < ε
      unfold qabs at ha hb ⊢
      grind)
    x.cauchy y.cauchy⟩

def neg (x : ℝ) : ℝ :=
  ⟨Quotient.lift (fun f => Quotient.mk CauSeq.setoid (CauSeq.neg f))
    (fun f₁ f₂ hf => Quotient.sound fun ε hε => by
      obtain ⟨N, hN⟩ := hf ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h := hN n hn
      change qabs (-f₁.val n - -f₂.val n) < ε
      unfold qabs at h ⊢
      grind)
    x.cauchy⟩

def sub (x y : ℝ) : ℝ := add x (neg y)

instance : Add ℝ := ⟨add⟩
instance : Neg ℝ := ⟨neg⟩
instance : Sub ℝ := ⟨sub⟩

theorem add_comm (x y : ℝ) : x + y = y + x := by
  cases x with | ofCauchy a =>
  cases y with | ofCauchy b =>
  apply congrArg Real.ofCauchy
  refine Quotient.inductionOn₂ a b fun f g => ?_
  apply Quotient.sound
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  change qabs ((f.val n + g.val n) - (g.val n + f.val n)) < ε
  unfold qabs
  grind

theorem add_neg_cancel (x : ℝ) : x + -x = 0 := by
  cases x with | ofCauchy a =>
  apply congrArg Real.ofCauchy
  refine Quotient.inductionOn a fun f => ?_
  apply Quotient.sound
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  change qabs ((f.val n + -f.val n) - 0) < ε
  unfold qabs
  grind

/-- Positive real: eventually strictly bounded below by some positive rational. -/
def Pos (x : ℝ) : Prop :=
  Quotient.lift (fun f => ∃ ε : Rat, 0 < ε ∧ ∃ N : Nat, ∀ n, N ≤ n → ε < f.val n)
    (fun f g hfg => propext
      ⟨fun ⟨ε, hε, N1, h1⟩ => by
          have hε2 : 0 < ε / 2 := by grind
          obtain ⟨N2, h2⟩ := hfg (ε / 2) hε2
          refine ⟨ε / 2, hε2, Nat.max N1 N2, fun n hn => ?_⟩
          have ha := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
          have hb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
          unfold qabs at hb
          grind,
       fun ⟨ε, hε, N1, h1⟩ => by
          have hε2 : 0 < ε / 2 := by grind
          obtain ⟨N2, h2⟩ := hfg (ε / 2) hε2
          refine ⟨ε / 2, hε2, Nat.max N1 N2, fun n hn => ?_⟩
          have ha := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
          have hb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
          unfold qabs at hb
          grind⟩)
    x.cauchy

/-- Order on `ℝ`: `x ≤ y ↔ ¬ Pos (x - y)` (equivalently `y - x` is nonnegative). -/
def le (x y : ℝ) : Prop := ¬ Pos (x - y)
def lt (x y : ℝ) : Prop := Pos (y - x)

end Real

end MiniReal
