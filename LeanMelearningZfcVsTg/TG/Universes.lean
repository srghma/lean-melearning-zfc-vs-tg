import LeanMelearningZfcVsTg.TG.Core
import LeanMelearningZfcVsTg.Formalizations.Signatures
import LeanMelearningZfcVsTg.Basic.Closure

universe u

open scoped SetTheory

namespace SetTheory
open Classical
variable {S : Type u} [Membership S S]

/-! ### Tarski's axiom ⇒ every set lies in a Grothendieck universe -/

namespace TG
variable (t : TG S) [Nonempty S]

theorem exists_universe (t : TG S) [Nonempty S] (N : S) :
    ∃ V : S, N ∈ V ∧ IsGrothendieckUniverseHO V := by
  let h := t.toCoreZF
  -- a transitive set containing N
  let c : Nat → S := fun n => Nat.rec (h.sing N) (fun _ x => h.uni x) n
  obtain ⟨r, hr⟩ := t.natRange c
  let T := h.uni r
  have Ttr : IsTransSet T := fun y hy z hz => by
    obtain ⟨a, ar, ya⟩ := h.mem_uni.mp hy
    obtain ⟨n, rfl⟩ := (hr a).mp ar
    exact h.mem_uni.mpr ⟨c (n+1), (hr _).mpr ⟨n+1, rfl⟩, h.mem_uni.mpr ⟨y, ya, hz⟩⟩
  have NT : N ∈ T := h.mem_uni.mpr ⟨c 0, (hr _).mpr ⟨0, rfl⟩, h.mem_sing.mpr rfl⟩
  obtain ⟨u, Tu, hsub, hpow, hcard⟩ := t.tarski T
  have Tsub : Subset T u := fun y hy => hsub T Tu y (Ttr y hy)
  have pow_u : ∀ x ∈ u, t.pow x ∈ u := fun x hx => by
    obtain ⟨p, pp, pu⟩ := hpow x hx
    have : p = t.pow x := h.extensionality _ _ fun z => (pp z).trans t.mem_pow.symm
    exact this ▸ pu
  -- the value of the set-function `q` at `a`
  let val : S → S → S := fun q a =>
    if k : ∃ b, ∃ p ∈ q, IsOrderedPair a b p then choose k else t.e
  have val_eq : ∀ q a b p, p ∈ q → IsOrderedPair a b p →
      (∀ b' p', p' ∈ q → IsOrderedPair a b' p' → b' = b) → val q a = b := by
    intro q a b p pq o fn
    have k : ∃ b, ∃ p ∈ q, IsOrderedPair a b p := ⟨b, p, pq, o⟩
    simp only [val, dif_pos k]
    obtain ⟨p', pq', o'⟩ := choose_spec k
    exact fn _ _ pq' o'
  -- Cantor: an image of a member of `u`, lying inside `u`, is a member of `u`
  have small : ∀ A ∈ u, ∀ (F : S → S) (R : S), Subset R u →
      (∀ y ∈ R, ∃ a ∈ A, y = F a) → R ∈ u := by
    intro A Au F R Ru cov
    rcases hcard R Ru with ⟨B, _, _, fn, surj, _⟩ | k
    · exfalso
      let g : S → S := fun a => val B (F a)
      have onto : ∀ w ∈ u, ∃ a ∈ A, g a = w := by
        intro w wu
        obtain ⟨y, yR, p, pB, o⟩ := surj w wu
        obtain ⟨a, aA, rfl⟩ := cov y yR
        exact ⟨a, aA, val_eq _ _ _ p pB o fun b' p' pB' o' => fn _ _ _ _ _ pB' pB o' o⟩
      let D := h.sep A (fun a => a ∉ g a)
      have Du : D ∈ u := hsub A Au D fun z hz => (h.mem_sep.mp hz).1
      obtain ⟨a, aA, ga⟩ := onto D Du
      have iff : a ∈ D ↔ a ∉ D := by
        constructor
        · intro k; have := (h.mem_sep.mp k).2; rwa [ga] at this
        · intro k; exact h.mem_sep.mpr ⟨aA, by rw [ga]; exact k⟩
      have nD : a ∉ D := fun k => iff.mp k k
      exact nD (iff.mpr nD)
    · exact k
  -- the largest transitive part of `u`
  let V := h.sep u (fun x => ∃ s, IsTransSet s ∧ x ∈ s ∧ Subset s u)
  have inV : ∀ x s, x ∈ u → IsTransSet s → x ∈ s → Subset s u → x ∈ V :=
    fun x s a b c d => h.mem_sep.mpr ⟨a, s, b, c, d⟩
  have Vtr : IsTransSet V := by
    intro x xV z zx
    obtain ⟨_, s, st, xs, su⟩ := h.mem_sep.mp xV
    have zs := st x xs z zx
    exact inV z s (su z zs) st zs su
  have pair_u : ∀ a ∈ u, ∀ b ∈ u, h.up a b ∈ u := by
    intro a au b bu
    have eu : t.e ∈ u := hsub T Tu _ fun z hz => (t.not_mem_e z hz).elim
    let F : S → S := fun z => if z = t.e then a else b
    refine small (t.pow (t.pow t.e)) (pow_u _ (pow_u _ eu)) F _ ?_ ?_
    · intro z hz
      rcases h.mem_up.mp hz with rfl | rfl <;> assumption
    · have e1 : t.e ∈ t.pow (t.pow t.e) := t.mem_pow.mpr fun z hz => (t.not_mem_e z hz).elim
      have e2 : t.pow t.e ∈ t.pow (t.pow t.e) := t.mem_pow.mpr fun _ k => k
      have ne : t.pow t.e ≠ t.e := fun k =>
        by
          have m : t.e ∈ t.pow t.e := t.mem_pow.mpr fun _ k => k
          rw [k] at m
          exact t.not_mem_e _ m
      intro y hy
      rcases h.mem_up.mp hy with rfl | rfl
      · exact ⟨_, e1, by simp [F]⟩
      · exact ⟨_, e2, by simp [F, ne]⟩
  refine ⟨V, inV N T (Tsub N NT) Ttr NT Tsub, Vtr, ?_, ?_, ?_⟩
  · -- union: the König-style step (regularity of the size of `u`)
    intro X XV
    obtain ⟨Xu, s, st, Xs, su⟩ := h.mem_sep.mp XV
    let W := h.uni X
    have Ws : Subset W s := fun z hz => by
      obtain ⟨y, yX, zy⟩ := h.mem_uni.mp hz
      exact st y (st X Xs y yX) z zy
    have Wu : W ∈ u := by
      rcases hcard W (fun z hz => su z (Ws z hz)) with ⟨B, _, _, fn, surj, _⟩ | k
      · exfalso
        let g : S → S := fun z => val B z
        have miss : ∀ y ∈ X, ∃ w ∈ u, ∀ z ∈ y, w ≠ val (g z) y := by
          intro y yX
          apply Classical.byContradiction
          intro no
          have yu : y ∈ u := su y (st X Xs y yX)
          have uu : u ∈ u := small y yu (fun z => val (g z) y) u (fun _ k => k) (by
            intro w wu
            apply Classical.byContradiction
            intro nz
            exact no ⟨w, wu, fun z zy e => nz ⟨z, zy, e⟩⟩)
          exact h.not_self_mem u uu
        let f : S → S := fun y => if k : y ∈ X then choose (miss y k) else t.e
        have fs : ∀ y ∈ X, f y ∈ u ∧ ∀ z ∈ y, f y ≠ val (g z) y := fun y yX => by
          simp only [f, dif_pos yX]; exact choose_spec (miss y yX)
        let G := h.img (fun y => h.op y (f y)) X
        have Gu : G ∈ u := by
          refine small X Xu (fun y => h.op y (f y)) G ?_ (fun p hp => h.mem_img.mp hp)
          intro p hp
          obtain ⟨y, yX, rfl⟩ := h.mem_img.mp hp
          have yu : y ∈ u := su y (st X Xs y yX)
          exact pair_u _ (pair_u _ yu _ yu) _ (pair_u _ yu _ (fs y yX).1)
        obtain ⟨z, zW, p, pB, o⟩ := surj G Gu
        have gz : g z = G := val_eq _ _ _ p pB o fun b' p' pB' o' => fn _ _ _ _ _ pB' pB o' o
        obtain ⟨y, yX, zy⟩ := h.mem_uni.mp zW
        apply (fs y yX).2 z zy
        rw [gz]
        refine (val_eq G y (f y) (h.op y (f y)) (h.mem_img.mpr ⟨y, yX, rfl⟩) (h.op_spec _ _) ?_).symm
        intro b' p' p'G o'
        obtain ⟨y', _, rfl⟩ := h.mem_img.mp p'G
        obtain ⟨a1, b1⟩ := orderedPair_inj h.extensionality o' (h.op_spec _ _)
        rw [b1, ← a1]
      · exact k
    refine ⟨W, fun z => h.mem_uni, inV W (h.bun s (h.sing W)) Wu ?_ ?_ ?_⟩
    · intro a ha z hz
      apply h.mem_bun.mpr; left
      rcases h.mem_bun.mp ha with ha | ha
      · exact st a ha z hz
      · cases h.mem_sing.mp ha; exact Ws z hz
    · exact h.mem_bun.mpr (Or.inr (h.mem_sing.mpr rfl))
    · intro a ha
      rcases h.mem_bun.mp ha with ha | ha
      · exact su a ha
      · cases h.mem_sing.mp ha; exact Wu
  · -- powerset
    intro X XV
    obtain ⟨Xu, s, st, Xs, su⟩ := h.mem_sep.mp XV
    let P := t.pow X
    have Pu : P ∈ u := pow_u X Xu
    have Ps : ∀ a ∈ P, Subset a s := fun a ha z hz => st X Xs z (t.mem_pow.mp ha z hz)
    refine ⟨P, fun _ => t.mem_pow, inV P (h.bun (h.bun s P) (h.sing P)) Pu ?_ ?_ ?_⟩
    · intro a ha z hz
      rcases h.mem_bun.mp ha with ha | ha
      · rcases h.mem_bun.mp ha with ha | ha
        · exact h.mem_bun.mpr (Or.inl (h.mem_bun.mpr (Or.inl (st a ha z hz))))
        · exact h.mem_bun.mpr (Or.inl (h.mem_bun.mpr (Or.inl (Ps a ha z hz))))
      · cases h.mem_sing.mp ha
        exact h.mem_bun.mpr (Or.inl (h.mem_bun.mpr (Or.inr hz)))
    · exact h.mem_bun.mpr (Or.inr (h.mem_sing.mpr rfl))
    · intro a ha
      rcases h.mem_bun.mp ha with ha | ha
      · rcases h.mem_bun.mp ha with ha | ha
        · exact su a ha
        · exact hsub X Xu a (t.mem_pow.mp ha)
      · cases h.mem_sing.mp ha; exact Pu
  · -- replacement
    intro X XV F FV
    obtain ⟨Xu, _⟩ := h.mem_sep.mp XV
    let R := h.img F X
    have Ru : R ∈ u := by
      refine small X Xu F R ?_ (fun y hy => h.mem_img.mp hy)
      intro y hy
      obtain ⟨x, xX, rfl⟩ := h.mem_img.mp hy
      exact (h.mem_sep.mp (FV x xX)).1
    let G : S → S := fun x =>
      if k : x ∈ X then choose (h.mem_sep.mp (FV x k)).2 else t.e
    have Gs : ∀ x ∈ X, IsTransSet (G x) ∧ F x ∈ G x ∧ Subset (G x) u := fun x xX => by
      simp only [G, dif_pos xX]; exact choose_spec (h.mem_sep.mp (FV x xX)).2
    let M := h.uni (h.img G X)
    have memM : ∀ a, a ∈ M ↔ ∃ x ∈ X, a ∈ G x := fun a => by
      constructor
      · intro ha
        obtain ⟨b, hb, ab⟩ := h.mem_uni.mp ha
        obtain ⟨x, xX, rfl⟩ := h.mem_img.mp hb
        exact ⟨x, xX, ab⟩
      · rintro ⟨x, xX, ax⟩
        exact h.mem_uni.mpr ⟨G x, h.mem_img.mpr ⟨x, xX, rfl⟩, ax⟩
    refine ⟨R, fun _ => h.mem_img, inV R (h.bun M (h.sing R)) Ru ?_ ?_ ?_⟩
    · intro a ha z hz
      apply h.mem_bun.mpr; left
      rcases h.mem_bun.mp ha with ha | ha
      · obtain ⟨x, xX, ax⟩ := (memM a).mp ha
        exact (memM z).mpr ⟨x, xX, (Gs x xX).1 a ax z hz⟩
      · cases h.mem_sing.mp ha
        obtain ⟨x, xX, rfl⟩ := h.mem_img.mp hz
        exact (memM _).mpr ⟨x, xX, (Gs x xX).2.1⟩
    · exact h.mem_bun.mpr (Or.inr (h.mem_sing.mpr rfl))
    · intro a ha
      rcases h.mem_bun.mp ha with ha | ha
      · obtain ⟨x, xX, ax⟩ := (memM a).mp ha
        exact (Gs x xX).2.2 a ax
      · cases h.mem_sing.mp ha; exact Ru

/-! ### TG ⇒ Egal HOTG (least universes) and ⇒ the ω-chain -/
theorem exists_least_universe (t : TG S) [Nonempty S] (N : S) :
    ∃ M : S, N ∈ M ∧ IsGrothendieckUniverseHO M ∧
      ∀ W, N ∈ W → IsTransSet W → IsZFClosedHO W → Subset M W := by
  let h := t.toCoreZF
  obtain ⟨V, NV, Vtr, Vu, Vp, Vr⟩ := t.exists_universe N
  let M := h.sep V (fun (x : S) => ∀ (W : S), N ∈ W → IsGrothendieckUniverseHO W → x ∈ W)
  have mem : ∀ x, x ∈ M ↔ x ∈ V ∧ ∀ W, N ∈ W → IsGrothendieckUniverseHO W → x ∈ W :=
    fun x => h.mem_sep
  refine ⟨M, (mem N).mpr ⟨NV, fun _ k _ => k⟩, ⟨?_, ?_, ?_, ?_⟩,
    fun W NW tr zf x xM => ((mem x).mp xM).2 W NW ⟨tr, zf⟩⟩
  · intro x xM z zx
    obtain ⟨xV, xa⟩ := (mem x).mp xM
    exact (mem z).mpr ⟨Vtr x xV z zx, fun W NW g => g.1 x (xa W NW g) z zx⟩
  · intro X XM
    obtain ⟨XV, Xa⟩ := (mem X).mp XM
    refine ⟨h.uni X, fun _ => h.mem_uni, (mem _).mpr ⟨?_, fun W NW g => ?_⟩⟩
    · obtain ⟨w, ww, wV⟩ := Vu X XV
      have : w = h.uni X := h.extensionality _ _ fun z => (ww z).trans h.mem_uni.symm
      exact this ▸ wV
    · obtain ⟨w, ww, wW⟩ := g.2.1 X (Xa W NW g)
      have : w = h.uni X := h.extensionality _ _ fun z => (ww z).trans h.mem_uni.symm
      exact this ▸ wW
  · intro X XM
    obtain ⟨XV, Xa⟩ := (mem X).mp XM
    refine ⟨t.pow X, fun _ => t.mem_pow, (mem _).mpr ⟨?_, fun W NW g => ?_⟩⟩
    · obtain ⟨w, ww, wV⟩ := Vp X XV
      have : w = t.pow X := h.extensionality _ _ fun z => (ww z).trans t.mem_pow.symm
      exact this ▸ wV
    · obtain ⟨w, ww, wW⟩ := g.2.2.1 X (Xa W NW g)
      have : w = t.pow X := h.extensionality _ _ fun z => (ww z).trans t.mem_pow.symm
      exact this ▸ wW
  · intro X XM F FM
    obtain ⟨XV, Xa⟩ := (mem X).mp XM
    refine ⟨h.img F X, fun _ => h.mem_img, (mem _).mpr ⟨?_, fun W NW g => ?_⟩⟩
    · obtain ⟨w, ww, wV⟩ := Vr X XV F (fun x xX => ((mem _).mp (FM x xX)).1)
      have : w = h.img F X := h.extensionality _ _ fun z => (ww z).trans h.mem_img.symm
      exact this ▸ wV
    · obtain ⟨w, ww, wW⟩ := g.2.2.2 X (Xa W NW g) F (fun x xX => ((mem _).mp (FM x xX)).2 W NW g)
      have : w = h.img F X := h.extensionality _ _ fun z => (ww z).trans h.mem_img.symm
      exact this ▸ wW

end TG

end SetTheory
