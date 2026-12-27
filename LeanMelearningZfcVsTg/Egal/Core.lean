import LeanMelearningZfcVsTg.Formalizations.Signatures
import LeanMelearningZfcVsTg.Basic.Closure
import LeanMelearningZfcVsTg.Basic.Predicates

universe u

open scoped SetTheory

namespace SetTheory
variable {S : Type u} [Membership S S]

/-! ### 🔗 Brown & Pąk §4: First-order vs. Higher-order equivalences in `EgalHOTG` -/

/-- Internal helper: `set_ext` in `↔` form for `EgalHOTG`. -/
theorem EgalHOTG.ext_iff (h : EgalHOTG S) {x y : S}
    (hxy : ∀ z : S, z ∈ x ↔ z ∈ y) : x = y :=
  h.set_ext x y (fun z hz => (hxy z).mp hz) (fun z hz => (hxy z).mpr hz)

/-- Internal helper: unordered pair constructor in `EgalHOTG`. -/
noncomputable def EgalHOTG.upair (h : EgalHOTG S) (a b : S) : S := by
  classical
  let e := h.Empty
  let p₁ := h.Power e
  let p₂ := h.Power p₁
  exact h.Repl p₂ (fun z => if z = e then a else b)

theorem EgalHOTG.upair_spec (h : EgalHOTG S) (a b x : S) :
    x ∈ h.upair a b ↔ x = a ∨ x = b := by
  classical
  have hp₁_iff : ∀ y : S, y ∈ h.Power h.Empty ↔ y = h.Empty := by
    intro y
    rw [h.power_eq]
    constructor
    · intro hye
      exact h.ext_iff fun z => ⟨fun hz => False.elim (h.empty_ax ⟨z, hye z hz⟩),
                                fun hz => False.elim (h.empty_ax ⟨z, hz⟩)⟩
    · rintro rfl z hz
      exact False.elim (h.empty_ax ⟨z, hz⟩)
  have hp₂_iff : ∀ y : S, y ∈ h.Power (h.Power h.Empty) ↔ y = h.Empty ∨ y = h.Power h.Empty := by
    intro y
    rw [h.power_eq]
    constructor
    · intro hyp₁
      by_cases hey : h.Empty ∈ y
      · refine Or.inr (h.ext_iff fun z => ⟨fun hz => hyp₁ z hz, fun hz => ?_⟩)
        exact ((hp₁_iff z).mp hz) ▸ hey
      · refine Or.inl (h.ext_iff fun z => ⟨fun hz => ?_, fun hz => False.elim (h.empty_ax ⟨z, hz⟩)⟩)
        have hze : z = h.Empty := (hp₁_iff z).mp (hyp₁ z hz)
        exact False.elim (hey (hze ▸ hz))
    · rintro (rfl | rfl) z hz
      · exact False.elim (h.empty_ax ⟨z, hz⟩)
      · exact hz
  have hne : h.Power h.Empty ≠ h.Empty := fun heq => by
    have hmem : h.Empty ∈ h.Power h.Empty := (hp₁_iff h.Empty).mpr rfl
    rw [heq] at hmem
    exact h.empty_ax ⟨h.Empty, hmem⟩
  change x ∈ h.Repl (h.Power (h.Power h.Empty)) (fun z => if z = h.Empty then a else b) ↔ x = a ∨ x = b
  rw [h.repl_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    cases (hp₂_iff z).mp hz with
    | inl hze => left; simp [hze]
    | inr hzp₁ => right; simp [hzp₁, hne]
  · rintro (rfl | rfl)
    · exact ⟨h.Empty, (hp₂_iff h.Empty).mpr (Or.inl rfl), by simp⟩
    · exact ⟨h.Power h.Empty, (hp₂_iff (h.Power h.Empty)).mpr (Or.inr rfl), by simp [hne]⟩

/-- Internal helper: Kuratowski ordered pair constructor in `EgalHOTG`. -/
noncomputable def EgalHOTG.opair (h : EgalHOTG S) (a b : S) : S :=
  h.upair (h.upair a a) (h.upair a b)

theorem EgalHOTG.opair_spec (h : EgalHOTG S) (a b : S) :
    IsOrderedPair a b (h.opair a b) :=
  ⟨h.upair a a, h.upair a b,
    fun x => by rw [h.upair_spec]; exact ⟨fun hx => hx.elim id id, Or.inl⟩,
    fun x => h.upair_spec a b x,
    fun x => h.upair_spec (h.upair a a) (h.upair a b) x⟩

/--
⚖️ **Brown & Pąk §4:**
In `EgalHOTG`, first-order equinumerosity (`X ≈' Y` via a set of Kuratowski pairs)
is **equivalent** to higher-order equinumerosity (`EquinumerousHO X Y` via `f : S → S`).
-/
theorem EgalHOTG.equip_iff_equipHO (h : EgalHOTG S) (X Y : S) :
    X ≈' Y ↔ EquinumerousHO X Y := by
  have hext : ∀ x y : S, (∀ z : S, z ∈ x ↔ z ∈ y) → x = y := fun _ _ hxy => h.ext_iff hxy
  constructor
  · rintro ⟨R, hpairR, htot, hfun, hsurj, hinj⟩
    let f : S → S := fun u => h.Eps (fun w => ∃ p ∈ R, IsOrderedPair u w p)
    have hf_graph : ∀ u ∈ X, ∃ p ∈ R, IsOrderedPair u (f u) p := by
      intro u hu
      obtain ⟨w, _, p, hpR, hop⟩ := htot u hu
      exact h.eps_spec (fun w => ∃ p ∈ R, IsOrderedPair u w p) w ⟨p, hpR, hop⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨p, hpR, hop⟩ := hf_graph u hu
      obtain ⟨a, _, b, hbY, hop'⟩ := hpairR p hpR
      obtain ⟨_, hfb⟩ := orderedPair_inj hext hop hop'
      exact hfb ▸ hbY
    · intro u hu v hv hfeq
      obtain ⟨p₁, hp₁R, hop₁⟩ := hf_graph u hu
      obtain ⟨p₂, hp₂R, hop₂⟩ := hf_graph v hv
      exact hinj u v (f u) p₁ p₂ hp₁R hp₂R hop₁ (hfeq ▸ hop₂)
    · intro w hw
      obtain ⟨u, huX, p, hpR, hop⟩ := hsurj w hw
      obtain ⟨p', hp'R, hop'⟩ := hf_graph u huX
      exact ⟨u, huX, hfun u (f u) w p' p hp'R hpR hop' hop⟩
  · rintro ⟨f, hmap, hinj, hsurj⟩
    let R := h.Repl X (fun a => h.opair a (f a))
    refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hpR
      obtain ⟨a, haX, rfl⟩ := (h.repl_eq X (fun a => h.opair a (f a)) p).mp hpR
      exact ⟨a, haX, f a, hmap a haX, h.opair_spec a (f a)⟩
    · intro a haX
      exact ⟨f a, hmap a haX, h.opair a (f a),
        (h.repl_eq X (fun a => h.opair a (f a)) (h.opair a (f a))).mpr ⟨a, haX, rfl⟩,
        h.opair_spec a (f a)⟩
    · intro a b₁ b₂ p₁ p₂ hp₁R hp₂R hop₁ hop₂
      obtain ⟨a₁, _, rfl⟩ := (h.repl_eq X (fun a => h.opair a (f a)) p₁).mp hp₁R
      obtain ⟨a₂, _, rfl⟩ := (h.repl_eq X (fun a => h.opair a (f a)) p₂).mp hp₂R
      obtain ⟨ha₁, hb₁⟩ := orderedPair_inj hext hop₁ (h.opair_spec a₁ (f a₁))
      obtain ⟨ha₂, hb₂⟩ := orderedPair_inj hext hop₂ (h.opair_spec a₂ (f a₂))
      rw [hb₁, hb₂, ← ha₁, ← ha₂]
    · intro b hbY
      obtain ⟨a, haX, rfl⟩ := hsurj b hbY
      exact ⟨a, haX, h.opair a (f a),
        (h.repl_eq X (fun a => h.opair a (f a)) (h.opair a (f a))).mpr ⟨a, haX, rfl⟩,
        h.opair_spec a (f a)⟩
    · intro a₁ a₂ b p₁ p₂ hp₁R hp₂R hop₁ hop₂
      obtain ⟨x₁, hx₁X, rfl⟩ := (h.repl_eq X (fun a => h.opair a (f a)) p₁).mp hp₁R
      obtain ⟨x₂, hx₂X, rfl⟩ := (h.repl_eq X (fun a => h.opair a (f a)) p₂).mp hp₂R
      obtain ⟨h₁a, h₁b⟩ := orderedPair_inj hext hop₁ (h.opair_spec x₁ (f x₁))
      obtain ⟨h₂a, h₂b⟩ := orderedPair_inj hext hop₂ (h.opair_spec x₂ (f x₂))
      rw [h₁a, h₂a]
      exact hinj x₁ hx₁X x₂ hx₂X (h₁b.symm.trans h₂b)

/--
🏛️ **Brown & Pąk §4:**
Every higher-order `ZF_closed` set in `EgalHOTG` is also `ZF_closed` in Mizar's first-order sense.
-/
theorem EgalHOTG.zfClosed_HO_to_FO (h : EgalHOTG S) {U : S} (hZF : IsZFClosedHO U) :
    IsZFClosedFO U := by
  have hext : ∀ x y : S, (∀ z : S, z ∈ x ↔ z ∈ y) → x = y := fun _ _ hxy => h.ext_iff hxy
  refine ⟨hZF.2.1, ?_⟩
  intro A hAU f hpairf htotf hfunf
  let F : S → S := fun a => h.Eps (fun X => ∃ p ∈ f, IsOrderedPair a X p)
  have hF_graph : ∀ a ∈ A, ∃ p ∈ f, IsOrderedPair a (F a) p := by
    intro a haA
    obtain ⟨b, _, p, hpf, hop⟩ := htotf a haA
    exact h.eps_spec (fun X => ∃ p ∈ f, IsOrderedPair a X p) b ⟨p, hpf, hop⟩
  have hF_mem : ∀ a ∈ A, F a ∈ U := by
    intro a haA
    obtain ⟨p, hpf, hop⟩ := hF_graph a haA
    obtain ⟨x, _, b, hbU, hop'⟩ := hpairf p hpf
    obtain ⟨_, hb⟩ := orderedPair_inj hext hop hop'
    exact hb ▸ hbU
  obtain ⟨R, hR, hRU⟩ := hZF.2.2 A hAU F hF_mem
  obtain ⟨W, hW, hWU⟩ := hZF.1 R hRU
  refine ⟨W, hWU, fun w => ?_⟩
  rw [hW]
  constructor
  · rintro ⟨X, hXR, hwX⟩
    obtain ⟨a, haA, rfl⟩ := (hR X).mp hXR
    exact ⟨a, haA, F a, hF_mem a haA, hF_graph a haA, hwX⟩
  · rintro ⟨a, haA, X, _, ⟨p, hpf, hop⟩, hwX⟩
    obtain ⟨p', hp'f, hop'⟩ := hF_graph a haA
    have hXeq : F a = X := hfunf a (F a) X p' p hp'f hpf hop' hop
    exact ⟨X, (hR X).mpr ⟨a, haA, hXeq.symm⟩, hwX⟩


end SetTheory
