import LeanMelearningZfcVsTg.Derived.Lemmas
import LeanMelearningZfcVsTg.Formalizations.Signatures
import LeanMelearningZfcVsTg.Basic.Closure

universe u

open scoped SetTheory

namespace SetTheory
variable {S : Type u} [Membership S S]

/-- 🌌 Every `UnivOf N` in `EgalHOTG` is a Grothendieck universe. -/
theorem EgalHOTG.univOf_isGrothendieck (h : EgalHOTG S) (N : S) :
    IsGrothendieckUniverseHO (h.UnivOf N) :=
  ⟨h.univOf_trans N, h.univOf_zfClosed N⟩

/-- 🌌 Every `GU N` in `CoqVerimathTG` is a Grothendieck universe (in Egal's HO sense). -/
theorem CoqVerimathTG.gu_isGrothendieck (h : CoqVerimathTG S) (N : S) :
    IsGrothendieckUniverseHO (h.GU N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX Y hYX
    exact h.guTrans N X Y hX hYX
  · intro X hX
    exact ⟨h.Union X,
      fun z => ⟨fun hz => let ⟨Y, hzY, hYX⟩ := h.unionE X z hz; ⟨Y, hYX, hzY⟩,
                fun ⟨Y, hYX, hzY⟩ => h.unionI X z Y hzY hYX⟩,
      h.guUnion N X hX⟩
  · intro X hX
    exact ⟨h.Power X, fun Y => ⟨h.powerE X Y, h.powerI X Y⟩,
      h.guPower N X hX⟩
  · intro X hX F hF
    exact ⟨h.Repl F X, fun y => ⟨h.replE X F y, fun ⟨x, hxX, hy⟩ => hy ▸ h.replI X F x hxX⟩,
      h.guRepl N X F hX hF⟩

/-! ### 🏁 Finishing the bridge proofs -/

/-- 🌌 Every `UnivOf A` in `FelixHOTG` is a Grothendieck universe. -/
theorem FelixHOTG.univOf_isGrothendieck (h : FelixHOTG S) (A : S) :
    IsGrothendieckUniverseHO (h.UnivOf A) :=
  ⟨h.univOf_trans A, h.univOf_union A, h.univOf_power A, h.univOf_repl A⟩

/-- ♾️ In **Egal**, `UnivOf Empty` is inductive (so Infinity is derived, not postulated). -/
theorem EgalHOTG.univOfEmpty_isInductive (h : EgalHOTG S) :
    IsInductive (h.UnivOf h.Empty) :=
  zfClosed_isInductive
    (fun x y hxy => h.set_ext x y (fun z hz => (hxy z).mp hz) (fun z hz => (hxy z).mpr hz))
    (fun x hx => h.empty_ax ⟨x, hx⟩)
    (h.univOf_in h.Empty)
    (h.univOf_zfClosed h.Empty)

/-- ♾️ In **Coq `verimath/set`**, `GU Empty` is inductive. -/
theorem CoqVerimathTG.guEmpty_isInductive (h : CoqVerimathTG S) :
    IsInductive (h.GU h.Empty) :=
  zfClosed_isInductive
    (fun x y hxy => h.set_ext x y (fun z hz => (hxy z).mp hz) (fun z hz => (hxy z).mpr hz))
    h.emptyE
    (h.guIn h.Empty)
    (h.gu_isGrothendieck h.Empty).2

/-- ♾️ In **Felix**, `UnivOf Empty` is inductive. -/
theorem FelixHOTG.univOfEmpty_isInductive (h : FelixHOTG S) :
    IsInductive (h.UnivOf h.Empty) :=
  zfClosed_isInductive
    h.set_ext
    h.empty_spec
    (h.univOf_contains h.Empty)
    (h.univOf_isGrothendieck h.Empty).2

/--
♾️ In **`leanprover/con-leche`**, `univChain 1` is **always** inductive!
(Even though `univChain 0` may be empty — matching `ConLeche/SetTheory/Derive/Tg.lean` verbatim!)
-/
theorem ConLecheOmegaChain.univChain_one_isInductive [Nonempty S] (h : ConLecheOmegaChain S) :
    IsInductive (h.univChain 1) := by
  obtain ⟨e, he⟩ := h.toCoreZF.empty_of_nonempty
  have h1 : IsGrothendieckUniverseHO (h.univChain 1) := h.univChain_univ 1
  have he1 : e ∈ h.univChain 1 :=
    empty_mem_of_inhabited_grothendieck he ⟨h.univChain 0, h.univChain_step 0⟩ h1
  exact zfClosed_isInductive h.extensionality he he1 h1.2

end SetTheory
