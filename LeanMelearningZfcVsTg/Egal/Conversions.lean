import LeanMelearningZfcVsTg.Egal.Universes
import LeanMelearningZfcVsTg.Egal.Core
import LeanMelearningZfcVsTg.TG.Core
import LeanMelearningZfcVsTg.TG.Formalizers
import LeanMelearningZfcVsTg.Derived.Lemmas
import LeanMelearningZfcVsTg.Formalizations.Bridges
import LeanMelearningZfcVsTg.Formalizations.Signatures
import LeanMelearningZfcVsTg.Basic.Closure

universe u

open scoped SetTheory

namespace SetTheory
open Classical

namespace EgalHOTG
variable {S : Type u} [Membership S S]

theorem toCoreZF (h : EgalHOTG S) : CoreZF S where
  extensionality := fun _ _ k => h.ext_iff k
  regularity := regularity_of_InInd h.in_ind
  pairing := fun a b => ⟨h.upair a b, h.upair_spec a b⟩
  union := fun x => ⟨h.Union x, fun z => (h.union_eq x z).trans
    ⟨fun ⟨y, a, b⟩ => ⟨y, b, a⟩, fun ⟨y, b, a⟩ => ⟨y, a, b⟩⟩⟩
  replacement := by
    intro φ fn a
    let d := h.toSep a (fun x => ∃ y, φ x y)
    let F : S → S := fun x => @epsilon S ⟨h.Empty⟩ (φ x)
    refine ⟨h.Repl d F, fun y => (h.repl_eq _ _ _).trans ⟨?_, ?_⟩⟩
    · rintro ⟨x, xd, rfl⟩
      obtain ⟨xa, ex⟩ := (h.mem_toSep a _ x).mp xd
      exact ⟨x, xa, epsilon_spec ex⟩
    · rintro ⟨x, xa, p⟩
      exact ⟨x, (h.mem_toSep a _ x).mpr ⟨xa, y, p⟩, fn x _ _ p (epsilon_spec ⟨y, p⟩)⟩

theorem toTG (h : EgalHOTG S) : TG S := by
  refine TG_iff_mizar.mpr ⟨h.toCoreZF, fun N => ?_⟩
  obtain ⟨M, a, b, c, d⟩ := h.tarskiA N
  exact ⟨M, a, b, c, fun X XM => (d X XM).imp (h.equip_iff_equipHO X M).mpr id⟩

end EgalHOTG

/-! ### The equivalences -/
variable {S : Type u} [Membership S S]

theorem TG_iff_egal : (Nonempty S ∧ TG S) ↔ Nonempty (EgalHOTG S) :=
  ⟨fun ⟨_, t⟩ => ⟨t.toEgal⟩, fun ⟨h⟩ => ⟨⟨h.Empty⟩, h.toTG⟩⟩

noncomputable def CoqVerimathTG.toEgal (h : CoqVerimathTG S) : EgalHOTG S where
  Empty := h.Empty
  Union := h.Union
  Power := h.Power
  Repl := fun X F => h.Repl F X
  UnivOf := h.GU
  Eps := fun P => @epsilon S ⟨h.Empty⟩ P
  eps_spec := fun P x px => epsilon_spec ⟨x, px⟩
  set_ext := h.set_ext
  in_ind := h.in_ind
  empty_ax := fun ⟨x, k⟩ => h.emptyE x k
  union_eq := fun X x => ⟨h.unionE X x, fun ⟨Y, a, b⟩ => h.unionI X x Y a b⟩
  power_eq := fun X Y => ⟨h.powerE X Y, h.powerI X Y⟩
  repl_eq := fun X F y => ⟨h.replE X F y, fun ⟨x, xX, e⟩ => e ▸ h.replI X F x xX⟩
  univOf_in := h.guIn
  univOf_trans := fun N => (h.gu_isGrothendieck N).1
  univOf_zfClosed := fun N => (h.gu_isGrothendieck N).2
  univOf_min := h.guMin

noncomputable def EgalHOTG.toCoq (h : EgalHOTG S) : CoqVerimathTG S where
  Empty := h.Empty
  UPair := h.upair
  Union := h.Union
  Repl := fun F X => h.Repl X F
  Power := h.Power
  GU := h.UnivOf
  set_ext := h.set_ext
  in_ind := h.in_ind
  emptyE := fun x k => h.empty_ax ⟨x, k⟩
  upairI1 := fun y z => (h.upair_spec y z y).mpr (Or.inl rfl)
  upairI2 := fun y z => (h.upair_spec y z z).mpr (Or.inr rfl)
  upairE := fun x y z => (h.upair_spec y z x).mp
  unionI := fun X x Y a b => (h.union_eq X x).mpr ⟨Y, a, b⟩
  unionE := fun X x => (h.union_eq X x).mp
  replI := fun X F x xX => (h.repl_eq X F _).mpr ⟨x, xX, rfl⟩
  replE := fun X F y => (h.repl_eq X F y).mp
  powerI := fun X Y => (h.power_eq X Y).mpr
  powerE := fun X Y => (h.power_eq X Y).mp
  guIn := h.univOf_in
  guTrans := fun N X Y a b => h.univOf_trans N X a Y b
  guUPair := fun N X Y a b => by
    have tr := h.univOf_trans N
    have zf := h.univOf_zfClosed N
    have em : IsEmpty h.Empty := fun x k => h.empty_ax ⟨x, k⟩
    have eU : h.Empty ∈ h.UnivOf N := by
      obtain ⟨p, pp, pU⟩ := zf.2.1 X a
      exact tr p pU _ ((pp _).mpr fun z k => (em z k).elim)
    obtain ⟨p, pp, pU⟩ := zfClosed_upair_mem (fun _ _ k => h.ext_iff k) em eU zf a b
    have : p = h.upair X Y := h.ext_iff fun z => (pp z).trans (h.upair_spec _ _ _).symm
    exact this ▸ pU
  guPower := fun N X a => by
    obtain ⟨p, pp, pU⟩ := (h.univOf_zfClosed N).2.1 X a
    have : p = h.Power X := h.ext_iff fun z => (pp z).trans (h.power_eq _ _).symm
    exact this ▸ pU
  guUnion := fun N X a => by
    obtain ⟨p, pp, pU⟩ := (h.univOf_zfClosed N).1 X a
    have : p = h.Union X := h.ext_iff fun z => (pp z).trans <| Iff.symm <| (h.union_eq X z).trans
      ⟨fun ⟨y, a, b⟩ => ⟨y, b, a⟩, fun ⟨y, b, a⟩ => ⟨y, a, b⟩⟩
    exact this ▸ pU
  guRepl := fun N X F a b => by
    obtain ⟨p, pp, pU⟩ := (h.univOf_zfClosed N).2.2 X a F b
    have : p = h.Repl X F := h.ext_iff fun z => (pp z).trans (h.repl_eq _ _ _).symm
    exact this ▸ pU
  guMin := h.univOf_min

/-- Needs ∈-induction, which the `FelixHOTG` structure does not include. -/
noncomputable def FelixHOTG.toEgal (h : FelixHOTG S) (ind : InInduction S) : EgalHOTG S where
  Empty := h.Empty
  Union := h.Union
  Power := h.Power
  Repl := h.Repl
  UnivOf := h.UnivOf
  Eps := fun P => @epsilon S ⟨h.Empty⟩ P
  eps_spec := fun P x px => epsilon_spec ⟨x, px⟩
  set_ext := fun X Y a b => h.set_ext X Y fun z => ⟨a z, b z⟩
  in_ind := ind
  empty_ax := fun ⟨x, k⟩ => h.empty_spec x k
  union_eq := fun X x => (h.union_spec X x).trans
    ⟨fun ⟨y, a, b⟩ => ⟨y, b, a⟩, fun ⟨y, b, a⟩ => ⟨y, a, b⟩⟩
  power_eq := h.power_spec
  repl_eq := h.repl_spec
  univOf_in := h.univOf_contains
  univOf_trans := h.univOf_trans
  univOf_zfClosed := fun N => ⟨h.univOf_union N, h.univOf_power N, h.univOf_repl N⟩
  univOf_min := h.univOf_minimal

noncomputable def EgalHOTG.toFelix (h : EgalHOTG S) : FelixHOTG S :=
  have inj : ∀ a b c d : S, h.opair a b = h.opair c d → a = c ∧ b = d := fun a b c d e =>
    orderedPair_inj (fun _ _ k => h.ext_iff k) (h.opair_spec a b) (e.symm ▸ h.opair_spec c d)
  { Empty := h.Empty
    UPair := h.upair
    pair := h.opair
    fst := fun p => h.Eps fun a => ∃ b, p = h.opair a b
    snd := fun p => h.Eps fun b => ∃ a, p = h.opair a b
    Union := h.Union
    Power := h.Power
    Sep := h.toSep
    Repl := h.Repl
    UnivOf := h.UnivOf
    choice := fun A => h.Eps fun x => x ∈ A
    set_ext := fun _ _ k => h.ext_iff k
    empty_spec := fun x k => h.empty_ax ⟨x, k⟩
    upair_spec := h.upair_spec
    pair_inj := inj
    fst_pair := fun a b => by
      obtain ⟨b', e⟩ := h.eps_spec (fun a' => ∃ b', h.opair a b = h.opair a' b') a ⟨b, rfl⟩
      exact (inj _ _ _ _ e).1.symm
    snd_pair := fun a b => by
      obtain ⟨a', e⟩ := h.eps_spec (fun b' => ∃ a', h.opair a b = h.opair a' b') b ⟨a, rfl⟩
      exact (inj _ _ _ _ e).2.symm
    union_spec := fun X x => (h.union_eq X x).trans
      ⟨fun ⟨y, a, b⟩ => ⟨y, b, a⟩, fun ⟨y, b, a⟩ => ⟨y, a, b⟩⟩
    power_spec := h.power_eq
    sep_spec := h.mem_toSep
    repl_spec := h.repl_eq
    choice_member := fun A x xA => h.eps_spec (fun y => y ∈ A) x xA
    univOf_contains := h.univOf_in
    univOf_trans := h.univOf_trans
    univOf_union := fun N => (h.univOf_zfClosed N).1
    univOf_power := fun N => (h.univOf_zfClosed N).2.1
    univOf_repl := fun N => (h.univOf_zfClosed N).2.2
    univOf_minimal := h.univOf_min }


end SetTheory
