import OMAStatements.S_mo_509414
import Mathlib

-- Problem: Conservativity of the theory of small sets
-- The basic axioms are inconsistent (universal set via dualProject, then a Russell set).

namespace OMA.S_mo_509414
open FirstOrder

lemma basic_false (M : SmallSetStructure) (h : BasicAxioms M) : False := by
  set E := M.emptySet
  set V := M.dualProject E E with hV
  have hVall : ∀ a, M.mem a V := by
    intro a
    refine ((h.dualProject E E).2 a).2 ?_
    intro b hb
    exact hb
  set S := M.project (M.inter (M.membershipTable V) (M.equalityTable V))
  have hS : ∀ a, M.mem a S ↔ M.mem a a := by
    intro a
    rw [(h.project _).2]
    constructor
    · rintro ⟨b, hb⟩
      rw [(h.inter _ _).2] at hb
      obtain ⟨hb1, hb2⟩ := hb
      rw [(h.membershipTable _).2] at hb1
      rw [(h.equalityTable _).2] at hb2
      obtain ⟨c, d, hcd, hcd2, -⟩ := hb1
      obtain ⟨e, he, -⟩ := hb2
      obtain ⟨rfl, rfl⟩ := h.orderedPairInjective _ _ _ _ hcd
      obtain ⟨rfl, rfl⟩ := h.orderedPairInjective _ _ _ _ he
      exact hcd2
    · intro ha
      refine ⟨a, ?_⟩
      rw [(h.inter _ _).2]
      refine ⟨?_, ?_⟩
      · rw [(h.membershipTable _).2]; exact ⟨a, a, rfl, ha, hVall a⟩
      · rw [(h.equalityTable _).2]; exact ⟨a, rfl, hVall a⟩
  set R := M.pseudocomplement S E V
  have hE : ∀ a, ¬ M.mem a E := fun a h2 => ((h.emptySet).2 a).1 h2
  have hR : ∀ a, M.mem a R ↔ ¬ M.mem a a := by
    intro a
    rw [(h.pseudocomplement _ _ _).2]
    show (M.mem a S → M.mem a E) ∧ M.mem a V ↔ _
    rw [hS]
    constructor
    · rintro ⟨h1, -⟩ h2; exact hE a (h1 h2)
    · intro h2; exact ⟨fun h3 => absurd h3 h2, hVall a⟩
  have := hR R
  tauto

noncomputable def zfModel : SetStructure where
  Carrier := ZFSet.{0}
  atom _ := False
  mem x y := x ∈ y

lemma zfModel_ZFA : IsZFA zfModel := by
  have hE : ∀ z : ZFSet.{0}, z ∉ (∅ : ZFSet.{0}) := fun z => ZFSet.notMem_empty z
  refine
    { atomsEmpty := fun _ h => h.elim
      extensionality := fun a b _ _ h => ZFSet.ext (fun z => h z)
      emptySet := ⟨(∅ : ZFSet.{0}), fun h => h, fun z => hE z⟩
      pairing := fun (a b : ZFSet.{0}) => ⟨({a, b} : ZFSet.{0}), fun h => h, fun (z : ZFSet.{0}) => ZFSet.mem_pair⟩
      union := fun (a : ZFSet.{0}) _ => ⟨ZFSet.sUnion a, fun h => h, fun (z : ZFSet.{0}) => by
        show z ∈ ZFSet.sUnion a ↔ ∃ b : ZFSet.{0}, b ∈ a ∧ z ∈ b
        rw [ZFSet.mem_sUnion]⟩
      powerSet := fun (a : ZFSet.{0}) _ => ⟨ZFSet.powerset a, fun h => h, fun (z : ZFSet.{0}) => by
        show z ∈ ZFSet.powerset a ↔ ¬ False ∧ ∀ w : ZFSet.{0}, w ∈ z → w ∈ a
        rw [ZFSet.mem_powerset]
        simp only [not_false_eq_true, true_and]
        rfl⟩
      infinity := ⟨(ZFSet.omega : ZFSet.{0}), fun h => h, ⟨(∅ : ZFSet.{0}), ⟨fun h => h, fun z => hE z⟩, ZFSet.omega_zero⟩,
        fun (a : ZFSet.{0}) ha => ⟨(insert a a : ZFSet.{0}), ⟨fun h => h, fun (z : ZFSet.{0}) => by
          show z ∈ insert a a ↔ z ∈ a ∨ z = a
          rw [ZFSet.mem_insert_iff]; exact or_comm⟩, ZFSet.omega_succ ha⟩⟩
      separation := fun n φ v (a : ZFSet.{0}) _ =>
        ⟨ZFSet.sep (fun z => zfModel.realize φ (fun x => x.elim z v)) a,
        fun h => h, fun (z : ZFSet.{0}) => ZFSet.mem_sep⟩
      foundation := fun (a : ZFSet.{0}) ⟨z, hz⟩ => by
        have hz' : (z : ZFSet.{0}) ∈ a := hz
        have hne : a ≠ ∅ := fun h => by
          rw [h] at hz'; exact hE z hz'
        obtain ⟨y, hy, hy2⟩ := ZFSet.regularity a hne
        refine ⟨y, hy, fun (w : ZFSet.{0}) hw hwy => ?_⟩
        have : w ∈ a ∩ y := ZFSet.mem_inter.2 ⟨hw, hwy⟩
        rw [hy2] at this; exact hE w this
      replacement := fun n φ v (a : ZFSet.{0}) _ hf => by
        classical
        let f : ZFSet.{0} → ZFSet.{0} := fun x =>
          if hx : ∃ y, zfModel.realize φ (replacementAssignment v x y) then Classical.choose hx else ∅
        have : ZFSet.Definable₁ f := Classical.allZFSetDefinable _
        refine ⟨ZFSet.image f a, fun h => h, fun (y : ZFSet.{0}) => ?_⟩
        show y ∈ ZFSet.image f a ↔ _
        rw [ZFSet.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨y0, hy0, -⟩ := hf x hx
          have hex : ∃ y, zfModel.realize φ (replacementAssignment v x y) := ⟨y0, hy0⟩
          refine ⟨x, hx, ?_⟩
          simp only [f, dif_pos hex]
          exact Classical.choose_spec hex
        · rintro ⟨x, hx, hxy⟩
          refine ⟨x, hx, ?_⟩
          obtain ⟨y0, hy0, huniq⟩ := hf x hx
          have hex : ∃ y, zfModel.realize φ (replacementAssignment v x y) := ⟨y0, hy0⟩
          simp only [f, dif_pos hex]
          exact (huniq _ (Classical.choose_spec hex)).trans (huniq _ hxy).symm }

lemma notCons (Base : SetStructure → Prop) (Ext : SmallSetStructure → Prop)
    (hExt : ∀ M, Ext M → SmallAxioms M) (N : SetStructure) (hN : Base N) :
    ¬ Conservative Base Ext := by
  intro h
  have := h ⊥ (fun M hM => (basic_false M (hExt M hM).toBasicAxioms).elim) N hN
  simp [SetStructure.satisfies, SetStructure.realize] at this

lemma final : type_of% @OMA.S_mo_509414.main :=
  ⟨notCons _ _ (fun _ h => h.1) zfModel zfModel_ZFA.toIsZermelo,
   fun _ => notCons _ _ (fun _ h => h.1) zfModel zfModel_ZFA⟩

end OMA.S_mo_509414

theorem OMA.solution : type_of% @OMA.S_mo_509414.main := OMA.S_mo_509414.final
