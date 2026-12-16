import OMAStatements.S_mo_372739
import Mathlib

-- Problem: # Which spaces admit a CW structure?
-- Upstream: formal-conjectures statements/mo-372739.lean:0 (declaration OMA.S_mo_372739.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open Set Metric Topology OMA.S_mo_372739

namespace OMAH

lemma finite_of_compact_subsets_closed {X : Type} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) (h : ∀ T ⊆ S, IsClosed T) : S.Finite := by
  have : DiscreteTopology S := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hc : IsClosed (S \ {(x : X)}) := h _ sdiff_subset
    have : ({x} : Set S) = ((↑) : S → X) ⁻¹' (S \ {(x : X)})ᶜ := by
      ext y
      simp [Subtype.ext_iff]
    rw [this]
    exact (hc.isOpen_compl).preimage continuous_subtype_val
  exact hS.finite (isDiscrete_iff_discreteTopology.2 this)

lemma finite_index_of_compact {X ι β : Type} [TopologicalSpace X] [T2Space X]
    (U : ι → Set X) (hU : Pairwise (fun a b => Disjoint (U a) (U b)))
    (F : β → Set X) (hF : ∀ b, {i | (F b ∩ U i).Nonempty}.Finite)
    (hT : ∀ T : Set X, (∀ b, IsClosed (T ∩ F b)) → IsClosed T)
    (K : Set X) (hK : IsCompact K) : {i | (K ∩ U i).Nonempty}.Finite := by
  set Q := {i | (K ∩ U i).Nonempty} with hQ
  let g : Q → X := fun q => q.2.some
  have hgK : ∀ q, g q ∈ K := fun q => q.2.some_mem.1
  have hgU : ∀ q : Q, g q ∈ U q := fun q => q.2.some_mem.2
  have ginj : Function.Injective g := by
    intro p q hpq
    by_contra hne
    have hne' : (p : ι) ≠ q := fun h => hne (Subtype.ext h)
    exact Set.disjoint_left.1 (hU hne') (hgU p) (hpq ▸ hgU q)
  have hsub : ∀ T ⊆ range g, IsClosed T := by
    intro T hTs
    apply hT
    intro b
    apply Set.Finite.isClosed
    have hfin : (g '' ((↑) ⁻¹' {i | (F b ∩ U i).Nonempty} : Set Q)).Finite :=
      ((hF b).preimage Subtype.val_injective.injOn).image g
    apply hfin.subset
    rintro y ⟨hyT, hyF⟩
    obtain ⟨q, rfl⟩ := hTs hyT
    exact ⟨q, ⟨g q, hyF, hgU q⟩, rfl⟩
  have hSK : range g ⊆ K := by rintro _ ⟨q, rfl⟩; exact hgK q
  have hSc : IsCompact (range g) := hK.of_isClosed_subset (hsub _ subset_rfl) hSK
  have hSf := finite_of_compact_subsets_closed hSc hsub
  have : Finite Q := by
    have := hSf.to_subtype
    exact Finite.of_injective (Set.rangeFactorization g) (Set.rangeFactorization_injective.2 ginj)
  exact Set.toFinite Q

lemma closedCell_finite {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    (n : ℕ) (i : RelCWComplex.cell (univ : Set X) n) :
    {p : Σ m, RelCWComplex.cell (univ : Set X) m |
      (RelCWComplex.closedCell n i ∩ RelCWComplex.openCell p.1 p.2).Nonempty}.Finite := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell (C := (univ : Set X)) n i
  have hfin : ({(⟨n, i⟩ : Σ m, RelCWComplex.cell (univ : Set X) m)} ∪
      ⋃ m ∈ Finset.range n, ⋃ j ∈ I m, {p : Σ m, RelCWComplex.cell (univ : Set X) m |
        (RelCWComplex.closedCell m j ∩ RelCWComplex.openCell p.1 p.2).Nonempty}).Finite := by
    refine (finite_singleton _).union ?_
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun m hm => ?_
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun j _ => ?_
    exact ih m (Finset.mem_range.1 hm) j
  apply hfin.subset
  rintro ⟨m, j⟩ ⟨x, hxc, hxo⟩
  rw [← CWComplex.cellFrontier_union_openCell_eq_closedCell] at hxc
  rcases hxc with hxf | hxo'
  · right
    have := hI hxf
    simp only [mem_iUnion] at this
    obtain ⟨m', hm', j', hj', hx'⟩ := this
    simp only [mem_iUnion, Finset.mem_range, Finset.mem_coe, mem_setOf_eq]
    exact ⟨m', hm', j', hj', x, hx', hxo⟩
  · left
    by_contra hne
    have hne' : (⟨n, i⟩ : Σ m, RelCWComplex.cell (univ : Set X) m) ≠ ⟨m, j⟩ := by
      intro h; exact hne (by rw [h]; rfl)
    exact Set.disjoint_left.1 (CWComplex.disjoint_openCell_of_ne hne') hxo' hxo

lemma cw_compact_finite {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    (K : Set X) (hK : IsCompact K) :
    {p : Σ m, RelCWComplex.cell (univ : Set X) m |
      (K ∩ RelCWComplex.openCell p.1 p.2).Nonempty}.Finite := by
  refine finite_index_of_compact (fun p : Σ m, RelCWComplex.cell (univ : Set X) m =>
    RelCWComplex.openCell p.1 p.2) ?_ (fun p : Σ m, RelCWComplex.cell (univ : Set X) m =>
    RelCWComplex.closedCell p.1 p.2) (fun p => closedCell_finite p.1 p.2) ?_ K hK
  · intro a b hab
    exact CWComplex.disjoint_openCell_of_ne hab
  · intro T hT
    rw [CWComplex.closed (univ : Set X) T (subset_univ _)]
    intro n j
    exact hT ⟨n, j⟩

lemma cw_to_ccd {X : Type} [TopologicalSpace X] [T2Space X] (C : CWComplex (univ : Set X)) :
    CompactCellDecomposition X := by
  refine ⟨?_, fun n => RelCWComplex.cell (univ : Set X) n, fun n i => RelCWComplex.map n i,
    fun n i => RelCWComplex.source_eq n i, fun n i => RelCWComplex.continuousOn n i,
    fun n i => RelCWComplex.continuousOn_symm n i, CWComplex.pairwiseDisjoint, ?_, ?_, ?_⟩
  · intro A hA
    rw [CWComplex.closed (univ : Set X) A (subset_univ _)]
    intro n j
    exact hA _ CWComplex.isCompact_closedCell
  · exact CWComplex.iUnion_openCell_eq_complex
  · intro n i x hx
    have h1 := CWComplex.cellFrontier_subset_skeletonLT (C := (univ : Set X)) n i ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff] at h1
    obtain ⟨m, hm, j, hj⟩ := h1
    simp only [mem_iUnion]
    exact ⟨m, by exact_mod_cast hm, j, hj⟩
  · intro K hK
    exact cw_compact_finite K hK

lemma ccd_to_cw {X : Type} [TopologicalSpace X] [T2Space X] (h : CompactCellDecomposition X) :
    Nonempty (CWComplex (univ : Set X)) := by
  obtain ⟨hCT, I, f, hsrc, hcont, hsymm, hdisj, hunion, hmaps, hfin⟩ := h
  refine ⟨CWComplex.mk I f hsrc hcont hsymm hdisj ?_ ?_ ?_⟩
  · intro n i
    have hK : IsCompact (f n i '' sphere 0 1) :=
      (isCompact_sphere _ _).image_of_continuousOn ((hcont n i).mono sphere_subset_closedBall)
    have hP := hfin _ hK
    refine ⟨fun m => ((hP.preimage (sigma_mk_injective (i := m)).injOn).toFinset), ?_⟩
    intro x hx
    have := hmaps n i hx
    simp only [mem_iUnion] at this
    obtain ⟨m, hm, j, hj⟩ := this
    simp only [mem_iUnion, Set.Finite.mem_toFinset, mem_preimage, mem_setOf_eq]
    refine ⟨m, hm, j, ⟨f n i x, ⟨x, hx, rfl⟩, hj⟩, image_mono ball_subset_closedBall hj⟩
  · intro A _ hA
    apply hCT
    intro K hK
    have hP := hfin K hK
    have heq : A ∩ K = ⋃ p ∈ {p : Σ n, I n | (K ∩ (f p.1 p.2 '' ball 0 1)).Nonempty},
        (A ∩ f p.1 p.2 '' closedBall 0 1) ∩ K := by
      ext y
      constructor
      · rintro ⟨hyA, hyK⟩
        have hy : y ∈ (⋃ n, ⋃ i, f n i '' ball 0 1) := by rw [hunion]; trivial
        simp only [mem_iUnion] at hy
        obtain ⟨n, i, hi⟩ := hy
        simp only [mem_iUnion]
        exact ⟨⟨n, i⟩, ⟨y, hyK, hi⟩, ⟨hyA, image_mono ball_subset_closedBall hi⟩, hyK⟩
      · intro hy
        simp only [mem_iUnion] at hy
        obtain ⟨p, _, ⟨hyA, _⟩, hyK⟩ := hy
        exact ⟨hyA, hyK⟩
    rw [heq]
    exact hP.isClosed_biUnion fun p _ => (hA p.1 p.2).inter hK.isClosed
  · apply eq_univ_of_subset _ hunion
    exact iUnion_mono fun n => iUnion_mono fun i => image_mono ball_subset_closedBall

lemma tri_to_ct {X : Type} [TopologicalSpace X] [T2Space X] (h : Triangulable X) :
    CompactTriangulation X := by
  obtain ⟨V, c, hc⟩ := h
  refine ⟨V, c, fun K hK => ?_⟩
  have := finite_index_of_compact (fun s : Finset V => {y | (c.coord y).support = s}) ?_
    (fun x => {y | (c.coord y).support ⊆ (c.coord x).support}) ?_ hc K hK
  · apply this.subset
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · intro a b hab
    rw [Set.disjoint_left]
    intro y hya hyb
    exact hab (hya.symm.trans hyb)
  · intro x
    apply (((c.coord x).support.powerset : Set (Finset V))).toFinite.subset
    rintro s ⟨y, hy1, hy2⟩
    simp only [mem_setOf_eq] at hy1 hy2
    simp only [Finset.coe_powerset, mem_preimage, mem_powerset_iff, Finset.coe_subset]
    rw [← hy2]; exact hy1

lemma ct_to_tri {X : Type} [TopologicalSpace X] [T2Space X] (hCT : CompactTest X)
    (h : CompactTriangulation X) : Triangulable X := by
  obtain ⟨V, c, hc⟩ := h
  refine ⟨V, c, fun A hA => hCT A fun K hK => ?_⟩
  have heq : A ∩ K = ⋃ s ∈ ((fun x => (c.coord x).support) '' K),
      (A ∩ {y | (c.coord y).support ⊆ s}) ∩ K := by
    ext y
    constructor
    · rintro ⟨hyA, hyK⟩
      simp only [mem_iUnion]
      exact ⟨_, ⟨y, hyK, rfl⟩, ⟨hyA, show (c.coord y).support ⊆ (c.coord y).support from subset_refl _⟩, hyK⟩
    · intro hy
      simp only [mem_iUnion] at hy
      obtain ⟨_, _, ⟨hyA, _⟩, hyK⟩ := hy
      exact ⟨hyA, hyK⟩
  rw [heq]
  refine (hc K hK).isClosed_biUnion fun s hs => ?_
  obtain ⟨x, _, rfl⟩ := hs
  exact (hA x).inter hK.isClosed

theorem solution_main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X],
      (Nonempty (CWComplex (univ : Set X)) ↔ CompactCellDecomposition X) ∧
      ((Nonempty (CWComplex (univ : Set X)) ∧ ¬ Triangulable X) ↔
        (CompactCellDecomposition X ∧ ¬ CompactTriangulation X)) := by
  intro X _ _
  refine ⟨⟨fun ⟨C⟩ => cw_to_ccd C, ccd_to_cw⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨⟨C⟩, hnt⟩
    have hccd := cw_to_ccd C
    exact ⟨hccd, fun hct => hnt (ct_to_tri hccd.1 hct)⟩
  · rintro ⟨hccd, hnct⟩
    exact ⟨ccd_to_cw hccd, fun ht => hnct (tri_to_ct ht)⟩

end OMAH

theorem OMA.solution : type_of% @OMA.S_mo_372739.main := OMAH.solution_main
