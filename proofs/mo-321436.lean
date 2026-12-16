import OMAStatements.S_mo_321436
import Mathlib

-- Problem: # Cutting and gluing complex surfaces
-- Upstream: formal-conjectures statements/mo-321436.lean:0 (declaration OMA.S_mo_321436.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set Topology OMA.S_mo_321436

lemma OMA.aux_closedmap {A W : Set SurfaceModel} (h : A ⊆ W) (hc : IsClosed {x : W | (x : SurfaceModel) ∈ A}) :
    IsClosedMap (inclusion h) := by
  apply Topology.IsClosedEmbedding.isClosedMap
  refine Topology.IsClosedEmbedding.mk ?_ ?_
  · exact Topology.IsEmbedding.inclusion h
  · rw [range_inclusion]; exact hc

lemma OMA.aux_notbih (U : Set SurfaceModel) (hU : IsOpen U) (a : ℂ) (haU : ∀ t : ℂ, ((a, t) : SurfaceModel) ∈ U) :
    ¬ Biholomorphic (Metric.ball 0 1) U := by
  rintro ⟨f, g, _, hg, hinv, _, hdg⟩
  let h : ℂ → SurfaceModel := fun t => g (a, t)
  have hd : Differentiable ℂ h := by
    intro t
    have : DifferentiableAt ℂ g (a, t) := hdg.differentiableAt (hU.mem_nhds (haU t))
    exact this.comp t ((differentiableAt_const a).prodMk differentiableAt_id)
  have hb : Bornology.IsBounded (range h) := by
    apply (Metric.isBounded_ball (x := (0 : SurfaceModel)) (r := 1)).subset
    rintro _ ⟨t, rfl⟩
    exact hg (haU t)
  have h01 := hd.apply_eq_apply_of_bounded hb 0 1
  have e0 := hinv.2 (haU 0)
  have e1 := hinv.2 (haU 1)
  have : ((a, 0) : SurfaceModel) = (a, 1) := by
    rw [← e0, ← e1]; exact congrArg f h01
  simp at this

theorem OMA.solution : type_of% @OMA.S_mo_321436.main := by
  let P : Set SurfaceModel := Metric.ball 0 1
  let e : SurfaceModel ≃L[ℝ] (ℝ × ℝ) × ℂ :=
    ContinuousLinearEquiv.prodCongr Complex.equivRealProdCLM (ContinuousLinearEquiv.refl ℝ ℂ)
  have he : ∀ z, (e z).1.1 = z.1.re := fun z => rfl
  have hre : Continuous fun z : SurfaceModel => z.1.re := Complex.continuous_re.comp continuous_fst
  have hlin : IsLinearMap ℝ fun z : SurfaceModel => z.1.re :=
    (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℂ)).isLinear
  have hPc : IsConnected P := (convex_ball _ _).isConnected ⟨0, Metric.mem_ball_self one_pos⟩
  refine ⟨P ∪ {z | 1/2 < z.1.re}, P ∪ {z | z.1.re < -1/2}, P, e, ?_, ?_, ?_, ?_, Metric.isOpen_ball, hPc, ?_, ?_, ?_, ?_, ?_⟩
  · exact Metric.isOpen_ball.union (isOpen_lt continuous_const hre)
  · refine hPc.union ?_ ?_
    · refine ⟨((3/4 : ℂ), 0), ?_, ?_⟩
      · simp [P, Prod.norm_def]; norm_num [Complex.norm_real]
      · simp; norm_num
    · exact (convex_halfSpace_gt hlin _).isConnected ⟨((1 : ℂ), 0), by simp; norm_num⟩
  · exact Metric.isOpen_ball.union (isOpen_lt hre continuous_const)
  · refine hPc.union ?_ ?_
    · refine ⟨((-3/4 : ℂ), 0), ?_, ?_⟩
      · simp [P, Prod.norm_def]; norm_num [Complex.norm_real]
      · simp; norm_num
    · exact (convex_halfSpace_lt hlin _).isConnected ⟨((-1 : ℂ), 0), by simp; norm_num⟩
  · exact ⟨0, Or.inl (Metric.mem_ball_self one_pos), by simp [he]⟩
  · ext z; simp only [mem_inter_iff, mem_union, mem_setOf_eq, he]
    constructor
    · rintro ⟨h | h, h0⟩
      · exact ⟨Or.inl h, h0⟩
      · rw [h0] at h; norm_num at h
    · rintro ⟨h | h, h0⟩
      · exact ⟨Or.inl h, h0⟩
      · rw [h0] at h; norm_num at h
  · have hA : (P ∪ {z | 1/2 < z.1.re}) ∩ {z | (e z).1.1 ≤ 0} ⊆ P := by
      rintro z ⟨h | h, h0⟩
      · exact h
      · simp only [mem_setOf_eq, he] at h h0; linarith
    have hB : (P ∪ {z | z.1.re < -1/2}) ∩ {z | 0 ≤ (e z).1.1} ⊆ P := by
      rintro z ⟨h | h, h0⟩
      · exact h
      · simp only [mem_setOf_eq, he] at h h0; linarith
    refine ⟨hA, hB, ?_⟩
    refine IsClosedMap.isQuotientMap ?_ ?_ ?_
    · refine IsClosedMap.sumElim (OMA.aux_closedmap hA ?_) (OMA.aux_closedmap hB ?_)
      · have : {x : P | (x : SurfaceModel) ∈ (P ∪ {z | 1/2 < z.1.re}) ∩ {z | (e z).1.1 ≤ 0}}
            = {x : P | (x : SurfaceModel).1.re ≤ 0} := by
          ext ⟨x, hx⟩; simp only [mem_setOf_eq, mem_inter_iff, mem_union, he]
          constructor
          · exact fun h => h.2
          · exact fun h => ⟨Or.inl hx, h⟩
        rw [this]; exact isClosed_le (hre.comp continuous_subtype_val) continuous_const
      · have : {x : P | (x : SurfaceModel) ∈ (P ∪ {z | z.1.re < -1/2}) ∩ {z | 0 ≤ (e z).1.1}}
            = {x : P | 0 ≤ (x : SurfaceModel).1.re} := by
          ext ⟨x, hx⟩; simp only [mem_setOf_eq, mem_inter_iff, mem_union, he]
          constructor
          · exact fun h => h.2
          · exact fun h => ⟨Or.inl hx, h⟩
        rw [this]; exact isClosed_le continuous_const (hre.comp continuous_subtype_val)
    · exact (continuous_inclusion hA).sumElim (continuous_inclusion hB)
    · rintro ⟨x, hx⟩
      rcases le_total x.1.re 0 with h | h
      · exact ⟨Sum.inl ⟨x, Or.inl hx, h⟩, rfl⟩
      · exact ⟨Sum.inr ⟨x, Or.inl hx, h⟩, rfl⟩
  · refine OMA.aux_notbih _ (Metric.isOpen_ball.union (isOpen_lt continuous_const hre)) 2 ?_
    intro t; right; simp; norm_num
  · refine OMA.aux_notbih _ (Metric.isOpen_ball.union (isOpen_lt hre continuous_const)) (-2) ?_
    intro t; right; simp; norm_num
