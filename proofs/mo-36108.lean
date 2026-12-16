import OMAStatements.S_mo_36108
import Mathlib

-- Problem: Freedman asks whether, for some unit spheres Sⁿ and Sᵐ with n > m and a positive integer k, a fixed representative g of k[f] can be null-homotopic while every extension of g to the unit (n+1)-disk has
-- Upstream: formal-conjectures statements/mo-36108.lean:0 (declaration OMA.S_mo_36108.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMAsol
open OMA.S_mo_36108

noncomputable def e0 : Euc 1 := EuclideanSpace.single 0 1
noncomputable def e1 : Euc 1 := EuclideanSpace.single 1 1

noncomputable def Phi (x : Euc 2) : Euc 1 := Real.cos (x 0) • e0 + Real.sin (x 0) • e1

lemma norm_Phi (x : Euc 2) : ‖Phi x‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Phi, e0, e1, Fin.sum_univ_two]

lemma Phi_mem (x : Euc 2) : Phi x ∈ Metric.sphere (0 : Euc 1) 1 := by
  simp [norm_Phi]

lemma Phi_smooth : ContDiff ℝ ⊤ Phi := by
  unfold Phi
  have h : ContDiff ℝ ⊤ (fun x : Euc 2 => x 0) := by fun_prop
  exact ((Real.contDiff_cos.comp h).smul contDiff_const).add ((Real.contDiff_sin.comp h).smul contDiff_const)

noncomputable def fmap : SphereMap 2 1 :=
  ⟨fun x => ⟨Phi x, Phi_mem x⟩, by
    apply Continuous.subtype_mk
    exact Phi_smooth.continuous.comp continuous_subtype_val⟩

lemma f_bound : ∃ L, SphereBound fmap L := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Euc 2) 1).exists_bound_of_continuousOn
    (f := fun x => fderiv ℝ Phi x)
    ((Phi_smooth.continuous_fderiv (by simp)).continuousOn)
  refine ⟨max C 0, le_max_right _ _, Phi, fun x => rfl, Phi_smooth.contDiffOn.of_le (by simp), ?_⟩
  intro x
  refine ⟨fderiv ℝ Phi x, ((Phi_smooth.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt, ?_⟩
  intro v _
  calc ‖fderiv ℝ Phi x v‖ ≤ ‖fderiv ℝ Phi x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ max C 0 * ‖v‖ := by
      gcongr
      exact (hC x x.2).trans (le_max_left _ _)

noncomputable def cmap : SphereMap 2 1 := ContinuousMap.const _ ⟨Phi 0, Phi_mem 0⟩

lemma homot : fmap.Homotopic cmap := by
  refine ⟨{ toFun := fun p => ⟨Phi (((1 : ℝ) - (p.1 : ℝ)) • (p.2 : Euc 2)), Phi_mem _⟩,
            continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
  · apply Continuous.subtype_mk
    apply Phi_smooth.continuous.comp
    fun_prop
  · intro x; simp [fmap]
  · intro x; simp [cmap]

lemma cmap_bound : SphereBound cmap 0 := by
  refine ⟨le_refl _, fun _ => Phi 0, fun x => rfl, contDiffOn_const, fun x => ⟨0, hasFDerivWithinAt_const _ _ _, ?_⟩⟩
  intro v _; simp

lemma stretch_le : classStretch fmap ≤ 0 := by
  apply csInf_le
  · exact ⟨0, fun L hL => by obtain ⟨g, _, h⟩ := hL; exact h.1⟩
  · exact ⟨cmap, homot, cmap_bound⟩

noncomputable def p0 : Euc 2 := EuclideanSpace.single 0 1

lemma p0_mem : p0 ∈ Metric.sphere (0 : Euc 2) 1 := by simp [p0]
lemma np0_mem : -p0 ∈ Metric.sphere (0 : Euc 2) 1 := by simp [p0]

end OMAsol

open OMA.S_mo_36108 OMAsol in
theorem OMA.solution : type_of% @OMA.S_mo_36108.main := by
  refine ⟨2, 1, 1, by norm_num, by norm_num, fmap, fmap, f_bound, ?_, ⟨Phi, ?_⟩, ?_⟩
  · exact ⟨⟨p0, p0_mem⟩, rfl, fun q _ _ hq => (pow_one (M := HomotopyGroup.Pi 2 (Sphere 1) (fmap ⟨p0, p0_mem⟩)) _).symm⟩
  · exact ⟨Phi_smooth.contDiffOn.of_le (by simp), fun x _ => Phi_mem x, fun x => rfl⟩
  · intro H hH hB
    have hz : ∀ x ∈ disk 2, fderivWithin ℝ H (disk 2) x = 0 := by
      intro x hx
      have := hB x hx
      have h2 := stretch_le
      rw [← norm_le_zero_iff]; push_cast at this; linarith
    have hconv : Convex ℝ (disk 2) := convex_closedBall _ _
    have hd : DifferentiableOn ℝ H (disk 2) := hH.1.differentiableOn (by simp)
    have h1 : p0 ∈ disk 2 := Metric.sphere_subset_closedBall p0_mem
    have h2 : -p0 ∈ disk 2 := Metric.sphere_subset_closedBall np0_mem
    have heq := hconv.is_const_of_fderivWithin_eq_zero hd hz h1 h2
    have ha := hH.2.2 ⟨p0, p0_mem⟩
    have hb := hH.2.2 ⟨-p0, np0_mem⟩
    simp only [fmap, ContinuousMap.coe_mk] at ha hb
    rw [ha, hb] at heq
    have := congrArg (fun v : Euc 1 => v 1) heq
    simp [Phi, p0, e0, e1] at this
    have := Real.sin_pos_of_pos_of_lt_pi (x := 1) one_pos (by linarith [Real.pi_gt_three])
    linarith
