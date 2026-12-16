import OMAStatements.S_mo_207945
import Mathlib

-- Problem: # Evolution operator for a linear parabolic equation
-- Upstream: formal-conjectures statements/mo-207945.lean:0 (declaration OMA.S_mo_207945.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open OMA.S_mo_207945
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_207945.main := by
  intro a ha
  have hgen : generator a = fun _ => a • ContinuousLinearMap.id ℂ CircleL2 := rfl
  have hev : evolution a = fun t => Real.exp (-a * t) • ContinuousLinearMap.id ℂ CircleL2 := rfl
  have hsm : ∀ (r : ℝ) (x : CircleL2), r • x = (r : ℂ) • x :=
    fun r x => RCLike.real_smul_eq_coe_smul (K := ℂ) r x
  refine ⟨?_, fun t => ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [hgen]; exact contDiff_const
  · intro x y
    simp only [generator, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, hsm,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  · intro x hx
    simp only [generator, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, hsm,
      inner_smul_right]
    rw [Complex.re_ofReal_mul]
    have h2 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [h2]
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  · rw [hgen]; exact hasDerivAt_const _ _
  · simp [evolution]
  · intro t
    rw [hev]
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (Real.exp (-a * t) * (-a)) t := by
      have := ((hasDerivAt_id t).const_mul (-a)).exp
      simpa using this
    refine (h1.smul_const (ContinuousLinearMap.id ℂ CircleL2)).congr_deriv ?_
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [generator, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [← neg_smul]
    congr 1
    ring
  · intro t ht ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (C / Real.exp (-a * t))
    let b := @fourierBasis 1 ⟨by norm_num⟩
    let e : Fin n → CircleL2 := fun i => b (i : ℤ)
    have he : Orthonormal ℂ e :=
      b.orthonormal.comp _ (fun i j h => by simpa [Fin.ext_iff] using h)
    have := hC n e e he he
    have hs : ∀ i : Fin n, ‖⟪e i, evolution a t (e i)⟫_ℂ‖ = Real.exp (-a * t) := by
      intro i
      simp only [hev, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, hsm,
        inner_smul_right, inner_self_eq_norm_sq_to_K, he.1 i]
      simp [Complex.norm_exp]
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [div_lt_iff₀ (Real.exp_pos _)] at hn
    linarith
