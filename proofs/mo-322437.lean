import OMAStatements.S_mo_322437
import Mathlib

-- Problem: # `k`-times differentiable but not `C^k` manifolds
-- Upstream: formal-conjectures statements/mo-322437.lean:0 (declaration OMA.S_mo_322437.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_322437 Filter Topology

lemma hd0 (g : ℝ → ℝ) (C : ℝ) (h : ∀ x, |g x| ≤ C * x ^ 2) : HasDerivAt g 0 0 := by
  have g0 : g 0 = 0 := by simpa using h 0
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, g0, sub_zero, smul_zero]
  have h1 : (fun x => g x) =O[𝓝 0] (fun x : ℝ => x ^ 2) := by
    refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun x => ?_)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)] using h x
  refine h1.trans_isLittleO ?_
  have : (fun x : ℝ => x ^ 2) =o[𝓝 0] (fun x : ℝ => x ^ 1) :=
    Asymptotics.isLittleO_pow_pow (by norm_num)
  simpa using this

noncomputable def Dphi (x : ℝ) : ℝ := if x = 0 then 1 else
  1 + (1/10) * ((2 * x / (1 + x ^ 2) ^ 2) * Real.sin (1 / x) - Real.cos (1 / x) / (1 + x ^ 2))

lemma phi_hasDeriv (x : ℝ) : HasDerivAt d1ChartMap (Dphi x) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [Dphi, if_true]
    have := (hasDerivAt_id (0:ℝ)).add (hd0 (fun x => (1 / 10 : ℝ) * (x ^ 2 / (1 + x ^ 2)) * Real.sin (1 / x)) (1/10) ?_)
    · rw [add_zero] at this; exact this
    intro x
    have h1 : x ^ 2 / (1 + x ^ 2) ≤ x ^ 2 := div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg x])
    have h2 : 0 ≤ x ^ 2 / (1 + x ^ 2) := by positivity
    rw [abs_mul, abs_mul]
    have := Real.abs_sin_le_one (1 / x)
    rw [abs_of_nonneg h2, abs_of_pos (by norm_num : (0:ℝ) < 1/10)]
    nlinarith [abs_nonneg (Real.sin (1/x))]
  · simp only [Dphi, hx, if_false]
    have hp : (1 + x ^ 2) ≠ 0 := by positivity
    have hs : HasDerivAt (fun x : ℝ => Real.sin (1 / x)) (Real.cos (1 / x) * (-(x ^ 2)⁻¹)) x := by
      simp only [one_div]
      exact (Real.hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx)
    have hq : HasDerivAt (fun x : ℝ => x ^ 2 / (1 + x ^ 2)) (2 * x / (1 + x ^ 2) ^ 2) x := by
      have := ((hasDerivAt_pow 2 x)).div ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_pow 2 x)) hp
      refine this.congr_deriv ?_
      norm_num
      field_simp
      ring
    have := (hasDerivAt_id x).add (((hasDerivAt_const x (1/10 : ℝ)).mul hq).mul hs)
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp
    ring

lemma Dphi_bound (x : ℝ) : |Dphi x - 1| ≤ 1 / 5 := by
  unfold Dphi
  split_ifs with hx
  · norm_num
  have hp : 0 < 1 + x ^ 2 := by positivity
  have a1 : |2 * x / (1 + x ^ 2) ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (1 + x^2)^2), div_le_one (by positivity)]
    rw [abs_mul, abs_two]; nlinarith [abs_nonneg x, sq_abs x, sq_nonneg (|x| - 1), sq_nonneg x]
  have a2 : |Real.cos (1 / x) / (1 + x ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_one hp]; nlinarith [Real.abs_cos_le_one (1/x), sq_nonneg x]
  have a3 := Real.abs_sin_le_one (1 / x)
  have : |2 * x / (1 + x ^ 2) ^ 2 * Real.sin (1 / x)| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (2 * x / (1 + x ^ 2) ^ 2), abs_nonneg (Real.sin (1/x))]
  rw [show (1 + 1 / 10 * (2 * x / (1 + x ^ 2) ^ 2 * Real.sin (1 / x) - Real.cos (1 / x) / (1 + x ^ 2))) - 1
    = 1/10 * (2 * x / (1 + x ^ 2) ^ 2 * Real.sin (1 / x) - Real.cos (1 / x) / (1 + x ^ 2)) by ring]
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/10)]
  have := abs_sub (2 * x / (1 + x ^ 2) ^ 2 * Real.sin (1 / x)) (Real.cos (1 / x) / (1 + x ^ 2))
  linarith

lemma Dphi_pos (x : ℝ) : 0 < Dphi x := by
  have := Dphi_bound x; rw [abs_le] at this; linarith

lemma deriv_phi : deriv d1ChartMap = Dphi := funext fun x => (phi_hasDeriv x).deriv

lemma phi_strictMono : StrictMono d1ChartMap :=
  strictMono_of_hasDerivAt_pos phi_hasDeriv Dphi_pos

lemma phi_cont : Continuous d1ChartMap :=
  continuous_iff_continuousAt.2 fun x => (phi_hasDeriv x).continuousAt

lemma phi_close (x : ℝ) : |d1ChartMap x - x| ≤ 1 / 10 := by
  unfold d1ChartMap
  have h1 : x ^ 2 / (1 + x ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h2 : 0 ≤ x ^ 2 / (1 + x ^ 2) := by positivity
  rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg h2, abs_of_pos (by norm_num : (0:ℝ) < 1/10)]
  have := Real.abs_sin_le_one (1 / x)
  nlinarith [abs_nonneg (Real.sin (1/x))]

lemma phi_surj : Function.Surjective d1ChartMap := by
  refine phi_cont.surjective ?_ ?_
  · refine tendsto_atTop_mono (fun x => ?_) (tendsto_atTop_add_const_right _ (-(1/10)) tendsto_id)
    have := phi_close x; rw [abs_le] at this; simp; linarith
  · refine tendsto_atBot_mono (fun x => ?_) (tendsto_atBot_add_const_right _ (1/10) tendsto_id)
    have := phi_close x; rw [abs_le] at this; simp; linarith

lemma seq_tendsto : Tendsto (fun n : ℕ => 1 / (2 * Real.pi * ((n:ℝ) + 1))) atTop (𝓝 0) := by
  have : Tendsto (fun n : ℕ => 2 * Real.pi * ((n:ℝ) + 1)) atTop atTop := by
    apply Tendsto.const_mul_atTop (by positivity)
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have := this.inv_tendsto_atTop
  refine this.congr fun n => ?_
  simp [one_div]

lemma Dphi_seq (n : ℕ) : Dphi (1 / (2 * Real.pi * ((n:ℝ) + 1))) =
    1 - (1/10) / (1 + (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 2) := by
  have hne : (1 / (2 * Real.pi * ((n:ℝ) + 1))) ≠ 0 := by positivity
  simp only [Dphi, hne, if_false, one_div_one_div]
  have hs : Real.sin (2 * Real.pi * ((n:ℝ) + 1)) = 0 := by
    rw [show 2 * Real.pi * ((n:ℝ) + 1) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  have hc : Real.cos (2 * Real.pi * ((n:ℝ) + 1)) = 1 := by
    rw [show 2 * Real.pi * ((n:ℝ) + 1) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.cos_nat_mul_two_pi _
  rw [hs, hc]; ring

lemma Dphi_seq_tendsto : Tendsto (fun n : ℕ => Dphi (1 / (2 * Real.pi * ((n:ℝ) + 1)))) atTop (𝓝 (9/10)) := by
  simp only [Dphi_seq]
  have := ((seq_tendsto.pow 2).const_add 1)
  have := (tendsto_const_nhds (x := (1/10 : ℝ))).div this (by norm_num)
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub this
  convert this using 2 <;> norm_num

lemma Dphi_not_cont : ¬ ContinuousAt Dphi 0 := by
  intro h
  have := (h.tendsto.comp seq_tendsto)
  have h2 := tendsto_nhds_unique this Dphi_seq_tendsto
  simp [Dphi] at h2; norm_num at h2

lemma psi_hasDeriv0 : HasDerivAt d1NonInjMap 1 0 := by
  have := (hasDerivAt_id (0:ℝ)).add (hd0 (fun x => 2 * x ^ 2 * Real.sin (1 / x)) 2 ?_)
  · rw [add_zero] at this; exact this
  intro x
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_two]
  have := Real.abs_sin_le_one (1 / x)
  nlinarith [abs_nonneg (Real.sin (1/x)), sq_nonneg x]

lemma psi_diff : Differentiable ℝ d1NonInjMap := by
  intro x
  by_cases hx : x = 0
  · subst hx; exact psi_hasDeriv0.differentiableAt
  · have hs : DifferentiableAt ℝ (fun x : ℝ => Real.sin (1 / x)) x := by
      simp only [one_div]
      exact ((Real.hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx)).differentiableAt
    exact differentiableAt_id.add (((differentiableAt_const _).mul (differentiableAt_pow 2)).mul hs)

lemma psi_noninj (ε : ℝ) (hε : 0 < ε) : ¬ Set.InjOn d1NonInjMap (Set.Ioo (-ε) ε) := by
  intro hinj
  obtain ⟨n, hn⟩ := (seq_tendsto.eventually (gt_mem_nhds hε)).exists
  set a := Real.pi with ha
  set t : ℝ := 2 * a * ((n:ℝ) + 1) with ht
  have hpi : 3 < a := Real.pi_gt_three
  have hpi2 : a < 3.15 := Real.pi_lt_d2
  have htpos : 2 * a ≤ t := by
    have : (0:ℝ) ≤ n := n.cast_nonneg
    nlinarith
  set s : ℝ := t + a / 2 with hs
  have hspos : 0 < s := by linarith
  have htp : 0 < t := by linarith
  have fx : d1NonInjMap (1 / t) = 1 / t := by
    have : Real.sin t = 0 := by
      rw [ht, show 2 * a * ((n:ℝ) + 1) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi _
    simp [d1NonInjMap, this]
  have fy : d1NonInjMap (1 / s) = 1 / s + 2 * (1 / s) ^ 2 := by
    have : Real.sin s = 1 := by
      rw [hs, Real.sin_add, ht, show 2 * a * ((n:ℝ) + 1) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
      rw [Real.cos_nat_mul_two_pi, ha]
      have : Real.sin (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
        rw [show ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi _
      rw [this, Real.sin_pi_div_two]; ring
    simp [d1NonInjMap, this]
  have hyx : 1 / s < 1 / t := one_div_lt_one_div_of_lt htp (by linarith)
  have hfy : d1NonInjMap (1 / t) < d1NonInjMap (1 / s) := by
    rw [fx, fy]
    have key : 1 / s + 2 * (1 / s) ^ 2 - 1 / t = (2 * t - a / 2 * s) / (t * s ^ 2) := by
      rw [hs]; field_simp; ring
    have : 0 < (2 * t - a / 2 * s) / (t * s ^ 2) := by
      apply div_pos _ (by positivity)
      rw [hs]; nlinarith
    linarith
  have hcont : ContinuousOn d1NonInjMap (Set.Icc 0 (1 / s)) := psi_diff.continuous.continuousOn
  have h0 : d1NonInjMap 0 = 0 := by simp [d1NonInjMap]
  obtain ⟨z, hz, hzv⟩ := intermediate_value_Icc (by positivity) hcont
    (show d1NonInjMap (1 / t) ∈ Set.Icc (d1NonInjMap 0) (d1NonInjMap (1 / s)) from
      ⟨by rw [h0, fx]; positivity, hfy.le⟩)
  have hxe : 1 / t < ε := by simpa [ht, ha] using hn
  have := hinj ⟨by linarith [hz.1], by linarith [hz.2]⟩ ⟨by linarith [one_div_pos.2 htp], hxe⟩ hzv
  linarith [hz.2]

noncomputable def phiH : ℝ ≃ₜ ℝ := (phi_strictMono.orderIsoOfSurjective _ phi_surj).toHomeomorph

lemma phiH_apply (x : ℝ) : phiH x = d1ChartMap x := rfl

lemma phiH_coe : (phiH : ℝ → ℝ) = d1ChartMap := funext phiH_apply

lemma symm_hasDeriv (y : ℝ) : HasDerivAt phiH.symm (Dphi (phiH.symm y))⁻¹ y := by
  apply HasDerivAt.of_local_left_inverse phiH.symm.continuous.continuousAt (phi_hasDeriv _)
    (Dphi_pos _).ne'
  exact Eventually.of_forall fun z => by rw [← phiH_apply]; exact phiH.apply_symm_apply z

lemma Dphi_not_continuous : ¬ Continuous Dphi := fun h => Dphi_not_cont h.continuousAt

theorem OMA.solution : type_of% @OMA.S_mo_322437.main := by
  refine ⟨⟨phiH, phiH_apply, ?_, ?_, ?_, ?_⟩, ⟨psi_diff, psi_hasDeriv0, psi_noninj⟩, ?_, ?_⟩
  · rw [phiH_coe]; exact fun x => (phi_hasDeriv x).differentiableAt
  · exact fun y => (symm_hasDeriv y).differentiableAt
  · intro h
    have := h.continuous_deriv le_rfl
    rw [phiH_coe, deriv_phi] at this
    exact Dphi_not_continuous this
  · intro h
    have hc := h.continuous_deriv le_rfl
    have hE : deriv phiH.symm = fun y => (Dphi (phiH.symm y))⁻¹ :=
      funext fun y => (symm_hasDeriv y).deriv
    rw [hE] at hc
    apply Dphi_not_cont
    have h1 : ContinuousAt (fun x => (Dphi (phiH.symm (phiH x)))⁻¹) 0 :=
      (hc.comp phiH.continuous).continuousAt
    have h2 : ContinuousAt (fun x => ((Dphi (phiH.symm (phiH x)))⁻¹)⁻¹) 0 := by
      apply h1.inv₀
      simp [Dphi]
    simpa using h2
  · intro h
    apply Dphi_not_continuous
    have := (continuous_snd.comp h).comp (continuous_id.prodMk continuous_const : Continuous fun x : ℝ => (x, (1:ℝ)))
    simpa [Function.comp_def, deriv_phi] using this
  · intro E _ _ F _ _ k hk f hf
    apply contDiff_of_differentiable_iteratedFDeriv
    intro m hm
    apply hf
    have : (m : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞) := by exact_mod_cast hm
    have : m ≤ k - 1 := by exact_mod_cast this
    omega
