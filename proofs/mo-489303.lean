import OMAStatements.S_mo_489303
import Mathlib

open Complex Filter MeasureTheory Topology


noncomputable def F (z : ℂ) : ℂ := I * (z - I) ^ 4 + 2 * I * (z - I) ^ 2
noncomputable def F' (z : ℂ) : ℂ := 4 * I * (z - I) ^ 3 + 4 * I * (z - I)

lemma hasDerivAt_F (z : ℂ) : HasDerivAt F (F' z) z := by
  have h1 : HasDerivAt (fun z : ℂ => z - I) 1 z := (hasDerivAt_id z).sub_const I
  have := ((h1.pow 4).const_mul I).add ((h1.pow 2).const_mul (2 * I))
  have e : F = (fun y => I * ((fun z => z - I) ^ 4) y) + fun y => 2 * I * ((fun z => z - I) ^ 2) y := by
    funext y; simp [F]
  rw [e]; exact this.congr_deriv (by unfold F'; push_cast; ring)

lemma deriv_F : deriv F = F' := funext fun z => (hasDerivAt_F z).deriv

lemma deriv_F' : deriv F' = fun z => 12 * I * (z - I) ^ 2 + 4 * I := by
  funext z
  have h1 : HasDerivAt (fun z : ℂ => z - I) 1 z := (hasDerivAt_id z).sub_const I
  have := ((h1.pow 3).const_mul (4 * I)).add (h1.const_mul (4 * I))
  have e : F' = (fun y => 4 * I * ((fun z => z - I) ^ 3) y) + fun y => 4 * I * (y - I) := by
    funext y; simp [F']
  rw [e, this.deriv]; push_cast; ring

lemma diff_F : Differentiable ℂ F := fun z => (hasDerivAt_F z).differentiableAt

lemma re_F (n a b : ℝ) : (I * (n : ℂ) * F (a + b * I)).re =
    -n * (a ^ 4 - 6 * a ^ 2 * (b - 1) ^ 2 + (b - 1) ^ 4 + 2 * a ^ 2 - 2 * (b - 1) ^ 2) := by
  simp only [F, pow_succ, pow_zero, mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re,
    ofReal_im, I_re, I_im, one_re, one_im, re_ofNat, im_ofNat]; ring

lemma re_F_real (n a : ℝ) : (I * (n : ℂ) * F a).re =
    -n * (a ^ 4 - 6 * a ^ 2 + 1 + 2 * a ^ 2 - 2) := by
  have := re_F n a 0; simp only [ofReal_zero, zero_mul, add_zero] at this; rw [this]; ring

lemma F_line (x : ℝ) : I * F (x + (1:ℝ) * I) = ((-(x ^ 4 + 2 * x ^ 2) : ℝ) : ℂ) := by
  simp [F]; ring_nf; simp [I_sq]; ring

lemma crit (x : ℝ) (h : F' x = 0) : x = 0 := by
  simp only [F'] at h
  have h2 : (x - I) * ((x - I) ^ 2 + 1) = 0 := by
    have : 4 * I * ((x - I) * ((x - I) ^ 2 + 1)) = 0 := by rw [← h]; ring
    simpa [I_ne_zero] using this
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have := congrArg Complex.im h3; simp at this
  · have := congrArg Complex.im h3; simp [pow_two] at this; linarith


lemma shift_line (g : ℂ → ℂ) (hg : Differentiable ℂ g) (c : ℝ)
    (h0 : Integrable (fun x : ℝ => g x)) (hc : Integrable (fun x : ℝ => g (x + c * I)))
    (hv : Tendsto (fun T : ℝ => ∫ y in (0:ℝ)..c, g (T + y * I)) atTop (𝓝 0))
    (hv' : Tendsto (fun T : ℝ => ∫ y in (0:ℝ)..c, g (-T + y * I)) atTop (𝓝 0)) :
    ∫ x : ℝ, g x = ∫ x : ℝ, g (x + c * I) := by
  have L1 := intervalIntegral_tendsto_integral hc tendsto_neg_atTop_atBot tendsto_id
  have L2 := intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  have C : ∀ T : ℝ, (∫ x : ℝ in -T..T, g x) - (∫ x : ℝ in -T..T, g (x + c * I))
      + I * (∫ y : ℝ in (0:ℝ)..c, g (T + y * I)) - I * (∫ y : ℝ in (0:ℝ)..c, g (-T + y * I)) = 0 := by
    intro T
    have := integral_boundary_rect_eq_zero_of_differentiableOn g (-T) (T + c * I) hg.differentiableOn
    simp only [neg_re, ofReal_re, add_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero, add_im, mul_im, neg_im, neg_zero, zero_add, smul_eq_mul] at this
    simpa only [ofReal_zero, zero_mul, add_zero, ofReal_neg] using this
  have E : (fun T : ℝ => ∫ x : ℝ in -T..T, g x) = fun T => (∫ x : ℝ in -T..T, g (x + c * I))
      - I * (∫ y : ℝ in (0:ℝ)..c, g (T + y * I)) + I * (∫ y : ℝ in (0:ℝ)..c, g (-T + y * I)) := by
    funext T; have := C T; linear_combination this
  simp only [id] at L1 L2
  have L3 := (L1.sub (hv.const_mul I)).add (hv'.const_mul I)
  simp only [mul_zero, sub_zero, add_zero] at L3
  have L4 : Tendsto (fun T : ℝ => ∫ x : ℝ in -T..T, g x) atTop (𝓝 (∫ x : ℝ, g (x + c * I))) := by
    rw [E]; exact L3
  exact tendsto_nhds_unique L2 L4

lemma norm_g_le (n : ℝ) (hn : 0 < n) (a b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ‖Complex.exp (I * (n : ℂ) * F (a + b * I))‖ ≤ Real.exp (n * (33/4)) * Real.exp (-n * a ^ 2) := by
  rw [Complex.norm_exp, re_F, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hs : (b - 1) ^ 2 ≤ 1 := by nlinarith
  have hP : a ^ 2 - 33/4 ≤ a ^ 4 - 6 * a ^ 2 * (b - 1) ^ 2 + (b - 1) ^ 4 + 2 * a ^ 2 - 2 * (b - 1) ^ 2 := by
    nlinarith [sq_nonneg (a ^ 2 - 5/2), sq_nonneg ((b-1)^2), mul_le_mul_of_nonneg_left hs (sq_nonneg a)]
  nlinarith

lemma norm_g_le_real (n : ℝ) (hn : 0 < n) (a : ℝ) :
    ‖Complex.exp (I * (n : ℂ) * F a)‖ ≤ Real.exp (n * (33/4)) * Real.exp (-n * a ^ 2) := by
  have := norm_g_le n hn a 0 le_rfl zero_le_one
  simpa using this

lemma integrable_bound (n : ℝ) (hn : 0 < n) :
    Integrable (fun a : ℝ => Real.exp (n * (33/4)) * Real.exp (-n * a ^ 2)) :=
  (integrable_exp_neg_mul_sq hn).const_mul _

lemma integrable_g0 (n : ℝ) (hn : 0 < n) :
    Integrable (fun x : ℝ => Complex.exp (I * (n : ℂ) * F x)) := by
  refine Integrable.mono' (integrable_bound n hn) ?_ (ae_of_all _ fun a => norm_g_le_real n hn a)
  exact (Continuous.cexp (continuous_const.mul ((diff_F.continuous).comp continuous_ofReal))).aestronglyMeasurable

lemma integrable_g1 (n : ℝ) (hn : 0 < n) :
    Integrable (fun x : ℝ => Complex.exp (I * (n : ℂ) * F (x + (1:ℝ) * I))) := by
  refine Integrable.mono' (integrable_bound n hn) ?_ (ae_of_all _ fun a => norm_g_le n hn a 1 zero_le_one le_rfl)
  exact (Continuous.cexp (continuous_const.mul ((diff_F.continuous).comp
    (continuous_ofReal.add continuous_const)))).aestronglyMeasurable

lemma vert_tendsto (n : ℝ) (hn : 0 < n) :
    Tendsto (fun T : ℝ => Real.exp (n * (33/4)) * Real.exp (-n * T ^ 2) * |(1:ℝ) - 0|) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => -n * T ^ 2) atTop atBot := by
    have : Tendsto (fun T : ℝ => n * T ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop hn
    have h2 := tendsto_neg_atTop_atBot.comp this
    refine h2.congr fun T => ?_
    simp [neg_mul]
  have := (Real.tendsto_exp_atBot.comp h1).const_mul (Real.exp (n * (33/4)))
  simpa using this

lemma shift_F (n : ℝ) (hn : 0 < n) :
    (∫ x : ℝ, Complex.exp (I * (n : ℂ) * F x)) = ∫ x : ℝ, Complex.exp (I * (n : ℂ) * F (x + (1:ℝ) * I)) := by
  apply shift_line (fun z => Complex.exp (I * (n : ℂ) * F z))
  · exact fun z => ((diff_F z).const_mul _).cexp
  · exact integrable_g0 n hn
  · exact integrable_g1 n hn
  · refine squeeze_zero_norm (fun T => ?_) (vert_tendsto n hn)
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    simp only [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at hy
    exact norm_g_le n hn T y hy.1.le hy.2
  · refine squeeze_zero_norm (fun T => ?_) (vert_tendsto n hn)
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    simp only [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at hy
    have := norm_g_le n hn (-T) y hy.1.le hy.2
    simpa [neg_sq] using this


lemma K_eq (n : ℝ) (hn : 0 < n) :
    Real.sqrt n * ∫ x : ℝ, Real.exp (-n * (x ^ 4 + 2 * x ^ 2)) =
      ∫ u : ℝ, Real.exp (-(u ^ 4 / n) - 2 * u ^ 2) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have h := Measure.integral_comp_mul_left (fun u : ℝ => Real.exp (-(u ^ 4 / n) - 2 * u ^ 2)) (Real.sqrt n)
  have e : ∀ x : ℝ, Real.exp (-((Real.sqrt n * x) ^ 4 / n) - 2 * (Real.sqrt n * x) ^ 2) =
      Real.exp (-n * (x ^ 4 + 2 * x ^ 2)) := by
    intro x
    congr 1
    have h2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
    have h4 : Real.sqrt n ^ 4 = n ^ 2 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h2]
    rw [mul_pow, mul_pow, h4, h2]; field_simp; ring
  simp only [e] at h
  rw [h, smul_eq_mul, abs_inv, abs_of_pos hs, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

lemma K_tendsto : Tendsto (fun n : ℝ => ∫ u : ℝ, Real.exp (-(u ^ 4 / n) - 2 * u ^ 2)) atTop
    (𝓝 (Real.sqrt (Real.pi / 2))) := by
  rw [← integral_gaussian 2]
  apply tendsto_integral_filter_of_dominated_convergence (fun u => Real.exp (-2 * u ^ 2))
  · exact Eventually.of_forall fun n => (by fun_prop : Continuous fun u : ℝ => Real.exp (-(u ^ 4 / n) - 2 * u ^ 2)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
    refine ae_of_all _ fun u => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have : 0 ≤ u ^ 4 / n := div_nonneg (by positivity) hn.le
    linarith
  · exact integrable_exp_neg_mul_sq two_pos
  · refine ae_of_all _ fun u => ?_
    have h1 : Tendsto (fun n : ℝ => u ^ 4 / n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 := ((h1.neg.sub_const (2 * u ^ 2))).rexp
    convert h2 using 2; ring_nf

lemma integrand_eq (n x : ℝ) : Complex.exp (I * (n : ℂ) * F (x + (1:ℝ) * I)) =
    ((Real.exp (-n * (x ^ 4 + 2 * x ^ 2)) : ℝ) : ℂ) := by
  rw [show I * (n : ℂ) * F (x + (1:ℝ) * I) = (n : ℂ) * (I * F (x + (1:ℝ) * I)) by ring, F_line,
    ofReal_exp]
  push_cast; ring_nf

lemma I_eq (n : ℝ) (hn : 0 < n) : (∫ x : ℝ, Complex.exp (I * (n : ℂ) * F x)) =
    ((∫ x : ℝ, Real.exp (-n * (x ^ 4 + 2 * x ^ 2)) : ℝ) : ℂ) := by
  rw [shift_F n hn, ← integral_complex_ofReal]
  simp only [integrand_eq]

lemma IF1 : I * F ((0:ℝ) + (1:ℝ) * I) = 0 := by
  have := F_line 0; simpa using this

lemma IF0 : I * F ((0:ℝ) : ℂ) = 1 := by
  simp [F]; ring_nf; simp [I_sq]; norm_num

lemma J_tendsto : Tendsto (fun n : ℝ => Real.sqrt n * ∫ x : ℝ, Real.exp (-n * (x ^ 4 + 2 * x ^ 2)))
    atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
  refine K_tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  exact (K_eq n hn).symm

lemma J_tendsto0 : Tendsto (fun n : ℝ => Real.exp (-n) * ∫ x : ℝ, Real.exp (-n * (x ^ 4 + 2 * x ^ 2)))
    atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℝ => Real.exp (-n)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h3 : Tendsto (fun n : ℝ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have := (h1.mul J_tendsto).mul h3
  rw [zero_mul, zero_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_489303.main := by
  refine ⟨⟨F, diff_F, ⟨0, ?_, ?_⟩, 0, 1, one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [deriv_F]; simp [F']; ring_nf; simp [I_sq]
  · rw [deriv_F, deriv_F']; simp; ring_nf; simp [I_sq]
  · rw [deriv_F, deriv_F']; simp
  · refine ⟨?_, ?_, ?_⟩
    · rw [deriv_F]; simp [F']
    · intro x; rw [F_line, F_line]; simp only [ofReal_im]
    · intro x hx; rw [F_line, F_line]; simp only [ofReal_re]
      have : 0 < x ^ 2 := by positivity
      nlinarith [sq_nonneg x]
  · intro n hn
    exact ⟨integrable_g0 n hn, shift_F n hn⟩
  · rw [IF1]
    have := (continuous_ofReal.tendsto _).comp J_tendsto
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
    simp only [Function.comp, mul_zero, Complex.exp_zero, mul_one, I_eq n hn, ofReal_mul]
  · intro x₀ hx₀
    rw [deriv_F] at hx₀
    have h0 := crit x₀ hx₀
    subst h0
    refine ⟨?_, ?_⟩
    · rw [IF1, IF0]; simp
    · rw [IF0]
      have := (continuous_ofReal.tendsto _).comp J_tendsto0
      simp only [ofReal_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
      simp only [Function.comp, mul_one, I_eq n hn, ofReal_mul, ofReal_exp, ofReal_neg]
  · refine ⟨?_, ?_, ?_⟩
    · simp
    · intro x; simp [pow_two]
    · intro x hx; simp [pow_two]
      have : 0 < x ^ 2 := by positivity
      nlinarith
  · intro n hn
    have e : ∀ x : ℝ, Complex.exp (I * (n : ℂ) * (I * (x : ℂ) ^ 2)) = ((Real.exp (-n * x ^ 2) : ℝ) : ℂ) := by
      intro x
      rw [ofReal_exp]; congr 1; push_cast; ring_nf; simp [I_sq]
    simp only [e]
    rw [integral_complex_ofReal, integral_gaussian]
