import OMAStatements.S_mo_327379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_327379.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ τ J D hn hc hz
  have part1 : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧ ∀ x : X, ‖τ x‖ ≤ ε * ‖x‖ + Cε * ‖J x‖ := by
    intro ε hε
    by_contra hcon
    push_neg at hcon
    choose x hx using fun n : ℕ => hcon ((n:ℝ)+1) (by positivity)
    have hne : ∀ n, ‖x n‖ ≠ 0 := by
      intro n h0
      have h1 : ‖J (x n)‖ = 0 := by
        have := hn (x n)
        rw [h0] at this
        nlinarith [norm_nonneg (J (x n)), norm_nonneg (D (x n))]
      have h2 : τ (x n) = 0 := by
        apply hz (fun _ => x n) (τ (x n))
        · intro _; rw [h0]; norm_num
        · rw [Metric.tendsto_atTop]
          intro e he
          exact ⟨0, fun m _ => by rw [dist_zero_right, h1]; exact he⟩
        · exact tendsto_const_nhds
      have := hx n
      rw [h0, h1, h2] at this
      simp at this
    have hpos : ∀ n, 0 < ‖x n‖ := fun n => lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hne n))
    set u : ℕ → X := fun n => (‖x n‖)⁻¹ • x n with hu
    have hnu : ∀ n, ‖u n‖ ≤ 1 := by
      intro n
      have hp := hpos n
      simp only [hu, norm_smul, norm_inv, norm_norm]
      rw [inv_mul_cancel₀ hp.ne']
    have hgt : ∀ n : ℕ, ε + ((n:ℝ)+1) * ‖J (u n)‖ < ‖τ (u n)‖ := by
      intro n
      have h := hx n
      have e1 : ‖τ (u n)‖ = ‖x n‖⁻¹ * ‖τ (x n)‖ := by
        simp only [hu, map_smul, norm_smul, norm_inv, norm_norm]
      have e2 : ‖J (u n)‖ = ‖x n‖⁻¹ * ‖J (x n)‖ := by
        simp only [hu, map_smul, norm_smul, norm_inv, norm_norm]
      rw [e1, e2]
      have hp := hpos n
      have : ‖x n‖⁻¹ * (ε * ‖x n‖ + ((n:ℝ)+1) * ‖J (x n)‖) < ‖x n‖⁻¹ * ‖τ (x n)‖ :=
        mul_lt_mul_of_pos_left h (inv_pos.2 hp)
      calc ε + ((n:ℝ)+1) * (‖x n‖⁻¹ * ‖J (x n)‖)
          = ‖x n‖⁻¹ * (ε * ‖x n‖ + ((n:ℝ)+1) * ‖J (x n)‖) := by field_simp
        _ < _ := this
    obtain ⟨φ, y, hφ, hy⟩ := hc u hnu
    have hb : ∀ n, ‖τ (u n)‖ ≤ ‖τ‖ := fun n => by
      have := τ.le_opNorm (u n)
      nlinarith [norm_nonneg (τ (u n)), norm_nonneg τ, hnu n]
    have hJ : Filter.Tendsto (fun n => J (u n)) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : ∀ n : ℕ, ‖J (u n)‖ ≤ ‖τ‖ * (1 / ((n:ℝ)+1)) := by
        intro n
        have h1 := hgt n
        have h2 := hb n
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        nlinarith [norm_nonneg (J (u n))]
      refine squeeze_zero (fun n => norm_nonneg _) this ?_
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖τ‖
    have hy0 : y = 0 := by
      apply hz (u ∘ φ) y (fun n => hnu _)
      · exact hJ.comp hφ.tendsto_atTop
      · exact hy
    rw [hy0, tendsto_zero_iff_norm_tendsto_zero] at hy
    have := (hy.eventually (gt_mem_nhds hε)).exists
    obtain ⟨k, hk⟩ := this
    have := hgt (φ k)
    nlinarith [norm_nonneg (J (u (φ k))), (Nat.cast_nonneg (φ k) : (0:ℝ) ≤ φ k)]
  refine ⟨part1, ?_⟩
  intro C hC
  obtain ⟨Ce, hCe, h⟩ := part1 (1 / (C + 1)) (by positivity)
  refine ⟨1 + 2 * C * Ce ^ 2, by positivity, fun x => ?_⟩
  have h1 := h x
  have h0 := norm_nonneg (τ x)
  have hsq : ‖τ x‖ ^ 2 ≤ 2 * (1 / (C + 1)) ^ 2 * ‖x‖ ^ 2 + 2 * Ce ^ 2 * ‖J x‖ ^ 2 := by
    nlinarith [sq_nonneg (1 / (C + 1) * ‖x‖ - Ce * ‖J x‖), sq_nonneg (‖τ x‖),
      mul_self_nonneg (1 / (C + 1) * ‖x‖ + Ce * ‖J x‖), norm_nonneg x, norm_nonneg (J x),
      mul_nonneg (div_nonneg zero_le_one (by positivity : (0:ℝ) ≤ C + 1)) (norm_nonneg x),
      mul_nonneg hCe.le (norm_nonneg (J x))]
  have hc2 : 2 * C * (1 / (C + 1)) ^ 2 ≤ 1 := by
    rw [show 2 * C * (1 / (C + 1)) ^ 2 = 2 * C / (C + 1) ^ 2 by field_simp, div_le_one (by positivity)]
    nlinarith [sq_nonneg (C - 1)]
  have := hn x
  have hD := sq_nonneg ‖D x‖
  have e : C * ‖τ x‖ ^ 2 ≤ C * (2 * (1 / (C + 1)) ^ 2 * ‖x‖ ^ 2 + 2 * Ce ^ 2 * ‖J x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hsq hC.le
  have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hc2 hx2]
