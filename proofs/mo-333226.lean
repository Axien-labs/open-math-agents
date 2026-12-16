import OMAStatements.S_mo_333226
import Mathlib

open Filter Topology

namespace OMA_mo333226

lemma ev01 : ∀ᶠ x in nhdsWithin (1:ℝ) (Set.Iio 1), x ∈ Set.Ioo (0:ℝ) 1 :=
  Ioo_mem_nhdsLT (by norm_num)

lemma summ_g (a : ℕ → ℝ) (g : ℝ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hS : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun i => a i * x ^ i))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    Summable (fun i => a i * x ^ i * g (x ^ i)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc).exists_bound_of_continuousOn hg
  refine Summable.of_norm_bounded ((hS x hx).mul_left M) (fun i => ?_)
  have hxi : x ^ i ∈ Set.Icc (0:ℝ) 1 := ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2.le⟩
  have h1 := hM _ hxi
  have h2 : 0 ≤ a i * x ^ i := mul_nonneg (ha i) (pow_nonneg hx.1 _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2]
  rw [Real.norm_eq_abs] at h1
  nlinarith

lemma mono (a : ℕ → ℝ) (L : ℝ)
    (hL : Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i)
      (nhdsWithin 1 (Set.Iio 1)) (nhds L)) (k : ℕ) :
    Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i * (x ^ i) ^ k)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (L / (k + 1))) := by
  have hpow : Tendsto (fun x : ℝ => x ^ (k+1)) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 1 (Set.Iio 1)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have : Tendsto (fun x : ℝ => x ^ (k+1)) (𝓝 1) (𝓝 (1 ^ (k+1))) :=
        (continuous_pow (k+1)).tendsto 1
      rw [one_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [ev01] with x hx
      exact pow_lt_one₀ hx.1.le hx.2 (by omega)
  have h1 := hL.comp hpow
  have hG : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range (k+1), x ^ j) (nhdsWithin 1 (Set.Iio 1))
      (nhds ((k:ℝ)+1)) := by
    have : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range (k+1), x ^ j) (𝓝 1)
        (𝓝 (∑ j ∈ Finset.range (k+1), (1:ℝ) ^ j)) :=
      (continuous_finsetSum _ (fun j _ => continuous_pow j)).tendsto 1
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := h1.div hG (by positivity)
  refine h2.congr' ?_
  filter_upwards [ev01] with x hx
  show (1 - x ^ (k+1)) * _ / _ = _
  have hGpos : 0 < ∑ j ∈ Finset.range (k+1), x ^ j := by
    rw [Finset.sum_range_succ']
    have : 0 ≤ ∑ j ∈ Finset.range k, x ^ (j+1) :=
      Finset.sum_nonneg (fun j _ => pow_nonneg hx.1.le _)
    simp; linarith
  have hgeom := geom_sum_mul x (k+1)
  have he : ∀ i, a i * x ^ i * (x ^ i) ^ k = a i * (x^(k+1)) ^ i := fun i => by ring
  simp_rw [he]
  rw [div_eq_iff hGpos.ne']
  have : 1 - x ^ (k+1) = (1 - x) * ∑ j ∈ Finset.range (k+1), x ^ j := by linarith
  rw [this]; ring

lemma poly (a : ℕ → ℝ) (L : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hS : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun i => a i * x ^ i))
    (hL : Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i)
      (nhdsWithin 1 (Set.Iio 1)) (nhds L)) (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i * p.eval (x ^ i))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (L * ∫ t in (0:ℝ)..1, p.eval t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    simp only [Polynomial.eval_add]
    rw [intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
      (q.continuous.intervalIntegrable _ _), mul_add]
    refine h.congr' ?_
    filter_upwards [ev01] with x hx
    have hx' : x ∈ Set.Ico (0:ℝ) 1 := ⟨hx.1.le, hx.2⟩
    rw [← mul_add, ← Summable.tsum_add (summ_g a _ ha hS p.continuous.continuousOn x hx')
      (summ_g a _ ha hS q.continuous.continuousOn x hx')]
    congr 1; congr 1; ext i; ring
  | monomial k c =>
    simp only [Polynomial.eval_monomial]
    have h := (mono a L hL k).const_mul c
    have hI : ∫ t in (0:ℝ)..1, c * t ^ k = c / (k+1) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; simp; ring
    rw [hI]
    convert h using 1
    · ext x
      rw [mul_left_comm c (1-x)]; congr 1; rw [← tsum_mul_left]; exact tsum_congr (fun i => by ring)
    · field_simp

lemma final_ineq (x L δ Tg Tp S Ig Ip : ℝ) (hδ : 0 < δ) (hx : 0 < 1 - x) (hS0 : 0 ≤ S)
    (hA : |Tg - Tp| ≤ δ * S) (hB : |Ig - Ip| ≤ δ) (h1 : |(1-x)*Tp - L*Ip| < δ)
    (h2 : |(1-x)*S - L| < 1) : |(1-x)*Tg - L*Ig| < δ * (2*|L| + 2) := by
  have e : (1-x)*Tg - L*Ig = (1-x)*(Tg-Tp) + ((1-x)*Tp - L*Ip) + L*(Ip - Ig) := by ring
  rw [e]
  have hS1 : (1-x)*S < |L| + 1 := by
    have := (abs_lt.mp h2).2; have := le_abs_self L; linarith
  have t1 : |(1-x)*(Tg-Tp)| ≤ δ * ((1-x)*S) := by
    rw [abs_mul, abs_of_pos hx]
    nlinarith
  have t3 : |L*(Ip - Ig)| ≤ |L| * δ := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)
  calc _ ≤ |(1-x)*(Tg-Tp) + ((1-x)*Tp - L*Ip)| + |L*(Ip - Ig)| := abs_add_le _ _
    _ ≤ |(1-x)*(Tg-Tp)| + |(1-x)*Tp - L*Ip| + |L*(Ip - Ig)| := by
        gcongr; exact abs_add_le _ _
    _ < δ * (|L|+1) + δ + |L| * δ := by
        have : δ * ((1-x)*S) < δ * (|L|+1) := mul_lt_mul_of_pos_left hS1 hδ
        linarith
    _ = _ := by ring


end OMA_mo333226

open OMA_mo333226 in
theorem OMA.solution : type_of% @OMA.S_mo_333226.main := by
  intro a L g ha hS hL hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 < 2 * |L| + 2 := by positivity
  set δ := ε / (2 * |L| + 2) with hδdef
  have hδ : 0 < δ := div_pos hε hC
  have hεδ : δ * (2 * |L| + 2) = ε := by rw [hδdef]; field_simp
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg δ hδ
  have hP := Metric.tendsto_nhds.mp (poly a L ha hS hL p) δ hδ
  have hL1 := Metric.tendsto_nhds.mp hL 1 one_pos
  filter_upwards [hP, hL1, ev01] with x h1 h2 hx
  have hx' : x ∈ Set.Ico (0:ℝ) 1 := ⟨hx.1.le, hx.2⟩
  rw [Real.dist_eq] at h1 h2 ⊢
  rw [← hεδ]
  have hpc : ContinuousOn (fun t => p.eval t) (Set.Icc (0:ℝ) 1) := p.continuous.continuousOn
  refine final_ineq x L δ _ _ _ _ _ hδ (by linarith [hx.2]) (tsum_nonneg (fun i =>
    mul_nonneg (ha i) (pow_nonneg hx.1.le _))) ?_ ?_ h1 h2
  · rw [← Summable.tsum_sub (summ_g a g ha hS hg x hx') (summ_g a _ ha hS hpc x hx')]
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded (((hS x hx').hasSum).mul_left δ) (fun i => ?_)
    have hxi : x ^ i ∈ Set.Icc (0:ℝ) 1 := ⟨pow_nonneg hx.1.le _, pow_le_one₀ hx.1.le hx.2.le⟩
    have h3 := hp _ hxi
    have h4 : 0 ≤ a i * x ^ i := mul_nonneg (ha i) (pow_nonneg hx.1.le _)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg h4, abs_sub_comm]
    nlinarith
  · rw [← intervalIntegral.integral_sub
      (hg.intervalIntegrable_of_Icc zero_le_one) (p.continuous.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := δ) (f := fun t => g t - p.eval t) (fun t ht => by
        have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
          rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp t ht').le)
    simpa using this
