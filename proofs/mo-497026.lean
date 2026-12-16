import OMAStatements.S_mo_497026
import Mathlib

open Complex OMA.S_mo_497026

namespace X

noncomputable def F (w : ℂ) : ℂ := ∑' m : ℤ, 1 / (w + m) ^ 2

lemma hasSum_P (τ : UpperHalfPlane) (z : ℂ) :
    HasSum (fun p : ℤ × ℤ => 1 / (z - ((p.2 : ℂ) + p.1 * (τ : ℂ))) ^ 2 - 1 / ((p.2 : ℂ) + p.1 * (τ : ℂ)) ^ 2)
      ((tauPeriodPair τ).weierstrassP z) := by
  have h := (tauPeriodPair τ).hasSum_weierstrassP z
  rw [← ((tauPeriodPair τ).latticeEquivProd.symm.toEquiv.trans (Equiv.refl _)).hasSum_iff] at h
  rw [← (Equiv.prodComm ℤ ℤ).hasSum_iff]
  convert h using 1
  funext p
  have := (tauPeriodPair τ).latticeEquiv_symm_apply p
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.refl_apply, LinearEquiv.coe_toEquiv,
    Equiv.coe_prodComm, Prod.fst_swap, Prod.snd_swap]
  rw [this]
  simp [tauPeriodPair]

lemma eis_eq (τ : UpperHalfPlane) (n m : ℤ) :
    EisensteinSeries.eisSummand 2 ![n, m] τ = 1 / ((m : ℂ) + n * (τ : ℂ)) ^ 2 := by
  rw [EisensteinSeries.eisSummand]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [zpow_neg, one_div, add_comm]
  norm_cast

lemma hasSum_rows (τ : UpperHalfPlane) (z : ℂ) :
    HasSum (fun n : ℤ => F (z - n * (τ : ℂ)) - EisensteinSeries.e2Summand n τ)
      ((tauPeriodPair τ).weierstrassP z) := by
  have h := hasSum_P τ z
  apply h.prod_fiberwise
  intro n
  have hs := h.summable.prod_factor n
  have he : Summable (fun m : ℤ => 1 / ((m : ℂ) + n * (τ : ℂ)) ^ 2) :=
    (EisensteinSeries.e2Summand_summable n τ).congr (fun m => eis_eq τ n m)
  have hA : Summable (fun m : ℤ => 1 / (z - ((m : ℂ) + n * (τ : ℂ))) ^ 2) :=
    (hs.add he).congr (fun m => by ring)
  have h1 : F (z - n * (τ : ℂ)) = ∑' m : ℤ, 1 / (z - ((m : ℂ) + n * (τ : ℂ))) ^ 2 := by
    rw [F, ← (Equiv.neg ℤ).tsum_eq]
    congr 1
    funext m
    simp only [Equiv.neg_apply, Int.cast_neg]
    congr 2
    ring
  have h2 : EisensteinSeries.e2Summand n τ = ∑' m : ℤ, 1 / ((m : ℂ) + n * (τ : ℂ)) ^ 2 := by
    simp only [EisensteinSeries.e2Summand, eis_eq]
  rw [h1, h2]
  exact hA.hasSum.sub he.hasSum

lemma symm_of (f : ℤ → ℂ) (a : ℂ) (h : HasSum f a) : HasSum f a (SummationFilter.symmetricIcc ℤ) :=
  h.mono_left SummationFilter.LeAtTop.le_atTop


lemma sin_ne (u : ℂ) (hu : u.im ≠ 0) : Complex.sin (Real.pi * u) ≠ 0 := by
  intro h
  rw [Complex.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have h1 : (Real.pi * u).im = Real.pi * u.im := by simp
  have h2 : ((k : ℂ) * Real.pi).im = 0 := by simp
  rw [hk, h2] at h1
  rcases mul_eq_zero.mp h1.symm with h | h
  · exact Real.pi_ne_zero h
  · exact hu h

lemma F_neg (w : ℂ) : F (-w) = F w := by
  rw [F, F, ← (Equiv.neg ℤ).tsum_eq]
  congr 1
  funext m
  simp only [Equiv.neg_apply, Int.cast_neg]
  rw [show -w + -(m : ℂ) = -(w + m) by ring, neg_sq]

lemma F_eq_pos (w : ℂ) (hw : 0 < w.im) :
    F w = (Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * w) ^ 2 := by
  have h := EisensteinSeries.qExpansion_identity (k := 1) le_rfl ⟨w, hw⟩
  have hq : ‖cexp (2 * Real.pi * I * w)‖ < 1 := by
    have := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨w, hw⟩
    simpa using this
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h
  rw [tsum_coe_mul_geometric_of_norm_lt_one hq] at h
  rw [F, show (fun m : ℤ => 1 / (w + m) ^ 2) = fun m : ℤ => 1 / (w + m) ^ (1 + 1) by norm_num]
  rw [h]
  have hs := sin_ne w hw.ne'
  set a := cexp (Real.pi * I * w) with ha
  have hq2 : cexp (2 * Real.pi * I * w) = a ^ 2 := by
    rw [ha, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsin : Complex.sin (Real.pi * w) = (a⁻¹ - a) * I / 2 := by
    rw [Complex.sin, ha, ← Complex.exp_neg]; congr 3 <;> ring_nf
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  have h1 : 1 - a ^ 2 ≠ 0 := by
    intro h0
    rw [← hq2] at h0
    have : cexp (2 * Real.pi * I * w) = 1 := by linear_combination -h0
    rw [this] at hq; simp at hq
  rw [hq2]
  rw [hsin] at hs ⊢
  field_simp
  ring_nf
  rw [Complex.I_pow_four, one_mul]

lemma F_eq (w : ℂ) (hw : w.im ≠ 0) :
    F w = (Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * w) ^ 2 := by
  rcases lt_or_gt_of_ne hw with h | h
  · rw [← F_neg, F_eq_pos (-w) (by simpa using h)]
    rw [show (Real.pi : ℂ) * -w = -(Real.pi * w) by ring, Complex.sin_neg, neg_sq]
  · exact F_eq_pos w h

lemma integral_zero (w : ℂ) (hw : w.im ≠ 0) :
    ∫ t in (0:ℝ)..1, (Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * (w + t)) ^ 2 = 0 := by
  have hne : ∀ u : ℂ, u.im = w.im → Complex.sin (Real.pi * u) ≠ 0 := fun u hu =>
    sin_ne u (by rw [hu]; exact hw)
  have hne' : ∀ t : ℝ, Complex.sin (Real.pi * (w + t)) ≠ 0 := fun t => hne _ (by simp)
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => -(Real.pi : ℂ) * (Complex.cos (Real.pi * (w + s)) / Complex.sin (Real.pi * (w + s))))
      ((Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * (w + t)) ^ 2) t := by
    intro t
    have hin : HasDerivAt (fun u : ℂ => (Real.pi : ℂ) * (w + u)) (Real.pi) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_add w).const_mul (Real.pi : ℂ)
    have hc := (Complex.hasDerivAt_cos _).comp (t : ℂ) hin
    have hs := (Complex.hasDerivAt_sin _).comp (t : ℂ) hin
    have hd := ((hc.div hs (hne' t)).const_mul (-(Real.pi : ℂ))).comp_ofReal
    convert hd using 1
    · funext s; simp only [Function.comp_apply, Pi.div_apply]
    · simp only [Function.comp_apply]
      have h2 := Complex.sin_sq_add_cos_sq (Real.pi * (w + t))
      set S := Complex.sin (Real.pi * (w + t))
      set C := Complex.cos (Real.pi * (w + t))
      have key : -(Real.pi : ℂ) * ((-S * Real.pi * S - C * (C * Real.pi)) / S ^ 2) =
          (Real.pi : ℂ) ^ 2 * (S ^ 2 + C ^ 2) / S ^ 2 := by ring
      rw [key, h2, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)]
  · simp only [Complex.ofReal_one, Complex.ofReal_zero, add_zero]
    rw [show (Real.pi : ℂ) * (w + 1) = Real.pi * w + Real.pi by ring,
      Complex.sin_add_pi, Complex.cos_add_pi, neg_div_neg_eq, sub_self]
  · apply Continuous.intervalIntegrable
    apply Continuous.div continuous_const _ (fun t => pow_ne_zero 2 (hne' t))
    fun_prop


lemma sin_lower (u : ℂ) :
    (Real.exp (Real.pi * |u.im|) - Real.exp (-(Real.pi * |u.im|))) / 2 ≤
      ‖Complex.sin (Real.pi * u)‖ := by
  have hs : Complex.sin (Real.pi * u) =
      (cexp (-(Real.pi * u * I)) - cexp (Real.pi * u * I)) * I / 2 := by
    rw [Complex.sin, neg_mul]
  have h1 : ‖cexp (-(Real.pi * u * I))‖ = Real.exp (Real.pi * u.im) := by
    rw [Complex.norm_exp]; congr 1; simp
  have h2 : ‖cexp (Real.pi * u * I)‖ = Real.exp (-(Real.pi * u.im)) := by
    rw [Complex.norm_exp]; congr 1; simp
  have hn : ‖Complex.sin (Real.pi * u)‖ =
      ‖cexp (-(Real.pi * u * I)) - cexp (Real.pi * u * I)‖ / 2 := by
    rw [hs, norm_div, norm_mul, Complex.norm_I, mul_one]; simp
  rw [hn]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rcases le_total 0 u.im with h | h
  · rw [abs_of_nonneg h]
    calc _ = ‖cexp (-(Real.pi * u * I))‖ - ‖cexp (Real.pi * u * I)‖ := by rw [h1, h2]
      _ ≤ _ := norm_sub_norm_le _ _
  · rw [abs_of_nonpos h, mul_neg, neg_neg]
    calc _ = ‖cexp (Real.pi * u * I)‖ - ‖cexp (-(Real.pi * u * I))‖ := by rw [h1, h2]
      _ ≤ _ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _

lemma bound (u : ℂ) (c : ℝ) (hc : 0 < c) (hcu : c ≤ |u.im|) :
    ‖(Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * u) ^ 2‖ ≤
      4 * Real.pi ^ 2 / (1 - Real.exp (-(2 * Real.pi * c))) ^ 2 *
        Real.exp (-(2 * Real.pi * |u.im|)) := by
  have hl := sin_lower u
  set y := |u.im|
  set A := Real.exp (Real.pi * y)
  have hA : 0 < A := Real.exp_pos _
  have hAi : Real.exp (-(Real.pi * y)) = A⁻¹ := by rw [Real.exp_neg]
  have hA2 : Real.exp (-(2 * Real.pi * y)) = (A ^ 2)⁻¹ := by
    rw [Real.exp_neg, sq, ← Real.exp_add]; ring_nf
  have hy : 0 < y := lt_of_lt_of_le hc hcu
  have hD : 0 < 1 - Real.exp (-(2 * Real.pi * c)) := by
    have : Real.exp (-(2 * Real.pi * c)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hDle : 1 - Real.exp (-(2 * Real.pi * c)) ≤ 1 - (A ^ 2)⁻¹ := by
    rw [← hA2]
    have : Real.exp (-(2 * Real.pi * y)) ≤ Real.exp (-(2 * Real.pi * c)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith
  set D := 1 - Real.exp (-(2 * Real.pi * c))
  have hsl : A * D / 2 ≤ ‖Complex.sin (Real.pi * u)‖ := by
    refine le_trans ?_ hl
    rw [hAi]
    have : A * (1 - (A ^ 2)⁻¹) = A - A⁻¹ := by field_simp
    rw [← this]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left hDle hA.le
  have hpos : 0 < A * D / 2 := by positivity
  rw [hA2, norm_div, norm_pow, norm_pow]
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
  rw [hpi]
  calc Real.pi ^ 2 / ‖Complex.sin (Real.pi * u)‖ ^ 2 ≤ Real.pi ^ 2 / (A * D / 2) ^ 2 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ hpos.le hsl 2
    _ = 4 * Real.pi ^ 2 / D ^ 2 * (A ^ 2)⁻¹ := by field_simp; ring


lemma summable_natAbs (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℤ => r ^ n.natAbs) := by
  apply Summable.of_nat_of_neg
  · simpa using summable_geometric_of_lt_one hr0 hr
  · simpa using summable_geometric_of_lt_one hr0 hr

lemma notMem (τ : UpperHalfPlane) (t : ℝ) :
    (τ : ℂ) / 2 + t ∉ (tauPeriodPair τ).lattice := by
  rw [PeriodPair.mem_lattice]
  rintro ⟨m, n, h⟩
  have := congrArg Complex.im h
  simp [tauPeriodPair] at this
  have hv := τ.im_pos
  have : (n : ℝ) = 1 / 2 := by
    field_simp at this ⊢
    nlinarith
  have h2 : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact_mod_cast this
  omega

lemma im_un (τ : UpperHalfPlane) (t : ℝ) (n : ℤ) :
    ((τ : ℂ) / 2 + t - n * τ).im = (1 / 2 - n) * τ.im := by
  simp; ring

lemma bound_n (τ : UpperHalfPlane) (t : ℝ) (n : ℤ) :
    ‖(Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * ((τ : ℂ) / 2 + t - n * τ)) ^ 2‖ ≤
      4 * Real.pi ^ 2 / (1 - Real.exp (-(2 * Real.pi * (τ.im / 2)))) ^ 2 *
        Real.exp (Real.pi * τ.im) * Real.exp (-(2 * Real.pi * τ.im)) ^ n.natAbs := by
  have hv := τ.im_pos
  have habs : |((τ : ℂ) / 2 + t - n * τ).im| = |1 / 2 - (n : ℝ)| * τ.im := by
    rw [im_un, abs_mul, abs_of_pos hv]
  have hge : 1 / 2 ≤ |1 / 2 - (n : ℝ)| := by
    rcases le_or_gt n 0 with h | h
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
  have h1 := bound ((τ : ℂ) / 2 + t - n * τ) (τ.im / 2) (by linarith)
    (by rw [habs]; nlinarith)
  refine h1.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, habs]
  have hn : (n.natAbs : ℝ) = |(n : ℝ)| := by simp
  rw [hn]
  have : |(n : ℝ)| - 1 / 2 ≤ |1 / 2 - (n : ℝ)| := by
    have := abs_sub_abs_le_abs_sub (n : ℝ) (1 / 2)
    rw [abs_sub_comm] at this
    simpa [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)] using this
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hv.le) (sub_nonneg.mpr this)]

lemma half_ne (τ : UpperHalfPlane) (n : ℤ) : (1 / 2 - (n : ℝ)) * τ.im ≠ 0 := by
  apply mul_ne_zero _ τ.im_pos.ne'
  intro h
  have h2 : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact_mod_cast this
  omega

lemma intA (τ : UpperHalfPlane) :
    (∫ t in (0 : ℝ)..1, (tauPeriodPair τ).weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) =
      -EisensteinSeries.G2 τ := by
  have hv := τ.im_pos
  set K := 4 * Real.pi ^ 2 / (1 - Real.exp (-(2 * Real.pi * (τ.im / 2)))) ^ 2 *
        Real.exp (Real.pi * τ.im) with hK
  set r := Real.exp (-(2 * Real.pi * τ.im)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hbs : Summable (fun n : ℤ => K * r ^ n.natAbs) :=
    (summable_natAbs r hr0 hr1).mul_left K
  set G : ℤ → ℝ → ℂ := fun n t =>
    (Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * ((τ : ℂ) / 2 + t - n * τ)) ^ 2 with hG
  have hFG : ∀ n : ℤ, ∀ t : ℝ, F ((τ : ℂ) / 2 + t - n * τ) = G n t := by
    intro n t
    rw [F_eq _ (by rw [im_un]; exact half_ne τ n)]
  have hGs : ∀ t : ℝ, Summable (fun n => G n t) := fun t =>
    hbs.of_norm_bounded (fun n => bound_n τ t n)
  -- summability of e2Summand
  have he : Summable (fun n : ℤ => EisensteinSeries.e2Summand n τ) := by
    have h0 := (hasSum_rows τ ((τ : ℂ) / 2 + ((0 : ℝ) : ℂ))).summable
    refine ((hGs 0).sub h0).congr (fun n => ?_)
    rw [← hFG]; ring
  set S := ∑' n : ℤ, EisensteinSeries.e2Summand n τ
  have hG2 : EisensteinSeries.G2 τ = S := by
    rw [EisensteinSeries.G2]
    exact (symm_of _ _ he.hasSum).tsum_eq
  have hpt : ∀ t : ℝ, HasSum (fun n => G n t)
      ((tauPeriodPair τ).weierstrassP ((τ : ℂ) / 2 + (t : ℂ)) + S) := by
    intro t
    have := (hasSum_rows τ ((τ : ℂ) / 2 + (t : ℂ))).add he.hasSum
    convert this using 1
    funext n
    rw [← hFG]; ring
  have hcont : ∀ n, Continuous (G n) := by
    intro n
    apply Continuous.div continuous_const _ (fun t => pow_ne_zero 2 (sin_ne _ ?_))
    · fun_prop
    · rw [im_un]; exact half_ne τ n
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := 0) (b := 1) (F := G)
    (f := fun t => (tauPeriodPair τ).weierstrassP ((τ : ℂ) / 2 + (t : ℂ)) + S)
    (fun n _ => K * r ^ n.natAbs)
    (fun n => (hcont n).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (fun t _ => bound_n τ t n))
    (Filter.Eventually.of_forall (fun t _ => hbs))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun t _ => hpt t))
  have hz : ∀ n, ∫ t in (0:ℝ)..1, G n t = 0 := by
    intro n
    have := integral_zero ((τ : ℂ) / 2 - n * τ) (by
      have := half_ne τ n; simp; intro h; apply this; linear_combination h)
    rw [← this]
    congr 1; funext t; simp only [hG]; congr 3; ring
  simp only [hz] at hint
  have h0 := hint.unique hasSum_zero
  have hPint : IntervalIntegrable
      (fun t : ℝ => (tauPeriodPair τ).weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    rw [continuous_iff_continuousAt]
    intro t
    have hd := ((tauPeriodPair τ).differentiableOn_weierstrassP.differentiableAt
      ((tauPeriodPair τ).isClosed_lattice.isOpen_compl.mem_nhds (notMem τ t))).continuousAt
    exact ContinuousAt.comp (g := (tauPeriodPair τ).weierstrassP)
      (f := fun s : ℝ => (τ : ℂ) / 2 + (s : ℂ)) hd (by fun_prop)
  rw [intervalIntegral.integral_add hPint intervalIntegrable_const] at h0
  simp at h0
  rw [hG2]
  linear_combination h0

lemma inv_sq_div (x τ : ℂ) : 1 / (x / τ) ^ 2 = τ ^ 2 * (1 / x ^ 2) := by
  rw [div_pow, one_div_div, mul_one_div]

lemma scale (τ : UpperHalfPlane) (z : ℂ) :
    (tauPeriodPair (ModularGroup.S • τ)).weierstrassP (z / τ) =
      (τ : ℂ) ^ 2 * (tauPeriodPair τ).weierstrassP z := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h1 := hasSum_P (ModularGroup.S • τ) (z / τ)
  have h2 := (hasSum_P τ z).mul_left ((τ : ℂ) ^ 2)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.2, -p.1), invFun := fun p => (-p.2, p.1),
      left_inv := fun p => by simp, right_inv := fun p => by simp }
  rw [← e.hasSum_iff] at h2
  refine h1.unique (h2.congr_fun ?_)
  intro p
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk, UpperHalfPlane.modular_S_smul,
    UpperHalfPlane.coe_mk]
  have ha : (p.2 : ℂ) + p.1 * (-(τ : ℂ))⁻¹ = (((-p.1 : ℤ) : ℂ) + (p.2 : ℂ) * τ) / τ := by
    push_cast; field_simp; ring
  have hb : z / τ - ((p.2 : ℂ) + p.1 * (-(τ : ℂ))⁻¹) =
      (z - (((-p.1 : ℤ) : ℂ) + (p.2 : ℂ) * τ)) / τ := by
    rw [ha]; field_simp
  rw [hb, ha, inv_sq_div, inv_sq_div]
  ring

lemma intB (τ : UpperHalfPlane) :
    (∫ t in (0 : ℝ)..1,
      (tauPeriodPair τ).weierstrassP ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ)) * (τ : ℂ)) =
      -(τ : ℂ) * EisensteinSeries.G2 τ + 2 * Real.pi * Complex.I := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  set τ' := ModularGroup.S • τ with hτ'
  have hc : (τ' : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [hτ', UpperHalfPlane.modular_S_smul]; simp [inv_neg]
  have hpt : ∀ t : ℝ, (tauPeriodPair τ).weierstrassP ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ)) * (τ : ℂ) =
      (τ : ℂ)⁻¹ * (tauPeriodPair τ').weierstrassP ((τ' : ℂ) / 2 + (t : ℂ)) := by
    intro t
    have h1 := scale τ ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ))
    have hl : (τ' : ℂ) ∈ (tauPeriodPair τ').lattice := (tauPeriodPair τ').ω₂_mem_lattice
    have h2 := (tauPeriodPair τ').weierstrassP_sub_coe ((τ' : ℂ) / 2 + (t : ℂ)) ⟨_, hl⟩
    have h3 : ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ)) / τ = (τ' : ℂ) / 2 + (t : ℂ) - τ' := by
      rw [hc]; field_simp; ring
    simp only at h2
    rw [h3, h2] at h1
    rw [h1]; field_simp
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intA τ']
  have hS := EisensteinSeries.G2_S_transform τ
  rw [← hτ'] at hS
  have hG : EisensteinSeries.G2 τ' = (τ : ℂ) ^ 2 * EisensteinSeries.G2 τ - 2 * Real.pi * I * τ := by
    rw [hS]; field_simp; ring
  rw [hG]; field_simp; ring

end X

theorem OMA.solution : type_of% @OMA.S_mo_497026.main := by
  intro τ
  have hA := X.intA τ
  have hB := X.intB τ
  have hz : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two
  have hE : EisensteinSeries.E2 τ = 3 / (Real.pi : ℂ) ^ 2 * EisensteinSeries.G2 τ := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [EisensteinSeries.E2, Pi.smul_apply, smul_eq_mul, hz]
    field_simp
    ring
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq := EisensteinSeries.G2_eq_tsum_cexp τ
  refine ⟨fun z hz => (OMA.S_mo_497026.tauPeriodPair τ).derivWeierstrassP_sq z hz, by simp,
    by simp, hA, ?_, ?_, hB, ?_, ?_⟩
  · rw [hA, hE]; field_simp
  · rw [hA, hq, hz]
    ring
  · rw [hB, hE]; field_simp
  · rw [hA, hB]; ring
