import OMAStatements.S_mo_84687
import Mathlib
open MeasureTheory

lemma gauss1 (A B D : ℝ) (hA : 0 < A) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(A * t ^ 2) - B * t + D)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / A) * Real.exp (B ^ 2 / (4 * A) + D)) := by
  have key : ∀ t : ℝ, Real.exp (-(A * t ^ 2) - B * t + D) =
      Real.exp (B ^ 2 / (4 * A) + D) * Real.exp (-A * (t + B / (2 * A)) ^ 2) := by
    intro t
    rw [← Real.exp_add]; congr 1; field_simp; ring
  simp_rw [key]
  have hi : Integrable (fun t : ℝ => Real.exp (B ^ 2 / (4 * A) + D) * Real.exp (-A * (t + B / (2 * A)) ^ 2)) := by
    apply Integrable.const_mul
    exact (integrable_exp_neg_mul_sq hA).comp_add_right _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun t => by positivity))]
  rw [integral_const_mul, integral_add_right_eq_self (fun t => Real.exp (-A * t ^ 2)), integral_gaussian]
  ring_nf

lemma gaussN (n : ℕ) : ∀ (c v : Fin n → ℝ) (x : ℝ), (∀ i, 0 < c i) → 0 ≤ x →
    ∫⁻ a : Fin n → ℝ, ENNReal.ofReal (Real.exp (-(∑ i, c i * a i ^ 2) - x * (∑ i, v i * a i) ^ 2)) =
      ENNReal.ofReal ((∏ i, Real.sqrt (Real.pi / c i)) / Real.sqrt (1 + x * ∑ i, v i ^ 2 / c i)) := by
  induction n with
  | zero =>
    intro c v x hc hx
    simp [MeasureTheory.volume_pi]
  | succ n ih =>
    intro c v x hc hx
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0
    have e := (mp.symm _).lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm.measurableEmbedding
      (fun a : Fin (n+1) → ℝ => ENNReal.ofReal (Real.exp (-(∑ i, c i * a i ^ 2) - x * (∑ i, v i * a i) ^ 2)))
    rw [show (Measure.pi fun _ : Fin (n+1) => (volume : Measure ℝ)) = volume from rfl] at e
    rw [← e, lintegral_prod_symm _ (by apply Measurable.aemeasurable; fun_prop)]
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.sum_univ_succ]
    set A := c 0 + x * v 0 ^ 2 with hAdef
    have hA : 0 < A := by have := hc 0; positivity
    set x' := x * c 0 / A with hx'def
    have hx' : 0 ≤ x' := by have := hc 0; positivity
    have inner : ∀ y : Fin n → ℝ, (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp
            (-∑ i, c i.succ * y i ^ 2 + -(c 0 * t ^ 2) - x * (v 0 * t + ∑ i, v i.succ * y i) ^ 2))) =
        ENNReal.ofReal (Real.sqrt (Real.pi / A)) * ENNReal.ofReal (Real.exp
            (-(∑ i, c i.succ * y i ^ 2) - x' * (∑ i, v i.succ * y i) ^ 2)) := by
      intro y
      set R := ∑ i, c i.succ * y i ^ 2
      set S := ∑ i, v i.succ * y i
      have h1 := gauss1 A (2 * x * v 0 * S) (-R - x * S ^ 2) hA
      have h2 : ∀ t : ℝ, -R + -(c 0 * t ^ 2) - x * (v 0 * t + S) ^ 2 = -(A * t ^ 2) - (2 * x * v 0 * S) * t + (-R - x * S ^ 2) := by
        intro t; rw [hAdef]; ring
      simp_rw [h2, h1]
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 3
      have hA' := hA.ne'
      rw [hx'def]; field_simp; rw [hAdef]; ring
    simp_rw [inner]
    rw [lintegral_const_mul _ (by fun_prop)]
    rw [show (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) = volume from rfl]
    rw [ih (fun i => c i.succ) (fun i => v i.succ) x' (fun i => hc _) hx']
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    rw [Fin.prod_univ_succ]
    set P := ∏ i : Fin n, √(Real.pi / c i.succ)
    set T := ∑ i : Fin n, v i.succ ^ 2 / c i.succ
    have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ => by have := hc i.succ; positivity)
    have hc0 := hc 0
    have q1 : 0 ≤ 1 + x' * T := by positivity
    have q2 : 0 ≤ 1 + x * (v 0 ^ 2 / c 0 + T) := by positivity
    calc √(Real.pi / A) * (P / √(1 + x' * T)) = P * (√(Real.pi / A) / √(1 + x' * T)) := by ring
      _ = P * √((Real.pi / A) / (1 + x' * T)) := by rw [Real.sqrt_div' _ q1]
      _ = P * √((Real.pi / c 0) / (1 + x * (v 0 ^ 2 / c 0 + T))) := by
          have hA' := hA.ne'
          congr 2; rw [hx'def]; field_simp; rw [hAdef]; ring
      _ = _ := by rw [Real.sqrt_div' _ q2]; ring

lemma gaussF {ι : Type*} [Fintype ι] (c v : ι → ℝ) (x : ℝ) (hc : ∀ i, 0 < c i) (hx : 0 ≤ x) :
    ∫⁻ a : ι → ℝ, ENNReal.ofReal (Real.exp (-(∑ i, c i * a i ^ 2) - x * (∑ i, v i * a i) ^ 2)) =
      ENNReal.ofReal ((∏ i, Real.sqrt (Real.pi / c i)) / Real.sqrt (1 + x * ∑ i, v i ^ 2 / c i)) := by
  set f : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have mp := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) f
  rw [← mp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hs : ∀ (g : ℝ → ℝ → ℝ) (b : Fin (Fintype.card ι) → ℝ),
      ∑ i, g (c i) ((MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) f) b i) = ∑ j, g (c (f j)) (b j) := by
    intro g b
    rw [← f.sum_comp]
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hs2 : ∀ (g : ℝ → ℝ → ℝ) (b : Fin (Fintype.card ι) → ℝ),
      ∑ i, g (v i) ((MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) f) b i) = ∑ j, g (v (f j)) (b j) := by
    intro g b
    rw [← f.sum_comp]
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp_rw [hs (fun c a => c * a ^ 2), hs2 (fun v a => v * a)]
  rw [gaussN _ (fun j => c (f j)) (fun j => v (f j)) x (fun j => hc _) hx]
  rw [← f.prod_comp, ← f.sum_comp]

lemma card_lt (m : ℕ) (j : Fin m) : (Finset.univ.filter (fun i : Fin m => i < j)).card = j := by
  have : Finset.univ.filter (fun i : Fin m => i < j) = Finset.Iio j := by ext; simp
  rw [this, Fin.card_Iio]

lemma prod_tri (m : ℕ) (a b : ℝ) :
    ∏ i : Fin m, ∏ j : Fin m, (if i ≤ j then (if i = j then a else b) else 1) =
      a ^ m * b ^ (m * (m - 1) / 2) := by
  rw [Finset.prod_comm]
  have h1 : ∀ j : Fin m, ∏ i : Fin m, (if i ≤ j then (if i = j then a else b) else 1) =
      a * b ^ (j : ℕ) := by
    intro j
    have : ∀ i : Fin m, (if i ≤ j then (if i = j then a else b) else 1) =
        (if i = j then a else 1) * b ^ (if i < j then 1 else 0) := by
      intro i
      by_cases h : i = j
      · subst h; simp
      · by_cases h' : i < j
        · rw [if_pos h'.le, if_neg h, if_neg h, if_pos h']; ring
        · rw [if_neg (fun hh => h' (lt_of_le_of_ne hh h)), if_neg h, if_neg h']; ring
    simp_rw [this]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j, Finset.prod_pow_eq_pow_sum,
      Finset.sum_boole, card_lt]
    simp
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, Finset.card_univ,
    Fintype.card_fin]
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun i => i) m, ← Finset.sum_range_id_mul_two m]
  simp

namespace OMA.S_mo_84687

lemma sum_upper {m : ℕ} (w : Fin m → Fin m → ℝ) :
    ∑ p : UpperIdx m, w p.1.1 p.1.2 = ∑ i, ∑ j, if i ≤ j then w i j else 0 := by
  rw [← Fintype.sum_prod_type' (fun i j => if i ≤ j then w i j else 0)]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun q : Fin m × Fin m => q.1 ≤ q.2)]
  have h2 : ∑ q : {q : Fin m × Fin m // ¬ q.1 ≤ q.2}, (if q.1.1 ≤ q.1.2 then w q.1.1 q.1.2 else 0) = 0 :=
    Finset.sum_eq_zero (fun q _ => if_neg q.2)
  rw [h2, add_zero]
  exact Finset.sum_congr rfl (fun q _ => (if_pos q.2).symm)

lemma prod_upper {m : ℕ} (w : Fin m → Fin m → ℝ) :
    ∏ p : UpperIdx m, w p.1.1 p.1.2 = ∏ i, ∏ j, if i ≤ j then w i j else 1 := by
  rw [← Fintype.prod_prod_type' (fun i j => if i ≤ j then w i j else 1)]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun q : Fin m × Fin m => q.1 ≤ q.2)]
  have h2 : ∏ q : {q : Fin m × Fin m // ¬ q.1 ≤ q.2}, (if q.1.1 ≤ q.1.2 then w q.1.1 q.1.2 else 1) = 1 :=
    Finset.prod_eq_one (fun q _ => if_neg q.2)
  rw [h2, mul_one]
  exact Finset.prod_congr rfl (fun q _ => (if_pos q.2).symm)

lemma toSymm_symm {m : ℕ} (a : UpperIdx m → ℝ) (i j : Fin m) : toSymm a j i = toSymm a i j := by
  unfold toSymm
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
  · have : i = j := le_antisymm h1 h2
    subst this; rfl
  · rw [dif_neg h2, dif_pos h1]
  · rw [dif_pos h2, dif_neg h1]
  · exact absurd (le_of_not_ge h1) h2

lemma toSymm_up {m : ℕ} (a : UpperIdx m → ℝ) (p : UpperIdx m) : toSymm a p.1.1 p.1.2 = a p := by
  unfold toSymm; rw [dif_pos p.2]

noncomputable def cc {m : ℕ} (p : UpperIdx m) : ℝ := if p.1.1 = p.1.2 then 1 / 2 else 1
noncomputable def vv {m : ℕ} (p : UpperIdx m) : ℝ := if p.1.1 = p.1.2 then 1 else 0

lemma trace_sq {m : ℕ} (a : UpperIdx m → ℝ) :
    (1 / 2 : ℝ) * Matrix.trace (toSymm a * toSymm a) = ∑ p, cc p * a p ^ 2 := by
  have e1 : ∑ p : UpperIdx m, cc p * a p ^ 2 =
      ∑ p : UpperIdx m, ((if p.1.1 = p.1.2 then (1/2 : ℝ) else 1) * toSymm a p.1.1 p.1.2 ^ 2) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [cc, toSymm_up]
  have e0 := sum_upper (fun i j : Fin m => (if i = j then (1/2 : ℝ) else 1) * toSymm a i j ^ 2)
  beta_reduce at e0
  rw [e1, e0]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
  have e2 : ∀ i j : Fin m, (1/2 : ℝ) * (toSymm a i j * toSymm a j i) =
      (1/2) * ((if i ≤ j then toSymm a i j ^ 2 else 0) + (if j < i then toSymm a j i ^ 2 else 0)) := by
    intro i j
    rw [toSymm_symm a i j]
    by_cases h : i ≤ j
    · rw [if_pos h, if_neg (not_lt.mpr h)]; ring
    · rw [if_neg h, if_pos (lt_of_not_ge h)]; ring
  simp_rw [e2, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (1/2 : ℝ) * if j < i then toSymm a j i ^ 2 else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : i ≤ j
  · rw [if_pos h, if_pos h]
    by_cases h' : i = j
    · subst h'; simp
    · rw [if_pos (lt_of_le_of_ne h h'), if_neg h']; ring
  · rw [if_neg h, if_neg h, if_neg (fun h'' => h (le_of_lt h''))]; ring

lemma trace_eq {m : ℕ} (a : UpperIdx m → ℝ) :
    Matrix.trace (toSymm a) = ∑ p, vv p * a p := by
  have e1 : ∑ p : UpperIdx m, vv p * a p =
      ∑ p : UpperIdx m, ((if p.1.1 = p.1.2 then (1 : ℝ) else 0) * toSymm a p.1.1 p.1.2) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [vv, toSymm_up]
  have e0 := sum_upper (fun i j : Fin m => (if i = j then (1 : ℝ) else 0) * toSymm a i j)
  beta_reduce at e0
  rw [e1, e0]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; split_ifs with h1 h2 <;> simp_all [eq_comm]
  · simp

lemma weight_eq {m : ℕ} (x : ℝ) (a : UpperIdx m → ℝ) :
    weight x a = Real.exp (-(∑ p, cc p * a p ^ 2) - x * (∑ p, vv p * a p) ^ 2) := by
  unfold weight
  simp only
  rw [neg_mul, trace_sq, trace_eq]


lemma sqrt_pow_eq (y : ℝ) (hy : 0 ≤ y) (k : ℕ) : Real.sqrt y ^ k = y ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy]; ring_nf

lemma cc_pos {m : ℕ} (p : UpperIdx m) : 0 < cc p := by
  unfold cc; split_ifs <;> norm_num

lemma K_eq (m : ℕ) : ∏ p : UpperIdx m, Real.sqrt (Real.pi / cc p) =
    Real.rpow (2 * Real.pi) ((m : ℝ) / 2) * Real.rpow Real.pi ((m * (m - 1) : ℕ) / 4 : ℝ) := by
  have e1 : ∀ p : UpperIdx m, Real.sqrt (Real.pi / cc p) =
      (fun i j : Fin m => if i = j then Real.sqrt (2 * Real.pi) else Real.sqrt Real.pi) p.1.1 p.1.2 := by
    intro p
    simp only [cc]
    split_ifs <;> congr 1 <;> field_simp
  rw [Finset.prod_congr rfl (fun p _ => e1 p), prod_upper (fun i j : Fin m => if i = j then Real.sqrt (2 * Real.pi) else Real.sqrt Real.pi), prod_tri]
  rw [sqrt_pow_eq _ (by positivity), sqrt_pow_eq _ Real.pi_pos.le, Real.rpow_eq_pow, Real.rpow_eq_pow]
  congr 2
  have hev : (m * (m - 1)) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_pred_self m)
  have h2 : (m * (m - 1) / 2) * 2 = m * (m - 1) := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hev)
  have h3 : ((m * (m - 1) / 2 : ℕ) : ℝ) * 2 = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast h2
  rw [← h3]; ring

lemma S_eq (m : ℕ) : ∑ p : UpperIdx m, vv p ^ 2 / cc p = 2 * m := by
  have e1 : ∀ p : UpperIdx m, vv p ^ 2 / cc p =
      (fun i j : Fin m => if i = j then (2 : ℝ) else 0) p.1.1 p.1.2 := by
    intro p
    simp only [cc, vv]
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl (fun p _ => e1 p), sum_upper (fun i j : Fin m => if i = j then (2 : ℝ) else 0)]
  have : ∀ i : Fin m, (∑ j : Fin m, if i ≤ j then (if i = j then (2 : ℝ) else 0) else 0) = 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; split_ifs with h1 h2 <;> simp_all [eq_comm]
    · simp
  simp_rw [this]
  simp [mul_comm]

lemma Z_eq (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Z m x = (∏ p : UpperIdx m, Real.sqrt (Real.pi / cc p)) / Real.sqrt (1 + x * (2 * m)) := by
  unfold Z
  have hw : (fun a : UpperIdx m → ℝ => weight x a) =
      fun a => Real.exp (-(∑ p, cc p * a p ^ 2) - x * (∑ p, vv p * a p) ^ 2) := by
    funext a; exact weight_eq x a
  rw [hw, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun a => by positivity))
    (by apply Continuous.aestronglyMeasurable; fun_prop)]
  rw [gaussF cc vv x cc_pos hx, S_eq, ENNReal.toReal_ofReal]
  apply div_nonneg (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

lemma K_pos (m : ℕ) : 0 < ∏ p : UpperIdx m, Real.sqrt (Real.pi / cc p) :=
  Finset.prod_pos (fun p _ => Real.sqrt_pos.mpr (div_pos Real.pi_pos (cc_pos p)))

theorem goe_result :
    ∀ (m : ℕ) (x y : ℝ), 0 ≤ x →
      0 < Z m x ∧
      Z m 0 = Real.rpow (2 * Real.pi) ((m : ℝ) / 2) *
        Real.rpow Real.pi ((m * (m - 1) : ℕ) / 4 : ℝ) ∧
      Z m x / Z m 0 = (Real.sqrt (1 + 2 * (m : ℝ) * x))⁻¹ ∧
      Fm m x y = (Z m x / Z m 0) * expDet m x y := by
  intro m x y hx
  have hK := K_pos m
  have hs : 0 < Real.sqrt (1 + x * (2 * m)) := Real.sqrt_pos.mpr (by positivity)
  have hZx : 0 < Z m x := by rw [Z_eq m x hx]; positivity
  have hZ0 : Z m 0 = ∏ p : UpperIdx m, Real.sqrt (Real.pi / cc p) := by
    rw [Z_eq m 0 le_rfl]; simp
  refine ⟨hZx, ?_, ?_, ?_⟩
  · rw [hZ0, K_eq]
  · rw [hZ0, Z_eq m x hx]
    rw [show 1 + 2 * (m : ℝ) * x = 1 + x * (2 * m) by ring]
    field_simp
  · unfold Fm expDet
    have hint : ∀ a : UpperIdx m → ℝ,
        |Matrix.det (y • (1 : Matrix (Fin m) (Fin m) ℝ) + toSymm a)| *
          Real.exp (-x * (Matrix.trace (toSymm a)) ^ 2) * weight 0 a =
        |Matrix.det (y • (1 : Matrix (Fin m) (Fin m) ℝ) + toSymm a)| * weight x a := by
      intro a
      unfold weight
      simp only
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    simp_rw [hint]
    have := hZx.ne'
    have := (hZ0 ▸ hK).ne'
    field_simp

end OMA.S_mo_84687

theorem OMA.solution : type_of% @OMA.S_mo_84687.main := by
  exact OMA.S_mo_84687.goe_result
