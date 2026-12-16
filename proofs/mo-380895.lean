import OMAStatements.S_mo_380895
import Mathlib

-- Problem: # Two Generalizations of the Verblunsky Theorem: Quaternionic Ball `𝔻₄`, Complex Ball `𝔹²`, and Hyperbolic Isometries (MO 380895)
-- Upstream: formal-conjectures statements/mo-380895.lean:0 (declaration OMA.S_mo_380895.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_380895 Quaternion

lemma nsq_sub_bound (α q : Quaternion ℝ) :
    Quaternion.normSq (1 - star α * q) - Quaternion.normSq (q - α) =
      (1 - Quaternion.normSq α) * (1 - Quaternion.normSq q) := by
  simp only [Quaternion.normSq_def']
  simp
  ring

lemma denom_ne (α q : Quaternion ℝ) (ha : Quaternion.normSq α < 1)
    (hq : Quaternion.normSq q ≤ 1) : 1 - star α * q ≠ 0 := by
  intro h
  have := nsq_sub_bound α q
  rw [h] at this
  simp at this
  have h1 : 0 ≤ Quaternion.normSq (q - α) := Quaternion.normSq_nonneg
  have h2 : 0 < 1 - Quaternion.normSq α := by linarith
  have h3 : 0 ≤ 1 - Quaternion.normSq q := by linarith
  have h4 : Quaternion.normSq (q - α) = 0 := by nlinarith
  rw [Quaternion.normSq_eq_zero, sub_eq_zero] at h4
  subst h4
  have := Quaternion.normSq_nonneg (a := q)
  nlinarith

lemma ident (α q : Quaternion ℝ) (hD : 1 - star α * q ≠ 0) :
    1 - Quaternion.normSq (quatMobius α q) =
      (1 - Quaternion.normSq α) * (1 - Quaternion.normSq q) /
        Quaternion.normSq (1 - star α * q) := by
  have hN : Quaternion.normSq (1 - star α * q) ≠ 0 := by
    rwa [Ne, Quaternion.normSq_eq_zero]
  rw [quatMobius, map_mul, map_inv₀, ← nsq_sub_bound]
  field_simp

lemma coe_cancel (r : ℝ) (hr : r ≠ 0) (q : Quaternion ℝ) :
    (r : Quaternion ℝ) * (q * (r : Quaternion ℝ)⁻¹) = q := by
  rw [← Quaternion.coe_inv, Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul, smul_smul,
    mul_inv_cancel₀ hr, one_smul]

lemma inv1 (α q : Quaternion ℝ) (ha : Quaternion.normSq α < 1) (hD : 1 - star α * q ≠ 0) :
    quatMobius (-α) (quatMobius α q) = q := by
  unfold quatMobius
  set D := 1 - star α * q with hDdef
  have hr : (1 - Quaternion.normSq α : ℝ) ≠ 0 := by linarith
  have e1 : (q - α) * D⁻¹ - -α = ((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ) * q * D⁻¹ := by
    have : (q - α) * D⁻¹ - -α = ((q - α) + α * D) * D⁻¹ := by
      rw [add_mul, mul_assoc, mul_inv_cancel₀ hD, mul_one, sub_neg_eq_add]
    rw [this]
    congr 1
    rw [hDdef, mul_sub, mul_one, ← mul_assoc, Quaternion.self_mul_star]
    push_cast; noncomm_ring
  have e2 : 1 - star (-α) * ((q - α) * D⁻¹) = ((1 - Quaternion.normSq α : ℝ) : Quaternion ℝ) * D⁻¹ := by
    have : 1 - star (-α) * ((q - α) * D⁻¹) = (D + star α * (q - α)) * D⁻¹ := by
      rw [add_mul, mul_inv_cancel₀ hD, star_neg, neg_mul, sub_neg_eq_add, mul_assoc]
    rw [this]
    congr 1
    rw [hDdef, mul_sub, Quaternion.star_mul_self]
    push_cast; noncomm_ring
  rw [e1, e2, mul_inv_rev, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel_left₀ hD]
  exact coe_cancel _ hr q

lemma inv2 (α q : Quaternion ℝ) (ha : Quaternion.normSq α < 1) (hD : 1 - star (-α) * q ≠ 0) :
    quatMobius α (quatMobius (-α) q) = q := by
  have := inv1 (-α) q (by rwa [Quaternion.normSq_neg]) hD
  rwa [neg_neg] at this

lemma ball4 (α q : Quaternion ℝ) (ha : Quaternion.normSq α < 1) (hq : Quaternion.normSq q < 1) :
    Quaternion.normSq (quatMobius α q) < 1 := by
  have hD := denom_ne α q ha hq.le
  have e := ident α q hD
  have hN : 0 < Quaternion.normSq (1 - star α * q) := by
    rcases (Quaternion.normSq_nonneg (a := 1 - star α * q)).lt_or_eq with h | h
    · exact h
    · exact absurd ((Quaternion.normSq_eq_zero).1 h.symm) hD
  have : 0 < (1 - Quaternion.normSq α) * (1 - Quaternion.normSq q) /
        Quaternion.normSq (1 - star α * q) := by
    apply div_pos _ hN; apply mul_pos <;> linarith
  linarith

lemma sph3 (α q : Quaternion ℝ) (ha : Quaternion.normSq α < 1) (hq : Quaternion.normSq q = 1) :
    Quaternion.normSq (quatMobius α q) = 1 := by
  have hD := denom_ne α q ha hq.le
  have e := ident α q hD
  rw [hq, sub_self, mul_zero, zero_div] at e
  linarith

lemma imK0 (α q : Quaternion ℝ) (ha : α.imK = 0) (hq : q.imK = 0) :
    (quatMobius α q).imK = 0 := by
  unfold quatMobius
  rw [Quaternion.inv_def, Algebra.mul_smul_comm]
  simp [ha, hq]
  right
  ring
open OMA.S_mo_380895 Quaternion

lemma c_bound (α z : ℂ) :
    Complex.normSq (1 - star α * z) - Complex.normSq (z - α) =
      (1 - Complex.normSq α) * (1 - Complex.normSq z) := by
  simp [Complex.normSq_apply]; ring

lemma c_denom_ne (α z : ℂ) (ha : Complex.normSq α < 1) (hz : Complex.normSq z ≤ 1) :
    1 - star α * z ≠ 0 := by
  intro h
  have := c_bound α z
  rw [h] at this
  simp at this
  have h1 : 0 ≤ Complex.normSq (z - α) := Complex.normSq_nonneg _
  have h2 : 0 < 1 - Complex.normSq α := by linarith
  have h3 : 0 ≤ 1 - Complex.normSq z := by linarith
  have h4 : Complex.normSq (z - α) = 0 := by nlinarith
  rw [Complex.normSq_eq_zero, sub_eq_zero] at h4
  subst h4
  have := Complex.normSq_nonneg z
  nlinarith

lemma part1a : ∀ α z : ℂ, Complex.normSq α < 1 → Complex.normSq z ≤ 1 →
        1 - star α * z ≠ 0 ∧
        1 - Complex.normSq (complexMobius α z) =
          (1 - Complex.normSq α) * (1 - Complex.normSq z) / Complex.normSq (1 - star α * z) ∧
        complexMobius (-α) (complexMobius α z) = z ∧
        complexMobius α (complexMobius (-α) z) = z := by
  intro α z ha hz
  have hD := c_denom_ne α z ha hz
  have hD' := c_denom_ne (-α) z (by rwa [Complex.normSq_neg]) hz
  have hr : (1 : ℂ) - star α * α ≠ 0 := by
    rw [show star α * α = (Complex.normSq α : ℂ) from (Complex.normSq_eq_conj_mul_self).symm]
    intro h
    have : ((Complex.normSq α : ℝ) : ℂ) = 1 := by linear_combination -h
    rw [Complex.ofReal_eq_one] at this
    linarith
  refine ⟨hD, ?_, ?_, ?_⟩
  · have hN : Complex.normSq (1 - star α * z) ≠ 0 := by rwa [Ne, Complex.normSq_eq_zero]
    rw [complexMobius, map_div₀, ← c_bound, sub_div, div_self hN]
  · unfold complexMobius
    rw [star_neg]
    have e1 : (z - α) / (1 - star α * z) - -α = z * (1 - star α * α) / (1 - star α * z) := by
      have h1 : 1 - z * star α ≠ 0 := by rwa [mul_comm]
      field_simp; ring
    have e2 : 1 - -star α * ((z - α) / (1 - star α * z)) = (1 - star α * α) / (1 - star α * z) := by
      have h1 : 1 - z * star α ≠ 0 := by rwa [mul_comm]
      field_simp; ring
    rw [e1, e2, div_div_div_cancel_right₀ (by assumption), mul_div_assoc, div_self hr, mul_one]
  · unfold complexMobius
    have hD'' : 1 + star α * z ≠ 0 := by simpa using hD'
    rw [star_neg]
    have e1 : (z - -α) / (1 - -star α * z) - α = z * (1 - star α * α) / (1 + star α * z) := by
      rw [sub_neg_eq_add, neg_mul, sub_neg_eq_add]
      have h2 : 1 + z * star α ≠ 0 := by rwa [mul_comm]
      field_simp; ring
    have e2 : 1 - star α * ((z - -α) / (1 - -star α * z)) = (1 - star α * α) / (1 + star α * z) := by
      rw [sub_neg_eq_add, neg_mul, sub_neg_eq_add]
      have h2 : 1 + z * star α ≠ 0 := by rwa [mul_comm]
      field_simp; ring
    rw [e1, e2, div_div_div_cancel_right₀ (by assumption), mul_div_assoc, div_self hr, mul_one]

lemma szego_ident (α : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    Complex.normSq (szegoPhi α (n + 1) z) -
          Complex.normSq (szegoPhi.szegoPhiStar α (n + 1) z) =
        (1 - Complex.normSq (α n)) *
          (Complex.normSq (z * szegoPhi α n z) -
            Complex.normSq (szegoPhi.szegoPhiStar α n z)) := by
  simp only [szegoPhi, szegoPhi.szegoPhiStar]
  simp [Complex.normSq_apply]
  ring

lemma szego_circle (α : ℕ → ℂ) (n : ℕ) (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq (szegoPhi α n z) = Complex.normSq (szegoPhi.szegoPhiStar α n z) := by
  induction n with
  | zero => simp [szegoPhi, szegoPhi.szegoPhiStar]
  | succ n ih =>
    have := szego_ident α n z
    rw [Complex.normSq_mul, hz, one_mul, ih, sub_self, mul_zero] at this
    linarith

def qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
def qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
@[simp] lemma qi_re : qi.re = 0 := rfl
@[simp] lemma qi_imI : qi.imI = 1 := rfl
@[simp] lemma qi_imJ : qi.imJ = 0 := rfl
@[simp] lemma qi_imK : qi.imK = 0 := rfl
@[simp] lemma qj_re : qj.re = 0 := rfl
@[simp] lemma qj_imI : qj.imI = 0 := rfl
@[simp] lemma qj_imJ : qj.imJ = 1 := rfl
@[simp] lemma qj_imK : qj.imK = 0 := rfl
def ptsI : Fin 2 → Quaternion ℝ := ![qi, -qi]
def ptsJ : Fin 2 → Quaternion ℝ := ![qj, -qj]

lemma pow_sum (u : Quaternion ℝ) (hu : u * u = -1) (n : ℕ) :
    ((1:ℝ)/2) • u ^ n + ((1:ℝ)/2) • (-u) ^ n =
      if Even n then ((-1 : ℝ) ^ (n / 2) : Quaternion ℝ) else 0 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : (m + m) / 2 = m := by omega
    rw [if_pos ⟨m, rfl⟩, hm, ← two_mul, pow_mul, pow_mul, neg_sq, sq, hu]
    rw [← smul_add, ← two_smul ℝ, smul_smul]
    push_cast; norm_num
  · have : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.2 ⟨m, rfl⟩
    rw [if_neg this, Odd.neg_pow ⟨m, rfl⟩]
    simp

lemma iI : qi * qi = -1 := by ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
lemma iJ : qj * qj = -1 := by ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
lemma sI : star qi = -qi := by ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
lemma sJ : star qj = -qj := by ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

lemma moments (S : Set (Quaternion ℝ)) (h1 : ∀ k, ptsI k ∈ S) (h2 : ∀ k, ptsJ k ∈ S) :
    ∃ μ₁ μ₂ : DiscreteProbOn S,
    (∀ n : ℕ, expect μ₁ (fun q => q ^ n) = expect μ₂ (fun q => q ^ n)) ∧
      (∀ n : ℕ, expect μ₁ (fun q => (star q) ^ n) = expect μ₂ (fun q => (star q) ^ n)) ∧
      expect μ₁ (fun q => q.imI ^ 2) ≠ expect μ₂ (fun q => q.imI ^ 2) := by
  refine ⟨⟨2, ptsI, fun _ => 1/2, h1, fun _ => by norm_num, by norm_num⟩,
    ⟨2, ptsJ, fun _ => 1/2, h2, fun _ => by norm_num, by norm_num⟩, fun n => ?_, fun n => ?_, ?_⟩
  · have a := pow_sum qi iI n
    have b := pow_sum qj iJ n
    simp only [expect, ptsI, ptsJ, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at *
    rw [a, b]
  · have a := pow_sum qi iI n
    have b := pow_sum qj iJ n
    simp only [expect, ptsI, ptsJ, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at *
    rw [star_neg, star_neg, sI, sJ, neg_neg, neg_neg, add_comm, a, add_comm, b]
  · simp [expect, ptsI, ptsJ, Fin.sum_univ_two]
open OMA.S_mo_380895

lemma lagrange (z a : Fin 2 → ℂ) :
    c2NormSq z * c2NormSq a - Complex.normSq (c2Inner z a) = Complex.normSq (z 0 * a 1 - z 1 * a 0) := by
  simp [c2NormSq, c2Inner, Complex.normSq_apply]; ring

lemma c2_nonneg (z : Fin 2 → ℂ) : 0 ≤ c2NormSq z := by
  unfold c2NormSq; exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

lemma b_denom_ne (a z : Fin 2 → ℂ) (ha : c2NormSq a < 1) (hz : c2NormSq z ≤ 1) :
    (1 : ℂ) - c2Inner z a ≠ 0 := by
  intro h
  have h1 : c2Inner z a = 1 := by linear_combination -h
  have := lagrange z a
  rw [h1, map_one] at this
  have := Complex.normSq_nonneg (z 0 * a 1 - z 1 * a 0)
  have := c2_nonneg a
  have := c2_nonneg z
  nlinarith

lemma sumsq (c : ℂ) (s : ℝ) (a z : Fin 2 → ℂ) :
    c2NormSq (fun j => c * a j - (s : ℂ) * z j) =
      Complex.normSq c * c2NormSq a + s ^ 2 * c2NormSq z - 2 * s * (c * star (c2Inner z a)).re := by
  simp [c2NormSq, c2Inner, Complex.normSq_apply]; ring

lemma c2_div (X : Fin 2 → ℂ) (D : ℂ) :
    c2NormSq (fun j => X j / D) = c2NormSq X / Complex.normSq D := by
  simp [c2NormSq, map_div₀, add_div]

lemma bergman_ident (a z : Fin 2 → ℂ) (ha : c2NormSq a < 1) (hz : c2NormSq z ≤ 1) :
    1 - c2NormSq (bergmanAut a z) =
        (1 - c2NormSq a) * (1 - c2NormSq z) / Complex.normSq ((1 : ℂ) - c2Inner z a) := by
  have hD := b_denom_ne a z ha hz
  have hN : Complex.normSq ((1 : ℂ) - c2Inner z a) ≠ 0 := by rwa [Ne, Complex.normSq_eq_zero]
  set s := Real.sqrt (1 - c2NormSq a) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - c2NormSq a := Real.sq_sqrt (by linarith)
  have hA : c2NormSq a = 1 - s ^ 2 := by linarith
  have e : c2NormSq (bergmanAut a z) =
      c2NormSq (fun j => (1 - c2Inner z a / ((1 + s : ℝ) : ℂ)) * a j - (s : ℂ) * z j) /
        Complex.normSq ((1 : ℂ) - c2Inner z a) := by
    rw [show bergmanAut a z = fun j => ((1 - c2Inner z a / ((1 + s : ℝ) : ℂ)) * a j - (s : ℂ) * z j) /
      (1 - c2Inner z a) from rfl, c2_div]
  rw [e, sumsq, eq_div_iff hN, sub_mul, div_mul_cancel₀ _ hN, one_mul, hA]
  simp [Complex.normSq_apply, Complex.div_re, Complex.div_im]
  have : (1 + s) ≠ 0 := by positivity
  field_simp
  ring

lemma invol_core (aj zj t s A : ℂ) (hA : A = 1 - s ^ 2) (hs : s ≠ 0) (h1s : 1 + s ≠ 0)
    (hD : 1 - t ≠ 0) :
    ((1 - ((1 - t / (1 + s)) * A - s * t) / (1 - t) / (1 + s)) * aj
      - s * (((1 - t / (1 + s)) * aj - s * zj) / (1 - t))) /
      (1 - ((1 - t / (1 + s)) * A - s * t) / (1 - t)) = zj := by
  subst hA
  have hT : 1 - ((1 - t / (1 + s)) * (1 - s ^ 2) - s * t) / (1 - t) = s ^ 2 / (1 - t) := by
    field_simp; ring
  rw [hT]
  field_simp
  ring

lemma inner_aut (a z : Fin 2 → ℂ) :
    c2Inner (bergmanAut a z) a =
      ((1 - c2Inner z a / ((1 + Real.sqrt (1 - c2NormSq a) : ℝ) : ℂ)) * (c2NormSq a : ℂ)
        - (Real.sqrt (1 - c2NormSq a) : ℂ) * c2Inner z a) / (1 - c2Inner z a) := by
  simp only [bergmanAut, c2Inner, c2NormSq]
  have h0 : a 0 * star (a 0) = (Complex.normSq (a 0) : ℂ) := by
    rw [Complex.star_def]; exact Complex.mul_conj _
  have h1 : a 1 * star (a 1) = (Complex.normSq (a 1) : ℂ) := by
    rw [Complex.star_def]; exact Complex.mul_conj _
  rw [Complex.ofReal_add (Complex.normSq (a 0)), ← h0, ← h1]
  ring

lemma bergman_invol (a z : Fin 2 → ℂ) (ha : c2NormSq a < 1) (hz : c2NormSq z ≤ 1) :
    bergmanAut a (bergmanAut a z) = z := by
  have hD := b_denom_ne a z ha hz
  have hs : 0 < Real.sqrt (1 - c2NormSq a) := Real.sqrt_pos.2 (by linarith)
  have hs2 : Real.sqrt (1 - c2NormSq a) ^ 2 = 1 - c2NormSq a := Real.sq_sqrt (by linarith)
  have hA : (c2NormSq a : ℂ) = 1 - (Real.sqrt (1 - c2NormSq a) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, hs2]; push_cast; ring
  have hs' : (Real.sqrt (1 - c2NormSq a) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1s : 1 + (Real.sqrt (1 - c2NormSq a) : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 + Real.sqrt (1 - c2NormSq a)) ≠ 0 by positivity)
  funext j
  have := invol_core (a j) (z j) (c2Inner z a) _ _ hA hs' h1s hD
  rw [← this]
  conv_lhs => rw [bergmanAut]
  simp only []
  rw [inner_aut]
  simp only [bergmanAut]
  push_cast
  rfl

lemma ptsI_mem3 : ∀ k, ptsI k ∈ quatSphere3 := by
  intro k; fin_cases k <;> simp [ptsI, quatSphere3, Quaternion.normSq_def']
lemma ptsJ_mem3 : ∀ k, ptsJ k ∈ quatSphere3 := by
  intro k; fin_cases k <;> simp [ptsJ, quatSphere3, Quaternion.normSq_def']
lemma ptsI_mem2 : ∀ k, ptsI k ∈ quatSphere2 := by
  intro k; fin_cases k <;> simp [ptsI, quatSphere2, Quaternion.normSq_def']
lemma ptsJ_mem2 : ∀ k, ptsJ k ∈ quatSphere2 := by
  intro k; fin_cases k <;> simp [ptsJ, quatSphere2, Quaternion.normSq_def']

lemma schur (α : ℕ → Quaternion ℝ) (hα : ∀ n, α n ∈ quatBall4) (n : ℕ) (q : Quaternion ℝ) :
    (q ∈ quatBall4 → quatSchurCompose α n q ∈ quatBall4) ∧
    (q ∈ quatSphere3 → quatSchurCompose α n q ∈ quatSphere3) := by
  induction n with
  | zero => exact ⟨id, id⟩
  | succ n ih =>
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · exact ball4 _ _ (hα n) (ih.1 hq)
    · exact sph3 _ _ (hα n) (ih.2 hq)

lemma bergman_all (a z : Fin 2 → ℂ) (ha : a ∈ complexBall2) (hz : c2NormSq z ≤ 1) :
      (1 : ℂ) - c2Inner z a ≠ 0 ∧
      1 - c2NormSq (bergmanAut a z) =
        (1 - c2NormSq a) * (1 - c2NormSq z) / Complex.normSq ((1 : ℂ) - c2Inner z a) ∧
      (z ∈ complexBall2 → bergmanAut a z ∈ complexBall2) ∧
      (z ∈ complexSphere3 → bergmanAut a z ∈ complexSphere3) ∧
      bergmanAut a (bergmanAut a z) = z := by
  have ha' : c2NormSq a < 1 := ha
  have hD := b_denom_ne a z ha' hz
  have e := bergman_ident a z ha' hz
  have hN : 0 < Complex.normSq ((1 : ℂ) - c2Inner z a) := Complex.normSq_pos.2 hD
  refine ⟨hD, e, fun hz' => ?_, fun hz' => ?_, bergman_invol a z ha' hz⟩
  · have hz'' : c2NormSq z < 1 := hz'
    show c2NormSq (bergmanAut a z) < 1
    have : 0 < (1 - c2NormSq a) * (1 - c2NormSq z) / Complex.normSq ((1 : ℂ) - c2Inner z a) := by
      apply div_pos _ hN; apply mul_pos <;> linarith
    linarith
  · have hz'' : c2NormSq z = 1 := hz'
    show c2NormSq (bergmanAut a z) = 1
    rw [hz'', sub_self, mul_zero, zero_div] at e
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_380895.main := by
  refine ⟨⟨part1a, szego_ident, szego_circle⟩, ⟨fun α q ha hq => ?_, schur⟩,
    moments _ ptsI_mem3 ptsJ_mem3, bergman_all, ⟨fun α q ha => ?_, moments _ ptsI_mem2 ptsJ_mem2⟩⟩
  · have ha' : Quaternion.normSq α < 1 := ha
    have hD := denom_ne α q ha' hq
    exact ⟨hD, ident α q hD, inv1 α q ha' hD,
      inv2 α q ha' (denom_ne (-α) q (by rwa [Quaternion.normSq_neg]) hq)⟩
  · obtain ⟨haK, ha'⟩ := ha
    exact ⟨fun ⟨hqK, hq⟩ => ⟨imK0 α q haK hqK, ball4 α q ha' hq⟩,
      fun ⟨hqK, hq⟩ => ⟨imK0 α q haK hqK, sph3 α q ha' hq⟩⟩
