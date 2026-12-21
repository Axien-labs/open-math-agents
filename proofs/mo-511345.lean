import OMAStatements.S_mo_511345
import Mathlib
open OMA.S_mo_511345 Filter Topology Set
open scoped ContDiff

lemma u_pos : ∀ x : ℝ, 0 < x → 0 < u.val x := fun x hx => by
  show 0 < expNegInvGlue x
  exact expNegInvGlue.pos_of_pos hx

lemma u_nonpos : ∀ x : ℝ, x ≤ 0 → u.val x = 0 := fun x hx =>
  expNegInvGlue.zero_of_nonpos hx

lemma u_mem_pow (k : ℕ) : u ∈ m ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · let v : A := ⟨fun x => expNegInvGlue ((k:ℝ) * x), expNegInvGlue.contDiff.comp (contDiff_const.mul contDiff_id)⟩
    have hv : v ∈ m := by
      show expNegInvGlue ((k:ℝ) * 0) = 0
      simp [expNegInvGlue.zero_of_nonpos]
    have : v ^ k = u := by
      apply Subtype.ext
      funext x
      show (expNegInvGlue ((k:ℝ) * x)) ^ k = expNegInvGlue x
      have hk' : (0:ℝ) < k := by exact_mod_cast hk
      rcases le_or_gt x 0 with h | h
      · rw [expNegInvGlue.zero_of_nonpos h, expNegInvGlue.zero_of_nonpos (by nlinarith)]
        exact zero_pow hk.ne'
      · simp only [expNegInvGlue, if_neg (not_le.2 h), if_neg (not_le.2 (mul_pos hk' h))]
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
    rw [← this]; exact Ideal.pow_mem_pow hv k

lemma X_main : u ∉ germZero ∧ u ∈ m ∧
    (∀ k : ℕ, (germZero ⊔ Ideal.span ({u} : Set A)) ⊔ m ^ k = germZero ⊔ m ^ k) ∧
    velocities u.val = Iic 0 ∧ velocities (fun _ => 0) = univ ∧
    velocities u.val ≠ velocities (fun _ => 0) := by
  have h4 : velocities u.val = Iic 0 := by
    ext v
    simp only [velocities, mem_setOf_eq, mem_Iic]
    constructor
    · rintro ⟨γ, -, h0, hd, hz⟩
      by_contra hv
      push_neg at hv
      have hs := (hasDerivAt_iff_tendsto_slope.1 hd)
      have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < slope γ 0 t :=
        (hs.mono_left (nhdsWithin_mono _ (fun t (ht : 0 < t) => ne_of_gt ht))).eventually (lt_mem_nhds hv)
      have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and hz)).exists
      have : 0 < γ t := by
        simp only [slope_def_field, h0, sub_zero] at ht1
        exact (div_pos_iff_of_pos_right ht2).1 ht1
      exact (u_pos _ this).ne' ht3
    · intro hv
      refine ⟨fun t => v * t, contDiffAt_const.mul contDiffAt_id, by simp, ?_, ?_⟩
      · simpa using (hasDerivAt_id (0:ℝ)).const_mul v
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact u_nonpos _ (mul_nonpos_of_nonpos_of_nonneg hv (le_of_lt ht))
  have h5 : velocities (fun _ => (0:ℝ)) = univ := by
    ext v
    simp only [velocities, mem_setOf_eq, mem_univ, iff_true]
    refine ⟨fun t => v * t, contDiffAt_const.mul contDiffAt_id, by simp, ?_, Eventually.of_forall fun _ => by simp⟩
    simpa using (hasDerivAt_id (0:ℝ)).const_mul v
  refine ⟨?_, ?_, ?_, h4, h5, ?_⟩
  · intro h
    have h' : ∀ᶠ x in 𝓝 (0:ℝ), u.val x = 0 := h
    obtain ⟨t, ht1, ht2⟩ := ((h'.filter_mono nhdsWithin_le_nhds : ∀ᶠ x in 𝓝[>] (0:ℝ), u.val x = 0).and self_mem_nhdsWithin).exists
    exact (u_pos t ht2).ne' ht1
  · show u.val 0 = 0
    exact u_nonpos 0 le_rfl
  · intro k
    apply le_antisymm
    · refine sup_le (sup_le le_sup_left ?_) le_sup_right
      exact (Ideal.span_le.2 (by simpa using u_mem_pow k)).trans le_sup_right
    · exact sup_le_sup_right le_sup_left _
  · rw [h4, h5]
    intro h
    have : (1:ℝ) ∈ Iic (0:ℝ) := by rw [h]; trivial
    norm_num at this

theorem OMA.solution : type_of% @OMA.S_mo_511345.main := by
  exact X_main
