import OMAStatements.S_mo_382717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_382717.main := by
  intro γ ω₀ δ β f a Ψ hγ hω ha h1 h2
  set D := δ + (3 * β * a ^ 2) / (8 * ω₀) with hD
  set c := f / (2 * ω₀) with hc
  have hs : c * Real.sin Ψ = γ * a := by linarith
  have hca : D * a = c * Real.cos Ψ := by
    have : f / (2 * ω₀ * a) = c / a := by rw [hc]; field_simp
    rw [this] at h2
    field_simp at h2
    linarith
  have key : (γ ^ 2 + D ^ 2) * a ^ 2 = c ^ 2 := by
    have := Real.sin_sq_add_cos_sq Ψ
    have e1 : (γ * a) ^ 2 + (D * a) ^ 2 = c ^ 2 * (Real.sin Ψ ^ 2 + Real.cos Ψ ^ 2) := by
      rw [← hs, hca]; ring
    rw [this] at e1; nlinarith [e1]
  have habs : |f| / (2 * ω₀ * γ) = |c| / γ := by
    rw [hc, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * ω₀)]; field_simp
  have hcsq : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
  have hga : γ * a ≤ |c| := by
    apply abs_le_of_sq_le_sq' _ (abs_nonneg c) |>.2
    nlinarith [sq_nonneg (D * a)]
  refine ⟨key, ?_, ?_⟩
  · rw [habs, le_div_iff₀ hγ]; linarith
  · rw [habs]
    constructor
    · intro he
      have : γ * a = |c| := by rw [he]; field_simp
      have h3 : (D * a) ^ 2 = 0 := by
        have e : (D * a) ^ 2 = c ^ 2 - (γ * a) ^ 2 := by linear_combination key
        rw [e, hcsq, this, sub_self]
      have : D = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · linarith
      rw [neg_div]; linarith
    · intro hd
      have hD0 : D = 0 := by rw [hD, hd, neg_div]; ring
      rw [hD0] at key
      have : (γ * a) ^ 2 = |c| ^ 2 := by nlinarith
      have h4 : γ * a = |c| := by
        have := (sq_eq_sq₀ (by positivity) (abs_nonneg c)).1 this
        exact this
      rw [eq_div_iff hγ.ne']; linarith
