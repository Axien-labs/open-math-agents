import OMAStatements.S_mo_510530
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510530.main := by
  rintro ⟨s, hs⟩
  -- translation by 1
  have h1 := hs (fun x => x + 1) (contDiff_id.add contDiff_const)
    ⟨fun a b h => by simpa using h, fun y => ⟨y - 1, by ring⟩⟩
    (fun x => by simp) 0 1 1
  have hd1 : deriv (fun x : ℝ => x + 1) = fun _ => 1 := by
    funext x; simp
  simp only [hd1, deriv_const] at h1
  norm_num at h1
  -- scaling by cosh 1
  set a := Real.cosh 1 with ha
  have ha0 : a ≠ 0 := (Real.cosh_pos 1).ne'
  have h2 := hs (fun x => a * x) (contDiff_const.mul contDiff_id)
    ⟨fun x y h => by simpa [ha0] using h, fun y => ⟨y / a, by field_simp⟩⟩
    (fun x => by simp [ha0]) 0 1 1
  have hd2 : deriv (fun x : ℝ => a * x) = fun _ => a := by
    funext x; simp
  simp only [hd2, deriv_const] at h2
  norm_num at h2
  -- translation by sinh 1
  set b := Real.sinh 1 with hb
  have h3 := hs (fun x => x + b) (contDiff_id.add contDiff_const)
    ⟨fun a b h => by simpa using h, fun y => ⟨y - b, by ring⟩⟩
    (fun x => by simp) 0 a 1
  have hd3 : deriv (fun x : ℝ => x + b) = fun _ => 1 := by
    funext x; simp
  simp only [hd3, deriv_const] at h3
  norm_num at h3
  -- sinh
  have h4 := hs Real.sinh Real.contDiff_sinh Real.sinh_bijective
    (fun x => by rw [Real.deriv_sinh]; exact (Real.cosh_pos x).ne') 1 1 1
  rw [Real.deriv_sinh, Real.deriv_cosh] at h4
  have hb0 : b ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
  apply hb0
  rw [← hb, ← ha] at h4
  have h2' : s 0 a = s 0 1 := by
    have := h2; field_simp at this; linarith
  have : s b a = s 1 1 := by rw [← h3, h2', h1]
  simp only [mul_one] at h4
  rw [this] at h4
  linarith
