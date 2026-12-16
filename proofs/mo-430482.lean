import OMAStatements.S_mo_430482
import Mathlib

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430482.main) := by
  intro h
  obtain ⟨K, hK⟩ := h (fun _ => 0) contDiff_const
  set f : ℝ → ℝ := fun x => min |x| 1 with hf
  have fc : Continuous f := by fun_prop
  obtain ⟨u, ⟨h0, hc, hd⟩, -⟩ := hK f fc ⟨1, fun x => by
    simp only [hf]; rw [abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]; exact min_le_right _ _⟩
  have key : ∀ x, u (1/2) x = f x := by
    intro x
    have gc : ContinuousOn (fun s => u s x) (Set.Icc 0 (1/2)) := by
      have : ContinuousOn (fun s : ℝ => ((s, x) : ℝ × ℝ)) (Set.Icc 0 (1/2)) := by fun_prop
      refine hc.comp this ?_
      intro s hs
      exact ⟨⟨hs.1, by linarith [hs.2]⟩, Set.mem_univ _⟩
    obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope (fun s => u s x) (fun _ => (0:ℝ))
      (by norm_num : (0:ℝ) < 1/2) gc (by
        intro s hs
        have := (hd s ⟨hs.1, by linarith [hs.2]⟩).2 x
        simpa using this)
    have : u (1/2) x - u 0 x = 0 := by
      have h2 := hcd.symm
      field_simp at h2
      linarith
    rw [← h0 x]; linarith
  have hcd2 := (hd (1/2) ⟨by norm_num, by norm_num⟩).1
  have hdiff : DifferentiableAt ℝ (u (1/2)) 0 :=
    (hcd2.differentiable (by norm_num)) 0
  have heq : u (1/2) =ᶠ[nhds (0:ℝ)] fun x => |x| := by
    have : ∀ᶠ x in nhds (0:ℝ), |x| < 1 := by
      have := (continuous_abs.tendsto (0:ℝ))
      simp only [abs_zero] at this
      exact this (Iio_mem_nhds zero_lt_one)
    filter_upwards [this] with x hx
    rw [key x]; simp only [hf]; exact min_eq_left hx.le
  exact not_differentiableAt_abs_zero (hdiff.congr_of_eventuallyEq heq.symm)
