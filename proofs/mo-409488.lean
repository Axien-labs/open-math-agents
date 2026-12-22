import OMAStatements.S_mo_409488
import Mathlib

open MeasureTheory Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_409488.main := by
  intro p p' p'' m hp0 hp'0 hd hd' hi' hi'' hz hl hl'
  have h1 : ∫ x in Ioi (0 : ℝ), p'' x = 0 - p' 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto hp'0 hd' hi'' hl'
  have h2 : ∫ x in Ioi (0 : ℝ), p' x = 0 - p 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto hp0 hd hi' hl
  rw [integral_sub (hi''.div_const _) hi', integral_div, h1, h2, hz]
  ring
