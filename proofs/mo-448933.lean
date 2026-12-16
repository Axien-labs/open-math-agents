import OMAStatements.S_mo_448933
import Mathlib

open MeasureTheory
open scoped ENNReal

lemma map_wd {Z A : Type} [MeasurableSpace Z] [MeasurableSpace A] (μ : Measure Z) (T : Z → A) (hT : Measurable T) (L : A → ℝ≥0∞) (hL : Measurable L) :
  (μ.withDensity (L ∘ T)).map T = (μ.map T).withDensity L := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    setLIntegral_map hs hL hT]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_448933.main := by
  intro Z A D _ _ μ _ T hT m t u w L hL h0 hinf ν
  have hint : ∫⁻ a, L a ∂(μ.map T) = ∫⁻ z, L (T z) ∂μ := lintegral_map hL hT
  have hmapT : ν.map T = OMA.S_mo_448933.posterior (μ.map T) L := by
    simp only [ν, OMA.S_mo_448933.posterior, Measure.map_smul, hint]
    rw [map_wd μ T hT L hL]
    rfl
  refine ⟨?_, hmapT, ?_, ?_⟩
  · simp only [ν, OMA.S_mo_448933.posterior, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 hinf
  · intro Y _ F hF
    rw [← hmapT, Measure.map_map hF hT]
  · intro v hv
    have : (w ∘ OMA.S_mo_448933.observe v t ∘ T) = L ∘ T := by
      funext z
      show w (fun j => v (T z) (t j)) = w (fun j => u (T z) (t j))
      simp only [hv]
    rw [this]
