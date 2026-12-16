import OMAStatements.S_mo_282082
import Mathlib

-- Problem: # A non-split projective representation of O(1,1)
-- Upstream: formal-conjectures statements/mo-282082.lean:0 (declaration OMA.S_mo_282082.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_282082

def Xm : Mat := !![0, 1; 1, 0]
def Zm : Mat := !![1, 0; 0, -1]
def Fm (g : LorentzPlane) : Mat := (if g.2.1 then Xm else 1) * (if g.2.2 then Zm else 1)

lemma irr (W : Submodule ℂ Vec) (hX : ∀ v, v ∈ W → Xm.mulVec v ∈ W)
    (hZ : ∀ v, v ∈ W → Zm.mulVec v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have h0 : (v 0 : ℂ) • (Pi.single 0 1 : Vec) ∈ W := by
    have : (v 0 : ℂ) • (Pi.single 0 1 : Vec) = (1/2 : ℂ) • (v + Zm.mulVec v) := by
      funext i; fin_cases i <;> simp [Zm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;> ring
    rw [this]; exact W.smul_mem _ (W.add_mem hv (hZ v hv))
  have h1 : (v 1 : ℂ) • (Pi.single 1 1 : Vec) ∈ W := by
    have : (v 1 : ℂ) • (Pi.single 1 1 : Vec) = (1/2 : ℂ) • (v - Zm.mulVec v) := by
      funext i; fin_cases i <;> simp [Zm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;> ring
    rw [this]; exact W.smul_mem _ (W.sub_mem hv (hZ v hv))
  have hx0 : Xm.mulVec (Pi.single 0 1 : Vec) = Pi.single 1 1 := by
    funext i; fin_cases i <;> simp [Xm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx1 : Xm.mulVec (Pi.single 1 1 : Vec) = Pi.single 0 1 := by
    funext i; fin_cases i <;> simp [Xm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have both : (Pi.single 0 1 : Vec) ∈ W ∧ (Pi.single 1 1 : Vec) ∈ W := by
    by_cases a : v 0 = 0
    · have b : v 1 ≠ 0 := by
        intro b; apply hv0; funext i; fin_cases i <;> simp [a, b]
      have e1 : (Pi.single 1 1 : Vec) ∈ W := by
        have := W.smul_mem (v 1)⁻¹ h1; rwa [smul_smul, inv_mul_cancel₀ b, one_smul] at this
      exact ⟨hx1 ▸ hX _ e1, e1⟩
    · have e0 : (Pi.single 0 1 : Vec) ∈ W := by
        have := W.smul_mem (v 0)⁻¹ h0; rwa [smul_smul, inv_mul_cancel₀ a, one_smul] at this
      exact ⟨e0, hx0 ▸ hX _ e0⟩
  rw [eq_top_iff]
  intro w _
  have : w = w 0 • (Pi.single 0 1 : Vec) + w 1 • (Pi.single 1 1 : Vec) := by
    funext i; fin_cases i <;> simp
  rw [this]; exact W.add_mem (W.smul_mem _ both.1) (W.smul_mem _ both.2)

theorem OMA.solution : type_of% @OMA.S_mo_282082.main := by
  refine ⟨Fm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : Fm = (fun p : Bool × Bool => (if p.1 then Xm else 1) * (if p.2 then Zm else 1)) ∘ Prod.snd := rfl
    rw [this]; exact continuous_of_discreteTopology.comp continuous_snd
  · rintro ⟨t, s, r⟩
    cases s <;> cases r <;> simp [Fm, Xm, Zm, Matrix.det_fin_two]
  · simp [Fm]
  · rintro ⟨t, s, r⟩ ⟨t', s', r'⟩
    cases s <;> cases r <;> cases s' <;> cases r' <;>
    first
    | (refine ⟨1, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [Fm, lorentzMul, Xm, Zm, Matrix.mul_apply, Fin.sum_univ_two]; done)
    | (refine ⟨-1, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [Fm, lorentzMul, Xm, Zm, Matrix.mul_apply, Fin.sum_univ_two]; done)
  · intro t; simp [Fm]
  · intro W hW
    apply irr W
    · intro v hv; simpa [Fm] using hW (0, true, false) v hv
    · intro v hv; simpa [Fm] using hW (0, false, true) v hv
  · rintro ⟨c, hc⟩
    have h1 := congrFun (congrFun (hc (0, true, false) (0, false, true)) 0) 1
    have h2 := congrFun (congrFun (hc (0, false, true) (0, true, false)) 0) 1
    simp [Fm, lorentzMul, Xm, Zm, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    have hg := (c (0, true, false)).ne_zero
    have hh := (c (0, false, true)).ne_zero
    have : (c (0, true, false) : ℂ) * c (0, false, true) = 0 := by linear_combination (h1 + h2) / 2
    exact mul_ne_zero hg hh this
