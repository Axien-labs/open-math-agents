import OMAStatements.S_mo_458008
import Mathlib

-- Problem: # A smooth multiplicative quiver variety with no contraction https://mathoverflow.net/questions/458008
-- Upstream: formal-conjectures statements/mo-458008.lean:0 (declaration OMA.S_mo_458008.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MvPolynomial OMA.S_mo_458008

lemma zA : algebraMap B A z = 1 + a * b := by
  simp [z, a, b]

lemma zUnit : IsUnit (algebraMap B A z) := IsLocalization.Away.algebraMap_isUnit z

lemma smoothA : Algebra.Smooth ℂ A := by
  have : Algebra.Smooth ℂ B := {}
  have : Algebra.Smooth B A := Algebra.Smooth.of_isLocalization_Away z
  exact Algebra.Smooth.comp ℂ B A

lemma part1 (T : Type) [CommRing T] [Algebra ℂ T] (x y : T) :
    fibre x y ↔ ∃! p : A →ₐ[ℂ] T, p a = x ∧ p b = y := by
  constructor
  · rintro ⟨h1, -, -⟩
    let φ : B →ₐ[ℂ] T := MvPolynomial.aeval (fun i => if i then y else x)
    have hz : IsUnit (φ z) := by simpa [φ, z] using h1
    refine ⟨IsLocalization.Away.liftAlgHom z hz, ?_, ?_⟩
    · simp [a, b, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq, φ]
    · rintro p ⟨hpa, hpb⟩
      apply IsLocalization.algHom_ext (Submonoid.powers z)
      apply MvPolynomial.algHom_ext
      intro i
      cases i
      · show p a = (IsLocalization.Away.liftAlgHom z hz) a
        rw [hpa]
        simp [a, b, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq, φ]
      · show p b = (IsLocalization.Away.liftAlgHom z hz) b
        rw [hpb]
        simp [a, b, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq, φ]
  · rintro ⟨p, ⟨hpa, hpb⟩, -⟩
    have : IsUnit (1 + x * y) := by
      have := zUnit.map p
      rwa [zA, map_add, map_mul, map_one, hpa, hpb] at this
    exact ⟨this, by rwa [mul_comm], by rw [mul_comm]⟩

lemma noCenter : ¬ commonCenter := by
  rintro ⟨c, hc⟩
  have key : ∀ p : A →ₐ[ℂ] ℂ, p (algebraMap B A z) = c (algebraMap B A z) := by
    intro p
    obtain ⟨f, hf⟩ := hc p
    have hu := zUnit.map f
    obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hu
    have h0 := (hf (algebraMap B A z)).1
    have h1 := (hf (algebraMap B A z)).2
    rw [← hr] at h0 h1
    simp at h0 h1
    rw [← h1, h0]
  obtain ⟨p0, ⟨h0a, h0b⟩, -⟩ := (part1 ℂ (0:ℂ) 0).mp ⟨by simp, by simp, rfl⟩
  obtain ⟨p1, ⟨h1a, h1b⟩, -⟩ := (part1 ℂ (1:ℂ) 1).mp ⟨by norm_num, by norm_num, rfl⟩
  have e0 := key p0
  have e1 := key p1
  rw [zA, map_add, map_mul, map_one, h0a, h0b] at e0
  rw [zA, map_add, map_mul, map_one, h1a, h1b] at e1
  have := e0.trans e1.symm
  norm_num at this

theorem OMA.solution : type_of% @OMA.S_mo_458008.main := by
  refine ⟨fun T _ _ x y => ⟨part1 T x y, fun g => ?_⟩, smoothA, noCenter⟩
  constructor <;> rw [mul_comm, ← mul_assoc] <;> simp
