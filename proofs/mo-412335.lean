import OMAStatements.S_mo_412335
import Mathlib
open OMA.S_mo_412335

theorem OMA.solution : type_of% @OMA.S_mo_412335.main := by
  intro n hn
  have hcls : ∀ d e, cls n d = cls n e ↔ weight n d = weight n e := by
    intro d e
    unfold cls
    rw [QuotientAddGroup.mk'_eq_mk']
    constructor
    · rintro ⟨z, ⟨m, rfl⟩, hz⟩
      rw [← hz]
      simp [weight, principal]
      ring
    · intro h
      refine ⟨e - d, ⟨(e.1 - d.1, e.2.2 - d.2.2), ?_⟩, by abel⟩
      simp [weight] at h
      obtain ⟨d1, d2, d3⟩ := d
      obtain ⟨e1, e2, e3⟩ := e
      simp [principal] at h ⊢
      linarith
  refine ⟨hcls, ?_, ?_, ?_⟩
  · intro d
    obtain ⟨d1, d2, d3⟩ := d
    simp only [charts, weight, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    constructor
    · rintro ⟨p, q, r, h1, h2, -⟩
      exact ⟨-p.2 + d3, by simp at *; subst h1; subst h2; ring⟩
    · rintro ⟨k, hk⟩
      refine ⟨(d1, d3 - k), (-d2 - n * d3, d3), (d1, d3), ?_⟩
      simp
      linear_combination -hk
  · intro d p q r h
    obtain ⟨h1, h2, -, -, h5, -⟩ := h
    simp only [weight, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [h5, ← h1, ← h2]; ring
  · rintro ⟨pull, hp⟩
    have e1 := hp (n, 0, 0) (n, -1) (0, 0) (n, 0) (by simp [charts])
    have e2 : cls n (n, 0, 0) = n • cls n (1, 0, 0) := by
      rw [← map_zsmul]; simp
    rw [e2, map_zsmul, smul_eq_mul] at e1
    simp at e1
    have := Int.eq_one_of_mul_eq_one_right (by omega) e1
    omega
