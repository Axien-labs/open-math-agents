import OMAStatements.S_mo_391516
import Mathlib

-- Problem: # Degree of a finite self-map on a rigid Calabi-Yau threefold (MO 391516)
-- Upstream: formal-conjectures statements/mo-391516.lean:0 (declaration OMA.S_mo_391516.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_391516.main := by
  intro X _ _ _ _ _ _ f J d h g hJ hx0 hloc hh hg hcov
  obtain ⟨x0, hx0⟩ := hx0
  have hconst : ∀ y, J y = J x0 := fun y => hJ.apply_eq_of_compactSpace y x0
  have hlh : IsLocalHomeomorph f := by
    intro y
    obtain ⟨e, he, hfe⟩ := hloc y (by rw [hconst y]; exact hx0)
    exact ⟨e, he, hfe⟩
  have hc : IsCoveringMap f := isLocalHomeomorph_iff_isCoveringMap.mp hlh
  refine ⟨hc, ?_⟩
  obtain ⟨c, l, hc1, hl1, hbij⟩ := hcov hc
  have hli : ∀ i, l i = c i * d := by
    intro i
    obtain ⟨eq⟩ := hbij i
    simpa using Fintype.card_congr eq
  subst hg
  simp only [OMA.S_mo_391516.alt, OMA.S_mo_391516.bettiEuler, hli] at hc1 hl1
  push_cast at hc1 hl1
  have hd : ((d : ℤ) - 1) * (2 * (h : ℤ)) = 0 := by nlinarith
  have hpos : (0 : ℤ) < 2 * h := by omega
  rcases mul_eq_zero.mp hd with h1 | h1
  · omega
  · omega
