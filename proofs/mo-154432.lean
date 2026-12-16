import OMAStatements.S_mo_154432
import Mathlib

open OMA.S_mo_154432 in
theorem OMA.solution : type_of% @OMA.S_mo_154432.main := by
  intro n k v t hv
  constructor
  · rintro ⟨A, hA⟩
    choose f hf using hA
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    rintro p q ⟨j, hp, hq, h⟩ heq
    have h1 := hf p ⟨j, hp⟩
    have h2 := hf q ⟨j, hq⟩
    rw [heq] at h1
    exact h (h1.symm.trans h2)
  · rintro ⟨C⟩
    classical
    refine ⟨fun i j => if h : ∃ q : Interaction k v t, C q = i ∧ j ∈ q.cols then
      h.choose.symbol ⟨j, h.choose_spec.2⟩ else ⟨0, hv⟩, ?_⟩
    intro p
    refine ⟨C p, ?_⟩
    rintro ⟨j, hj⟩
    have h : ∃ q : Interaction k v t, C q = C p ∧ j ∈ q.cols := ⟨p, rfl, hj⟩
    simp only [dif_pos h]
    by_contra ne
    exact C.valid (show (conflictGraph k v t).Adj h.choose p from
      ⟨j, h.choose_spec.2, hj, ne⟩) h.choose_spec.1
