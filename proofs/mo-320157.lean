import OMAStatements.S_mo_320157

-- Problem: Permutative Yang-Baxter monoids
-- Upstream: formal-conjectures statements/mo-320157.lean:0 (declaration OMA.S_mo_320157.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_320157.main := by
  intro X T one e hP he
  obtain ⟨n, r, hn⟩ := hP.2.2 e e
  have hfix : T (e, e) = (e, e) := (he e).1
  have hit : T^[n] (e, e) = (e, e) := Function.iterate_fixed hfix n
  rw [hit] at hn
  exact (Prod.mk.inj hn).1
