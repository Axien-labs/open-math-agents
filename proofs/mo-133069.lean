import OMAStatements.S_mo_133069
import Mathlib

-- Problem: # Nisnevich covers of algebraic spaces
-- Upstream: formal-conjectures statements/mo-133069.lean:0 (declaration OMA.S_mo_133069.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_133069.main := by
  intro X S _ _
  exact ⟨X, id, fun _ => True, fun _ => True, trivial, trivial⟩
