import OMAStatements.S_mo_327199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_327199.main := by
  intro f hf hne
  constructor
  · intro h
    have h1 : ∀ x, deriv f x = 0 := by
      intro x
      have := h (fun _ => 1) (differentiable_const _) (fun _ => one_ne_zero) x
      simp at this
      rcases this with h | h
      · exact h
      · exact absurd h (hne x)
    have hc : ∀ x, f x = f 0 := fun x =>
      is_const_of_deriv_eq_zero hf h1 x 0
    exact ⟨f 0, hne 0, hc⟩
  · rintro ⟨c, hc, hfc⟩ g hg hgne x
    have : f = fun _ => c := funext hfc
    subst this
    have hd : deriv (fun t => c * g t) x = c * deriv g x := deriv_const_mul c (hg x)
    simp only at hd ⊢
    rw [hd]
    have := hgne x
    field_simp
