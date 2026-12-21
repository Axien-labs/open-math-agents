import OMAStatements.S_mo_82224
import Mathlib
open OMA.S_mo_82224

lemma OMA.cardA (K : Type) [Field K] [Finite K] (a : K) :
    Nat.card {q : K × K // q.1 = a * q.2 ^ 2} = Nat.card K := by
  apply Nat.card_congr
  exact { toFun := fun q => q.1.2, invFun := fun z => ⟨(a*z^2, z), rfl⟩,
          left_inv := fun q => by obtain ⟨⟨x,y⟩,h⟩ := q; simp at h; subst h; rfl,
          right_inv := fun z => rfl }

theorem OMA.solution : type_of% @OMA.S_mo_82224.main := by
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨⟨hp0, fun x y z => ?_⟩, ?_, ?_, ?_⟩
  · constructor
    · intro h; rw [← h]; ring
    · intro h
      have : (p:ℂ) * (x*y) = p * z^2 := by rw [← h]; ring
      exact mul_left_cancel₀ hp0 this
  · rintro ⟨x, y, z, hne, -, hy, hx, hz⟩
    have : z = 0 := by
      have h2 : (2 * (p:ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hp0
      have : (2 * (p:ℂ)) * z = 0 := hz
      exact (mul_eq_zero.mp this).resolve_left h2
    simp_all
  · exact ⟨0, 0, 1, by simp, by simp, rfl, rfl, by simp⟩
  · intro r hr K _ _ _ hK
    have hpK : ((p : ℕ) : K) = 0 := CharP.cast_eq_zero K p
    have : Fintype K := Fintype.ofFinite K
    have hpos : 0 < p ^ r := pow_pos hp.pos r
    have e : points K (p : K) = points K 0 := by rw [hpK]
    refine ⟨?_, ?_, ?_, e⟩
    · unfold points poleSum
      rw [Nat.card_sum, Nat.card_sum, OMA.cardA, hK]
      have h1 : Nat.card {z : K // (1:K) * z ^ 2 = 0} = 1 := by
        rw [Nat.card_eq_one_iff_exists]
        exact ⟨⟨0, by simp⟩, fun ⟨z, hz⟩ => by simp at hz; subst hz; rfl⟩
      have h2 : Nat.card {_pt : Unit // (1:K) = 0} = 0 := by
        rw [Nat.card_eq_zero]; left; constructor; rintro ⟨_, h⟩; exact one_ne_zero h
      rw [h1, h2]; ring
    · unfold points poleSum
      rw [Nat.card_sum, Nat.card_sum, OMA.cardA, hK]
      have h1 : Nat.card {z : K // (p:K) * z ^ 2 = 0} = p ^ r := by
        rw [← hK]; apply Nat.card_congr
        exact Equiv.subtypeUnivEquiv (fun z => by simp)
      have h2 : Nat.card {_pt : Unit // (p:K) = 0} = 1 := by
        rw [Nat.card_eq_one_iff_exists]
        exact ⟨⟨(), hpK⟩, fun _ => rfl⟩
      rw [h1, h2]; ring
    · unfold poleSum; omega
