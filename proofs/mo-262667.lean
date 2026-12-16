import OMAStatements.S_mo_262667
import Mathlib

namespace OMA.S_mo_262667

lemma part1 {A : Type*} [AddCommGroup A] (p : ℕ)
    (H : ℕ → Type*) [∀ n, AddCommGroup (H n)]
    (τ : ∀ n, H (n + 1) →+ H n) (κ : ∀ n, A →+ H n)
    (hp : 2 ≤ p) (hA : HasTorsionFreeCoords A) (hK : IsKummerSystem p H τ κ)
    (x : A) (hx : IsNonTorsion x) (m : ℤ) (hm : m ≠ 0) : ∃ n : ℕ, m • κ n x ≠ 0 := by
  obtain ⟨f, hf⟩ := hA x hx
  by_contra hcon
  push Not at hcon
  set N : ℕ := (m * f x).natAbs with hN
  have hN0 : N ≠ 0 := by simp [hN, hm, hf]
  have h := hcon N
  rw [← map_zsmul] at h
  obtain ⟨b, hb⟩ := (hK.1 N (m • x)).1 h
  have hd : ((p ^ N : ℕ) : ℤ) ∣ m * f x := by
    refine ⟨f b, ?_⟩
    have := congrArg f hb
    rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at this
    linarith
  have h1 : (p ^ N : ℕ) ∣ N := by
    rw [hN]; exact Int.natCast_dvd.mp hd
  have h2 : N < p ^ N := Nat.lt_pow_self (by omega)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) h1
  omega

end OMA.S_mo_262667

open OMA.S_mo_262667 in
theorem OMA.solution : type_of% @OMA.S_mo_262667.main := by
  refine ⟨fun p H _ τ κ hp hA hK x hx m hm => part1 p H τ κ hp hA hK x hx m hm, ?_, ?_⟩
  · intro A _ p H G _ _ τ σ κ ψ hp hA hK hcomm hker x hx m hm
    by_contra hcon
    push Not at hcon
    obtain ⟨k, hk, hkc⟩ := hker (fun n => m • κ n x)
      (fun n => by simp [map_zsmul, hK.2 n x]) (fun n => by simpa [map_zsmul] using hcon n)
    obtain ⟨n, hn⟩ := part1 p H τ κ hp hA hK x hx (k * m) (mul_ne_zero hk hm)
    exact hn (by rw [mul_smul]; exact hkc n)
  · intro p hp
    have hK : IsKummerSystem p (fun n => ZMod (p ^ n))
        (fun n => (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom)
        (fun n => Int.castAddHom (ZMod (p ^ n))) := by
      refine ⟨fun n a => ?_, fun n a => ?_⟩
      · simp only [Int.castAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        constructor
        · rintro ⟨c, hc⟩; exact ⟨c, by simp [hc]⟩
        · rintro ⟨c, hc⟩; exact ⟨c, by rw [← hc]; simp⟩
      · simp
    have hA : HasTorsionFreeCoords ℤ := fun x _ => ⟨AddMonoidHom.id ℤ, by
      intro h; exact (‹IsNonTorsion x›) 1 one_ne_zero (by simpa using h)⟩
    have hx : IsNonTorsion (1 : ℤ) := fun m hm => by simpa using hm
    refine ⟨ℤ, inferInstance, 1, fun n => ZMod (p ^ n), fun _ => PUnit, inferInstance,
      inferInstance, _, fun _ => 0, _, fun _ => 0, hA, hx, hK, fun _ _ => rfl,
      fun m hm => part1 p _ _ _ hp hA hK 1 hx m hm, fun _ => rfl⟩
