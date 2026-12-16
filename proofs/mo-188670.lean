import OMAStatements.S_mo_188670
import Mathlib
open OMA.S_mo_188670

lemma intSum_eq (f : Nat → Int) (n : Nat) : intSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

lemma popcount_le : ∀ n s, popcount n s ≤ n
  | 0, _ => le_refl _
  | n + 1, s => by
      have := popcount_le n (s / 2)
      have : s % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
      show s % 2 + popcount n (s / 2) ≤ n + 1
      omega

lemma intSum_double (g : Nat → Int) (m : Nat) :
    intSum g (2 * m) = intSum (fun t => g (2 * t) + g (2 * t + 1)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show intSum g (2 * m + 1 + 1) = _
    simp only [intSum] at *
    rw [ih]; ring

lemma eig_le {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (A : V →ₗ[K] W) (B : W →ₗ[K] V) (lam : K) (hl : lam ≠ 0) :
    Module.finrank K (LinearMap.ker (B.comp A - lam • LinearMap.id)) ≤
    Module.finrank K (LinearMap.ker (A.comp B - lam • LinearMap.id)) := by
  let f : LinearMap.ker (B.comp A - lam • LinearMap.id) →ₗ[K]
      LinearMap.ker (A.comp B - lam • LinearMap.id) :=
    (A.comp (Submodule.subtype _)).codRestrict _ (by
      intro v
      have hv := v.2
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
      rw [Submodule.coe_subtype, hv, map_smul])
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  have hv2 := v.2
  rw [LinearMap.mem_ker] at hv
  have h0 : A v = 0 := by
    have := congrArg Subtype.val hv
    simpa [f] using this
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.id_apply, h0, map_zero, zero_sub, neg_eq_zero] at hv2
  rw [Submodule.mem_bot]
  ext
  simpa [hl] using hv2

lemma euler {K : Type} [Field K] (C : Nat → Type)
      [∀ r, AddCommGroup (C r)] [∀ r, Module K (C r)] [∀ r, Module.Finite K (C r)]
      (d : ∀ r, C r →ₗ[K] C (r + 1)) (n : Nat) :
      intSum (fun r =>
        (-1 : Int) ^ r *
          ((Module.finrank K (LinearMap.ker (d r)) : Int) -
            (if r = 0 then (0 : Int) else (Module.finrank K (LinearMap.range (d (r - 1))) : Int))))
        (n + 1) = intSum (fun r => (-1 : Int) ^ r * (Module.finrank K (C r) : Int)) (n + 1)
        - (-1) ^ n * (Module.finrank K (LinearMap.range (d n)) : Int) := by
  have rn : ∀ r, (Module.finrank K (LinearMap.ker (d r)) : Int) =
      Module.finrank K (C r) - Module.finrank K (LinearMap.range (d r)) := by
    intro r
    have := LinearMap.finrank_range_add_finrank_ker (d r)
    omega
  induction n with
  | zero => simp [intSum_eq, rn]
  | succ n ih =>
    rw [intSum_eq] at ih ⊢
    rw [intSum_eq] at ih
    rw [Finset.sum_range_succ, ih, intSum_eq, Finset.sum_range_succ (n := n + 1)]
    have e : (Module.finrank K (LinearMap.range (d (n + 1 - 1))) : Int) =
        Module.finrank K (LinearMap.range (d n)) := rfl
    simp only [rn, if_neg (Nat.succ_ne_zero n), e]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_188670.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ V W _ _ _ _ _ _ A B
    refine ⟨fun lam hl => le_antisymm (eig_le A B lam hl) (eig_le B A lam hl), fun h => ?_⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker A
    have h2 := LinearMap.finrank_range_add_finrank_ker B
    omega
  · intro K _ n C _ _ _ d hd
    rw [euler C d n, hd]
    rw [LinearMap.range_zero, finrank_bot]
    ring
  · intro n circles M q
    simp only [kauffmanBracket, khovanovGradDim, intSum_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (popcount_le n s)))]
    ring
  · intro n circles M q
    simp only [kauffmanBracket]
    rw [pow_succ 2 n, mul_comm _ 2, intSum_double]
    simp only [intSum_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    have e1 : popcount (n + 1) (2 * t) = popcount n t := by
      show (2 * t) % 2 + popcount n (2 * t / 2) = _
      rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num)]; simp
    have e2 : popcount (n + 1) (2 * t + 1) = popcount n t + 1 := by
      show (2 * t + 1) % 2 + popcount n ((2 * t + 1) / 2) = _
      have : (2 * t + 1) / 2 = t := by omega
      rw [this]; omega
    rw [e1, e2]
    ring
