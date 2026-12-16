import OMAStatements.S_mo_401060
import Mathlib

open OMA.S_mo_401060

def Good (P : ParticleEnd) : Prop := ∃ L : ℕ, ∀ (x : FiniteParticles) (m : ℕ), P x m ≠ 0 →
  ∃ n ∈ x.support, n ≤ m + L ∧ m ≤ n + L

lemma good_lc (g : ℕ → FiniteParticles) (h : ∀ n m, g n m ≠ 0 → n ≤ m + 1 ∧ m ≤ n + 1) :
    Good (Finsupp.linearCombination ℂ g) := by
  refine ⟨1, fun x m hm => ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hm
  rw [Finsupp.finset_sum_apply] at hm
  obtain ⟨n, hn, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  refine ⟨n, hn, h n m ?_⟩
  intro h0; apply h2; simp [h0]

lemma good_create (f : ℂ) : Good (create f) := by
  unfold create
  apply good_lc
  intro n m h
  rw [Finsupp.single_apply] at h
  split_ifs at h with h1
  · omega
  · simp at h

lemma good_annihilate (f : ℂ) : Good (annihilate f) := by
  unfold annihilate
  apply good_lc
  intro n m h
  cases n with
  | zero => simp at h
  | succ k =>
    simp only [Finsupp.single_apply] at h
    split_ifs at h with h1
    · omega
    · simp at h

def goodSub : Subalgebra ℂ ParticleEnd where
  carrier := {P | Good P}
  mul_mem' := by
    rintro P Q ⟨L1, h1⟩ ⟨L2, h2⟩
    refine ⟨L1 + L2, fun x m hm => ?_⟩
    obtain ⟨k, hk, a1, a2⟩ := h1 (Q x) m hm
    obtain ⟨n, hn, b1, b2⟩ := h2 x k (Finsupp.mem_support_iff.mp hk)
    exact ⟨n, hn, by omega, by omega⟩
  add_mem' := by
    rintro P Q ⟨L1, h1⟩ ⟨L2, h2⟩
    refine ⟨L1 + L2, fun x m hm => ?_⟩
    have : P x m ≠ 0 ∨ Q x m ≠ 0 := by
      by_contra hc; push Not at hc
      apply hm; simp [hc.1, hc.2]
    rcases this with h | h
    · obtain ⟨n, hn, a, b⟩ := h1 x m h; exact ⟨n, hn, by omega, by omega⟩
    · obtain ⟨n, hn, a, b⟩ := h2 x m h; exact ⟨n, hn, by omega, by omega⟩
  one_mem' := ⟨0, fun x m hm => ⟨m, by simpa using hm, by omega, by omega⟩⟩
  zero_mem' := ⟨0, fun x m hm => by simp at hm⟩
  algebraMap_mem' := by
    intro r
    refine ⟨0, fun x m hm => ⟨m, ?_, by omega, by omega⟩⟩
    have : (algebraMap ℂ ParticleEnd r) x = r • x := rfl
    rw [this] at hm
    rw [Finsupp.mem_support_iff]
    intro h; apply hm; simp [h]

lemma generated_good (P) (hP : P ∈ generated) : Good P := by
  have : generated ≤ goodSub := by
    unfold generated
    apply Algebra.adjoin_le
    rintro _ (⟨f, rfl⟩ | ⟨f, rfl⟩)
    · exact good_create f
    · exact good_annihilate f
  exact this hP

lemma part2 : ¬ forwardEvolutionByHeisenbergCreation := by
  intro h
  have := h 1 1 [1]
  simp [heisenbergCreate, evolve, create] at this
  have e : ((Finsupp.single 1 1 : ℕ →₀ ℂ) * Finsupp.single 1 1) = Finsupp.single 1 1 := by
    ext i; simp [Finsupp.single_apply]
  rw [e] at this
  have h1 := congrArg (fun z => z 1) this
  simp [Finsupp.linearCombination_apply, Finsupp.sum_single_index] at h1
  have h2 := congrArg Complex.im h1
  have h3 : Real.sin 1 = 0 := by
    simp [Complex.exp_im] at h2
    linarith [h2]
  have := Real.sin_pos_of_pos_of_lt_pi (x := 1) one_pos (by linarith [Real.pi_gt_three])
  linarith

lemma vmem : Memℓp (fun n : ℕ => ((1/2 : ℂ))^n) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have : Summable (fun n : ℕ => ((1/2:ℝ)^2)^n) := summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine this.congr (fun n => ?_)
  simp [← pow_mul, mul_comm, norm_pow]

noncomputable def vv : lp (fun _ : ℕ => ℂ) 2 := ⟨_, vmem⟩

noncomputable def AA : Fock →L[ℂ] Fock := (innerSL ℂ vv).smulRight (lp.single 2 0 (1:ℂ))

lemma AA_e (n : ℕ) : AA (includeFinite (Finsupp.single n 1)) 0 = (1/2:ℂ)^n := by
  simp [AA, includeFinite, vv, lp.inner_eq_tsum, lp.single_apply]
  rw [tsum_eq_single n (fun i hi => by simp [Pi.single_apply, hi])]
  simp [map_ofNat]

lemma inc0 (x : FiniteParticles) (m : ℕ) : (includeFinite x) m = x m := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single a b =>
    simp [includeFinite, lp.single_apply, Pi.single_apply, Finsupp.single_apply]
    simp [eq_comm]

lemma part1 : ¬ everyBoundedOperatorGenerated := by
  intro h
  obtain ⟨P, hP, hA⟩ := h AA
  obtain ⟨L, hL⟩ := generated_good P hP
  have := hA (Finsupp.single (L+1) 1)
  have h0 := congrArg (fun z : Fock => z 0) this
  simp only at h0
  rw [AA_e] at h0
  have : (includeFinite (P (Finsupp.single (L+1) 1))) 0 = P (Finsupp.single (L+1) 1) 0 := by
    exact inc0 _ _
  rw [this] at h0
  by_cases hz : P (Finsupp.single (L+1) 1) 0 = 0
  · rw [hz] at h0; simp at h0
  · obtain ⟨n, hn, a, b⟩ := hL _ _ hz
    simp at hn; omega

theorem OMA.solution : type_of% @OMA.S_mo_401060.main := by
  exact ⟨part1, part2⟩
