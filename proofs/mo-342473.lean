import OMAStatements.S_mo_342473
import Mathlib

-- Problem: # The most frequent value of the divisor function up to x tends to infinity
-- Upstream: formal-conjectures statements/mo-342473.lean:0 (declaration OMA.S_mo_342473.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
open Finset

namespace MF

def P (x : ℕ) : Finset ℕ := (range (x+1)).filter Nat.Prime
noncomputable def L (x : ℕ) : ℝ := ∑ p ∈ P x, (1:ℝ)/p
def I (x : ℕ) : Finset ℕ := Icc 1 x
noncomputable def w (n : ℕ) : ℝ := (n.primeFactors.card : ℝ)

lemma I_eq (x : ℕ) : I x = Ioc 0 x := by ext; simp [I]; omega

lemma card_I (x : ℕ) : (I x).card = x := by simp [I]

lemma primeFactors_eq {x n : ℕ} (hn : n ∈ I x) : n.primeFactors = (P x).filter (· ∣ n) := by
  ext p
  simp only [I, mem_Icc] at hn
  simp only [Nat.mem_primeFactors, P, mem_filter, mem_range]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨by linarith [Nat.le_of_dvd (by omega) hd], hp⟩, hd⟩
  · rintro ⟨⟨_, hp⟩, hd⟩
    exact ⟨hp, hd, by omega⟩

lemma w_eq {x n : ℕ} (hn : n ∈ I x) : w n = ∑ p ∈ P x, if p ∣ n then (1:ℝ) else 0 := by
  rw [w, primeFactors_eq hn, Finset.sum_boole]

lemma L_nonneg (x : ℕ) : 0 ≤ L x := sum_nonneg (fun _ _ => by positivity)

lemma P_pos {x p : ℕ} (hp : p ∈ P x) : 0 < p := by
  simp only [P, mem_filter] at hp; exact hp.2.pos

lemma div_lower (x p : ℕ) (hp : 0 < p) : (x:ℝ)/p - 1 ≤ ((x/p : ℕ):ℝ) := by
  have h1 := Nat.div_add_mod x p
  have h2 := Nat.mod_lt x hp
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  have : (x:ℝ) = p * ((x/p:ℕ):ℝ) + ((x%p : ℕ):ℝ) := by exact_mod_cast h1.symm
  have h3 : ((x%p:ℕ):ℝ) < p := by exact_mod_cast h2
  nlinarith

lemma S1_eq (x : ℕ) : ∑ n ∈ I x, w n = ∑ p ∈ P x, ((x / p : ℕ) : ℝ) := by
  rw [sum_congr rfl (fun n hn => w_eq hn), sum_comm]
  refine sum_congr rfl (fun p _ => ?_)
  rw [sum_boole, I_eq, Nat.Ioc_filter_dvd_card_eq_div]

lemma S1_lower (x : ℕ) : x * L x - (x + 1) ≤ ∑ n ∈ I x, w n := by
  rw [S1_eq]
  have hc : ((P x).card : ℝ) ≤ x + 1 := by
    have := card_filter_le (range (x+1)) Nat.Prime
    rw [card_range] at this
    exact_mod_cast this
  calc (x:ℝ) * L x - (x+1) ≤ ∑ p ∈ P x, ((x:ℝ)/p - 1) := by
        rw [sum_sub_distrib, L, mul_sum]
        simp only [sum_const, nsmul_eq_mul, mul_one]
        have : ∑ i ∈ P x, (x:ℝ) * (1 / i) = ∑ i ∈ P x, (x:ℝ) / i := by
          apply sum_congr rfl; intro i _; ring
        linarith
    _ ≤ _ := sum_le_sum (fun p hp => div_lower x p (P_pos hp))

lemma pair_count (x p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    ((((I x).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℕ) : ℝ)
      ≤ (x:ℝ) * ((1/p) * (1/q)) + (if p = q then (x:ℝ) * (1/p) else 0) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  by_cases h : p = q
  · subst h
    simp only [and_self, if_true]
    rw [I_eq, Nat.Ioc_filter_dvd_card_eq_div]
    have := Nat.cast_div_le (m := x) (n := p) (α := ℝ)
    have : (0:ℝ) ≤ x * ((1/p) * (1/p)) := by positivity
    rw [div_eq_mul_one_div] at *
    linarith
  · rw [if_neg h, add_zero]
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr h
    have : (I x).filter (fun n => p ∣ n ∧ q ∣ n) = (I x).filter (fun n => p * q ∣ n) := by
      apply filter_congr; intro n _
      exact ⟨fun ⟨a, b⟩ => hcop.mul_dvd_of_dvd_of_dvd a b,
        fun hd => ⟨dvd_trans (dvd_mul_right p q) hd, dvd_trans (dvd_mul_left q p) hd⟩⟩
    rw [this, I_eq, Nat.Ioc_filter_dvd_card_eq_div]
    calc ((x/(p*q) : ℕ):ℝ) ≤ (x:ℝ)/((p*q : ℕ):ℝ) := Nat.cast_div_le
      _ = _ := by push_cast; field_simp

lemma S2_upper (x : ℕ) : ∑ n ∈ I x, w n ^ 2 ≤ x * L x ^ 2 + x * L x := by
  have e : ∀ n ∈ I x, w n ^ 2 = ∑ p ∈ P x, ∑ q ∈ P x, if (p ∣ n ∧ q ∣ n) then (1:ℝ) else 0 := by
    intro n hn
    rw [w_eq hn, sq, sum_mul_sum]
    apply sum_congr rfl; intro p _; apply sum_congr rfl; intro q _
    by_cases h1 : p ∣ n <;> by_cases h2 : q ∣ n <;> simp [h1, h2]
  rw [sum_congr rfl e, sum_comm]
  calc ∑ p ∈ P x, ∑ n ∈ I x, ∑ q ∈ P x, (if (p ∣ n ∧ q ∣ n) then (1:ℝ) else 0)
      = ∑ p ∈ P x, ∑ q ∈ P x, ((((I x).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℕ) : ℝ) := by
        apply sum_congr rfl; intro p _; rw [sum_comm]
        apply sum_congr rfl; intro q _; rw [sum_boole]
    _ ≤ ∑ p ∈ P x, ∑ q ∈ P x, ((x:ℝ) * ((1/p) * (1/q)) + (if p = q then (x:ℝ) * (1/p) else 0)) := by
        apply sum_le_sum; intro p hp; apply sum_le_sum; intro q hq
        simp only [P, mem_filter] at hp hq
        exact pair_count x p q hp.2 hq.2
    _ = x * L x ^ 2 + x * L x := by
        simp only [sum_add_distrib]
        congr 1
        · rw [L, sq, sum_mul_sum, mul_sum]
          apply sum_congr rfl; intro p _; rw [mul_sum]
        · rw [L, mul_sum]
          apply sum_congr rfl; intro p hp
          rw [sum_ite_eq, if_pos hp]

lemma var_upper (x : ℕ) (hx : 1 ≤ x) : ∑ n ∈ I x, (w n - L x) ^ 2 ≤ 5 * x * L x := by
  have h : ∀ n ∈ I x, (w n - L x) ^ 2 = w n ^ 2 - 2 * L x * w n + L x ^ 2 := by intros; ring
  rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_I, nsmul_eq_mul]
  have h1 := S2_upper x
  have h2 := S1_lower x
  have h3 := L_nonneg x
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  nlinarith

lemma cheb (x : ℕ) (T : ℝ) (hT : 0 < T) :
    (((I x).filter (fun n => T ≤ |w n - L x|)).card : ℝ) * T^2 ≤ ∑ n ∈ I x, (w n - L x)^2 := by
  calc (((I x).filter (fun n => T ≤ |w n - L x|)).card : ℝ) * T^2
      = ∑ n ∈ (I x).filter (fun n => T ≤ |w n - L x|), T^2 := by simp
    _ ≤ ∑ n ∈ (I x).filter (fun n => T ≤ |w n - L x|), (w n - L x)^2 := by
        apply sum_le_sum; intro n hn; rw [mem_filter] at hn
        rw [← sq_abs (w n - L x)]; exact pow_le_pow_left₀ hT.le hn.2 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)


lemma sum_inv_sq (x : ℕ) (hx : 2 ≤ x) : ∑ d ∈ Icc 2 x, (1:ℝ)/((d:ℝ)^2) ≤ 3/4 - 1/x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have : (1:ℝ)/((n+1:ℕ):ℝ)^2 ≤ 1/n - 1/((n+1:ℕ):ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma nonsq (x : ℕ) : (((I x).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤ 3 * x / 4 := by
  have hsub : (I x).filter (fun n => ¬ Squarefree n) ⊆
      (Icc 2 x).biUnion (fun d => (I x).filter (fun n => d*d ∣ n)) := by
    intro n hn
    simp only [mem_filter, I, mem_Icc] at hn
    obtain ⟨⟨h0, hx⟩, hns⟩ := hn
    rw [Squarefree] at hns
    push_neg at hns
    obtain ⟨d, hd, hu⟩ := hns
    rw [Nat.isUnit_iff] at hu
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd; omega
    have hdn : d ≤ n := Nat.le_of_dvd (by omega) (dvd_trans (dvd_mul_right d d) hd)
    simp only [mem_biUnion, mem_Icc, mem_filter, I]
    exact ⟨d, ⟨by omega, by omega⟩, ⟨h0, hx⟩, hd⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := Icc 2 x) (t := fun d => (I x).filter (fun n => d*d ∣ n))
  have h3 : ∀ d ∈ Icc 2 x, (((I x).filter (fun n => d*d ∣ n)).card : ℝ) ≤ x * (1/((d:ℝ)^2)) := by
    intro d _
    rw [I_eq, Nat.Ioc_filter_dvd_card_eq_div]
    calc ((x/(d*d) : ℕ):ℝ) ≤ (x:ℝ)/((d*d : ℕ):ℝ) := Nat.cast_div_le
      _ = _ := by push_cast; ring
  have hs : ∑ d ∈ Icc 2 x, (1/((d:ℝ)^2)) ≤ 3/4 := by
    rcases Nat.lt_or_ge x 2 with h | h
    · have : Icc 2 x = ∅ := by ext; simp; omega
      rw [this, sum_empty]; norm_num
    · have := sum_inv_sq x h
      have : (0:ℝ) ≤ 1/x := by positivity
      linarith
  calc (((I x).filter (fun n => ¬ Squarefree n)).card : ℝ)
        ≤ ∑ d ∈ Icc 2 x, (((I x).filter (fun n => d*d ∣ n)).card : ℝ) := by
        exact_mod_cast h1.trans h2
    _ ≤ ∑ d ∈ Icc 2 x, (x:ℝ) * (1/((d:ℝ)^2)) := sum_le_sum h3
    _ = x * ∑ d ∈ Icc 2 x, (1/((d:ℝ)^2)) := by rw [mul_sum]
    _ ≤ x * (3/4) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 3 * x / 4 := by ring

lemma two_pow_le (n : ℕ) (hn : n ≠ 0) : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn]
  apply Finset.pow_card_le_prod
  intro p hp
  have : 1 ≤ n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  omega

lemma sqfree_card (n : ℕ) (hn : n ≠ 0) (hs : Squarefree n) :
    n.divisors.card = 2 ^ n.primeFactors.card := by
  rw [Nat.card_divisors hn, Finset.prod_congr rfl (g := fun _ => 2)]
  · simp
  intro p hp
  have h1 : 1 ≤ n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have h2 := (Nat.squarefree_iff_factorization_le_one hn).mp hs p
  omega

lemma L_mono {x y : ℕ} (h : x ≤ y) : L x ≤ L y := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p; simp only [P, mem_filter, mem_range]; intro hp; exact ⟨by omega, hp.2⟩
  · intros; positivity

lemma L_unbounded (B : ℝ) : ∃ x, B < L x := by
  by_contra h
  push_neg at h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c := B)
  · intro n; apply Set.indicator_nonneg; intro _ _; positivity
  · intro n
    have e : ∑ i ∈ range (n+1), Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) i = L n := by
      rw [L, P, sum_filter]; apply sum_congr rfl; intro i _
      simp [Set.indicator]
    calc ∑ i ∈ range n, Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) i
        ≤ ∑ i ∈ range (n+1), Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) i := by
          apply sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          intros; apply Set.indicator_nonneg; intro _ _; positivity
      _ = L n := e
      _ ≤ B := h n


lemma window_card (L T : ℝ) (hT : 0 < T) (hLT : T < L) :
    (((Ico ⌊L - T⌋₊ (⌊L + T⌋₊ + 1)).card : ℕ) : ℝ) ≤ 2 * T + 2 := by
  rw [Nat.card_Ico]
  have hmono : ⌊L - T⌋₊ ≤ ⌊L + T⌋₊ := Nat.floor_mono (by linarith)
  rw [Nat.cast_sub (by omega)]
  push_cast
  have h1 : (⌊L + T⌋₊ : ℝ) ≤ L + T := Nat.floor_le (by linarith)
  have h2 : L - T < (⌊L - T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

lemma window_mem (L T : ℝ) (n : ℕ) (h : |(n:ℝ) - L| < T) :
    n ∈ Ico ⌊L - T⌋₊ (⌊L + T⌋₊ + 1) := by
  rw [abs_lt] at h
  rw [mem_Ico]
  constructor
  · apply Nat.floor_le_of_le; linarith
  · have : n ≤ ⌊L + T⌋₊ := Nat.le_floor (by linarith)
    omega

theorem main_thm (N : ℕ) : ∃ X : ℕ, ∀ x : ℕ, X ≤ x → ∀ k : ℕ,
    OMA.S_mo_342473.IsMostFrequent x k → N ≤ k := by
  obtain ⟨X, hX⟩ := L_unbounded (max (10^8) (4*N))
  refine ⟨X, fun x hx k hk => ?_⟩
  by_contra hkN
  push_neg at hkN
  have hL : max (10^8) (4*N:ℝ) < L x := lt_of_lt_of_le hX (L_mono hx)
  have hL1 : (10^8:ℝ) < L x := lt_of_le_of_lt (le_max_left _ _) hL
  have hL2 : (4*N:ℝ) < L x := lt_of_le_of_lt (le_max_right _ _) hL
  have hN0 : (0:ℝ) ≤ N := by positivity
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h
      have hP : P 0 = ∅ := by
        ext p; simp only [P, mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]
        intro hp; have : p = 0 := by omega
        subst this; exact Nat.not_prime_zero
      have : L 0 = 0 := by rw [L, hP, sum_empty]
      linarith
    · exact h
  have hxr : (1:ℝ) ≤ x := by exact_mod_cast hx1
  have hV := var_upper x hx1
  set Lx := L x with hLx
  set T1 : ℝ := Lx / 1000 with hT1
  have hT1pos : 0 < T1 := by rw [hT1]; linarith
  -- bad set 1
  set B1 := (I x).filter (fun n => T1 ≤ |w n - Lx|) with hB1
  have hb1 := cheb x T1 hT1pos
  -- nonsquarefree
  set NS := (I x).filter (fun n => ¬ Squarefree n) with hNS
  have hns := nonsq x
  -- good set
  set G := (I x).filter (fun n => Squarefree n ∧ |w n - Lx| < T1) with hG
  have hcover : I x ⊆ G ∪ NS ∪ B1 := by
    intro n hn
    simp only [hG, hNS, hB1, mem_union, mem_filter]
    by_cases hs : Squarefree n
    · by_cases ht : |w n - Lx| < T1
      · left; left; exact ⟨hn, hs, ht⟩
      · right; exact ⟨hn, le_of_not_gt ht⟩
    · left; right; exact ⟨hn, hs⟩
  have hcov : (x:ℝ) ≤ (G.card:ℝ) + NS.card + B1.card := by
    have h1 := card_le_card hcover
    have h2 := card_union_le (G ∪ NS) B1
    have h3 := card_union_le G NS
    rw [card_I] at h1
    have : x ≤ G.card + NS.card + B1.card := by omega
    exact_mod_cast this
  -- window
  set S := Ico ⌊Lx - T1⌋₊ (⌊Lx + T1⌋₊ + 1) with hS
  have hSc := window_card Lx T1 hT1pos (by rw [hT1]; linarith)
  have hmaps : ∀ n ∈ G, n.primeFactors.card ∈ S := by
    intro n hn
    simp only [hG, mem_filter] at hn
    exact window_mem Lx T1 _ hn.2.2
  have hSne : S.Nonempty := by
    rw [hS, nonempty_Ico]
    have : ⌊Lx - T1⌋₊ ≤ ⌊Lx + T1⌋₊ := Nat.floor_mono (by linarith)
    omega
  have hSpos : (0:ℝ) < S.card := by exact_mod_cast hSne.card_pos
  obtain ⟨y, -, hy⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (b := (G.card:ℝ) / S.card)
    hmaps hSne (by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ hSpos.ne'])
  -- fiber inside tally (2^y)
  have hfib : ((G.filter (fun n => n.primeFactors.card = y)).card : ℝ)
      ≤ (OMA.S_mo_342473.tally x (2^y) : ℝ) := by
    have : G.filter (fun n => n.primeFactors.card = y) ⊆
        (Finset.Icc 1 x).filter (fun n => OMA.S_mo_342473.numDivisors n = 2^y) := by
      intro n hn
      rw [Finset.mem_filter, hG, Finset.mem_filter] at hn
      rw [Finset.mem_filter]
      unfold OMA.S_mo_342473.numDivisors
      refine ⟨hn.1.1, ?_⟩
      have hn0 : n ≠ 0 := by have := hn.1.1; rw [I, Finset.mem_Icc] at this; omega
      rw [sqfree_card n hn0 hn.1.2.1, hn.2]
    unfold OMA.S_mo_342473.tally
    exact_mod_cast card_le_card this
  -- tally k bound
  set B2 := (I x).filter (fun n => Lx - N ≤ |w n - Lx|) with hB2
  have hb2 := cheb x (Lx - N) (by linarith)
  have htk : (OMA.S_mo_342473.tally x k : ℝ) ≤ B2.card := by
    have : (Finset.Icc 1 x).filter (fun n => OMA.S_mo_342473.numDivisors n = k) ⊆ B2 := by
      intro n hn
      rw [Finset.mem_filter] at hn
      unfold OMA.S_mo_342473.numDivisors at hn
      rw [hB2, Finset.mem_filter]
      refine ⟨hn.1, ?_⟩
      have hn0 : n ≠ 0 := by have := hn.1; rw [Finset.mem_Icc] at this; omega
      have h1 := two_pow_le n hn0
      have h2 : n.primeFactors.card < N := by
        have := @Nat.lt_two_pow_self n.primeFactors.card
        omega
      have h3 : w n < N := by rw [w]; exact_mod_cast h2
      rw [abs_sub_comm, le_abs]; left; linarith
    unfold OMA.S_mo_342473.tally
    exact_mod_cast card_le_card this
  have hmf := hk.2 (2^y)
  have hle : (OMA.S_mo_342473.tally x (2^y) : ℝ) ≤ OMA.S_mo_342473.tally x k := by
    exact_mod_cast le_of_not_gt hmf
  -- arithmetic
  have Lpos : 0 < Lx := by linarith
  have eB1 : (B1.card:ℝ) * Lx ≤ 5 * 10^6 * x := by
    have h0 : (B1.card:ℝ) * T1^2 ≤ 5 * x * Lx := hb1.trans hV
    have e1 : (B1.card:ℝ) * Lx * Lx = 10^6 * ((B1.card:ℝ) * T1^2) := by rw [hT1]; ring
    have : (B1.card:ℝ) * Lx * Lx ≤ 5 * 10^6 * x * Lx := by rw [e1]; linarith
    exact le_of_mul_le_mul_right this Lpos
  have eB1' : (B1.card:ℝ) ≤ x / 20 := by
    have h0 : (0:ℝ) ≤ B1.card := by positivity
    have : (B1.card:ℝ) * 10^8 ≤ B1.card * Lx := mul_le_mul_of_nonneg_left hL1.le h0
    linarith
  have eG : (x:ℝ) / 5 ≤ G.card := by linarith
  set F := ((G.filter (fun n => n.primeFactors.card = y)).card : ℝ) with hFdef
  have eF : (G.card:ℝ) ≤ S.card * F := by
    have := hy
    rw [div_le_iff₀ hSpos] at this
    linarith
  have eS : (S.card:ℝ) ≤ Lx / 400 := by rw [hT1] at hSc; linarith
  have hF0 : 0 ≤ F := by positivity
  have eF2 : (x:ℝ) / 5 ≤ Lx / 400 * F := by
    have := mul_le_mul_of_nonneg_right eS hF0
    linarith
  set t := (OMA.S_mo_342473.tally x k : ℝ) with htdef
  have ht0 : 0 ≤ t := by positivity
  have hB2c : (B2.card:ℝ) * (Lx - N)^2 ≤ 5 * x * Lx := hb2.trans hV
  have hLN : 3 * Lx / 4 ≤ Lx - N := by linarith
  have et : t * (9 * Lx^2 / 16) ≤ 5 * x * Lx := by
    have h1 : (9 * Lx^2/16) ≤ (Lx - N)^2 := by
      have := pow_le_pow_left₀ (by linarith) hLN 2
      have e : (3 * Lx / 4)^2 = 9 * Lx^2/16 := by ring
      linarith
    have h2 : t * (Lx - N)^2 ≤ (B2.card:ℝ) * (Lx - N)^2 :=
      mul_le_mul_of_nonneg_right htk (sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h1 ht0
    linarith
  have et2 : t * Lx * 9 ≤ 80 * x := by
    have e : t * Lx * 9 * Lx = 16 * (t * (9 * Lx^2 / 16)) := by ring
    have : t * Lx * 9 * Lx ≤ 80 * x * Lx := by rw [e]; linarith
    exact le_of_mul_le_mul_right this Lpos
  have hFt : F ≤ t := hfib.trans hle
  have h5 := mul_le_mul_of_nonneg_left hFt Lpos.le
  have e6 : Lx / 400 * F = (Lx * F) / 400 := by ring
  rw [e6] at eF2
  linarith

end MF

theorem OMA.solution : type_of% @OMA.S_mo_342473.main := fun N => MF.main_thm N
