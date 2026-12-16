import OMAStatements.S_mo_370354
import Mathlib
open OMA.S_mo_370354

namespace OMAH
lemma deriv_formula {r : ℕ} (d idx : Fin r → ℤ) (I : MvPolynomial (Fin r) ℤ → ℤ)
    (h : isDynkinDerivation d idx I) (p : MvPolynomial (Fin r) ℤ) :
    I p = ∑ i, idx i * MvPolynomial.eval d (MvPolynomial.pderiv i p) := by
  obtain ⟨hadd, hmul, hX⟩ := h
  let F : MvPolynomial (Fin r) ℤ →+ ℤ := AddMonoidHom.mk' I hadd
  have h1 : I 1 = 0 := by
    have := hmul 1 1
    simp at this
    linarith
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : I (MvPolynomial.C a) = a * I 1 := by
      have : (MvPolynomial.C a : MvPolynomial (Fin r) ℤ) = a • (1 : MvPolynomial (Fin r) ℤ) := by
        rw [zsmul_eq_mul]; simp
      rw [this]
      have := map_zsmul F a (1 : MvPolynomial (Fin r) ℤ)
      simpa [F] using this
    rw [this, h1]; simp
  | add p q hp hq =>
    rw [hadd, hp, hq, ← Finset.sum_add_distrib]
    congr 1; ext i; simp [mul_add]
  | mul_X p i hp =>
    rw [hmul, hp, hX]
    simp only [map_mul, MvPolynomial.pderiv_X, MvPolynomial.eval_X, Derivation.leibniz, smul_eq_mul,
      map_add]
    simp [Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf

lemma part2a : ∀ {r : ℕ} (d idx : Fin r → ℤ) (I : MvPolynomial (Fin r) ℤ → ℤ) (g : ℤ),
        isDynkinDerivation d idx I → (∀ i : Fin r, g ∣ idx i) →
        ∀ p : MvPolynomial (Fin r) ℤ, g ∣ I p := by
  intro r d idx I g h hg p
  rw [deriv_formula d idx I h p]
  exact Finset.dvd_sum fun i _ => (hg i).mul_right _

lemma part2b : ∀ (I : MvPolynomial (Fin 6) ℤ → ℤ),
        isDynkinDerivation ![27, 78, 351, 2925, 351, 27] ![6, 24, 150, 1800, 150, 6] I →
        ∀ p : MvPolynomial (Fin 6) ℤ, dualE6 p = p → (12 : ℤ) ∣ I p := by
  intro I h p hp
  rw [deriv_formula _ _ I h p]
  have hinj : Function.Injective (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) := by decide
  have key : ∀ i : Fin 6, MvPolynomial.eval ![27, 78, 351, 2925, 351, 27]
      (MvPolynomial.pderiv ((![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) i) p) =
      MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv i p) := by
    intro i
    have : p = MvPolynomial.rename (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) p := hp.symm
    conv_lhs => rw [this]
    rw [MvPolynomial.pderiv_rename hinj, MvPolynomial.eval_rename]
    have e : ((![27, 78, 351, 2925, 351, 27] : Fin 6 → ℤ) ∘ (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6)) = ![27, 78, 351, 2925, 351, 27] := by
      funext j; fin_cases j <;> rfl
    rw [e]
  have k0 := key 0
  have k2 := key 2
  simp only [Fin.sum_univ_six]
  simp at k0 k2 ⊢
  rw [k0, k2]
  omega

lemma dotVec_eq {m : ℕ} (u v : Fin m → ℚ) : dotVec u v = ∑ t, u t * v t := by
  rw [dotVec, Fin.sum_univ_def]

lemma lsum_eq {r : ℕ} (f : Fin r → ℚ) : ((List.finRange r).map f).sum = ∑ i, f i := by
  rw [Fin.sum_univ_def]

lemma prod_mono {β : Type*} (l : List β) (f g : β → ℚ) (h0 : ∀ a ∈ l, 0 ≤ f a)
    (h1 : ∀ a ∈ l, f a ≤ g a) : (l.map f).prod ≤ (l.map g).prod ∧ 0 ≤ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha0 := h0 a (by simp)
    have ha1 := h1 a (by simp)
    obtain ⟨i1, i2⟩ := ih (fun b hb => h0 b (by simp [hb])) (fun b hb => h1 b (by simp [hb]))
    exact ⟨mul_le_mul ha1 i1 i2 (ha0.trans ha1), mul_nonneg ha0 i2⟩

lemma lin {r m : ℕ} (omegas : Fin r → Fin m → ℚ) (ρ : Fin m → ℚ) (k : Fin r → ℕ) (α : Fin m → ℚ) :
      dotVec (fun t => (∑ i, (k i : ℚ) * omegas i t) + ρ t) α =
        dotVec ρ α + ∑ i, (k i : ℚ) * dotVec (omegas i) α := by
  simp only [dotVec_eq, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [add_comm, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  ring

lemma quad {r m : ℕ} (omegas : Fin r → Fin m → ℚ) (k : Fin r → ℕ) :
      dotVec (fun t => ∑ i, (k i : ℚ) * omegas i t)
          (fun t => (∑ i, (k i : ℚ) * omegas i t) + 2 * ∑ i, omegas i t) =
        ∑ i, ∑ j, (k i : ℚ) * k j * dotVec (omegas i) (omegas j) +
          2 * ∑ i, ∑ j, (k i : ℚ) * dotVec (omegas i) (omegas j) := by
  simp only [dotVec_eq, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  · conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun t _ => ?_
    ring

lemma mono {r m : ℕ} (posRoots : List (Fin m → ℚ)) (omegas : Fin r → Fin m → ℚ) (dimG : ℚ)
    (hdim : 0 < dimG)
    (hρ : ∀ α ∈ posRoots, 0 < dotVec (fun t => ((List.finRange r).map fun i => omegas i t).sum) α)
    (hc : ∀ α ∈ posRoots, ∀ i, 0 ≤ dotVec (omegas i) α)
    (hG : ∀ i j, 0 ≤ dotVec (omegas i) (omegas j))
    (n n' : Fin r → ℕ) (hn : ∀ i, n i ≤ n' i) :
    dynkinIdxSU posRoots omegas dimG n ≤ dynkinIdxSU posRoots omegas dimG n' := by
  simp only [dynkinIdxSU, weylDim, lsum_eq] at *
  set ρ : Fin m → ℚ := fun t => ∑ i, omegas i t with hρdef
  have lin : ∀ (k : Fin r → ℕ) (α : Fin m → ℚ),
      dotVec (fun t => (∑ i, (k i : ℚ) * omegas i t) + ρ t) α =
        dotVec ρ α + ∑ i, (k i : ℚ) * dotVec (omegas i) α := fun k α => OMAH.lin omegas ρ k α
  have quad : ∀ (k : Fin r → ℕ),
      dotVec (fun t => ∑ i, (k i : ℚ) * omegas i t) (fun t => (∑ i, (k i : ℚ) * omegas i t) + 2 * ρ t) =
        ∑ i, ∑ j, (k i : ℚ) * k j * dotVec (omegas i) (omegas j) +
          2 * ∑ i, ∑ j, (k i : ℚ) * dotVec (omegas i) (omegas j) := fun k => OMAH.quad omegas k
  have hnq : ∀ i, (n i : ℚ) ≤ n' i := fun i => by exact_mod_cast hn i
  have hfac : ∀ α ∈ posRoots,
      0 ≤ dotVec (fun t => (∑ i, (n i : ℚ) * omegas i t) + ρ t) α / dotVec ρ α ∧
      dotVec (fun t => (∑ i, (n i : ℚ) * omegas i t) + ρ t) α / dotVec ρ α ≤
        dotVec (fun t => (∑ i, (n' i : ℚ) * omegas i t) + ρ t) α / dotVec ρ α := by
    intro α hα
    rw [lin, lin]
    have h1 := hρ α hα
    have h2 : ∑ i, (n i : ℚ) * dotVec (omegas i) α ≤ ∑ i, (n' i : ℚ) * dotVec (omegas i) α :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hnq i) (hc α hα i)
    have h3 : 0 ≤ ∑ i, (n i : ℚ) * dotVec (omegas i) α :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hc α hα i)
    constructor
    · apply div_nonneg <;> linarith
    · apply div_le_div_of_nonneg_right _ h1.le; linarith
  obtain ⟨P1, P2⟩ := prod_mono posRoots _ _ (fun a ha => (hfac a ha).1) (fun a ha => (hfac a ha).2)
  rw [quad, quad]
  have Q1 : ∑ i, ∑ j, (n i : ℚ) * n j * dotVec (omegas i) (omegas j) ≤
      ∑ i, ∑ j, (n' i : ℚ) * n' j * dotVec (omegas i) (omegas j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul (hnq i) (hnq j) (by positivity) (by positivity)) (hG i j)
  have Q2 : ∑ i, ∑ j, (n i : ℚ) * dotVec (omegas i) (omegas j) ≤
      ∑ i, ∑ j, (n' i : ℚ) * dotVec (omegas i) (omegas j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hnq i) (hG i j)
  have Q0 : 0 ≤ ∑ i, ∑ j, (n i : ℚ) * n j * dotVec (omegas i) (omegas j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (hG i j)
  have Q0' : 0 ≤ ∑ i, ∑ j, (n i : ℚ) * dotVec (omegas i) (omegas j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (hG i j)
  apply mul_le_mul _ (by linarith) (by linarith) (div_nonneg (P2.trans P1) hdim.le)
  exact div_le_div_of_nonneg_right P1 hdim.le

set_option maxRecDepth 100000 in
theorem part1 : ((f4PosRoots.length = 24 ∧ e6PosRoots.length = 36 ∧
        e7PosRoots.length = 63 ∧ e8PosRoots.length = 120) ∧
      (∀ i j : Fin 4, dotVec (f4Omegas i) (fun t => 2 * f4Simple j t / dotVec (f4Simple j) (f4Simple j)) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 6, dotVec (e6Omegas i) (e6Simple j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 7, dotVec (e7Omegas i) (e7Simple j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 8, dotVec (e8Omegas i) (e8Simple j) = if i = j then 1 else 0) ∧
      (∀ i : Fin 4, dynkinIdxSU f4PosRoots f4Omegas 52 (fundWt i) = (![18, 882, 126, 6] : Fin 4 → ℚ) i) ∧
      (∀ i : Fin 6, dynkinIdxSU e6PosRoots e6Omegas 78 (fundWt i) = (![6, 24, 150, 1800, 150, 6] : Fin 6 → ℚ) i) ∧
      (∀ i : Fin 7, dynkinIdxSU e7PosRoots e7Omegas 133 (fundWt i) = (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) i) ∧
      dynkinIdxSU e7PosRoots e7Omegas 133 (fun j => if j = 6 then 2 else 0) = 660 ∧
      (∀ i : Fin 8, dynkinIdxSU e8PosRoots e8Omegas 248 (fundWt i) =
        (![1500, 85500, 5292000, 8345660400, 141605100, 1778400, 14700, 60] : Fin 8 → ℚ) i)) := by
  decide +kernel


set_option maxRecDepth 100000 in
theorem e7facts : (∀ α ∈ e7PosRoots, 0 < dotVec (fun t => ((List.finRange 7).map fun i => e7Omegas i t).sum) α) ∧
    (∀ α ∈ e7PosRoots, ∀ i : Fin 7, 0 ≤ dotVec (e7Omegas i) α) ∧
    (∀ i j : Fin 7, 0 ≤ dotVec (e7Omegas i) (e7Omegas j)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem e7zero : dynkinIdxSU e7PosRoots e7Omegas 133 (0 : Fin 7 → ℕ) = 0 := by decide +kernel

abbrev I7 := dynkinIdxSU e7PosRoots e7Omegas 133

lemma e7mono (n n' : Fin 7 → ℕ) (h : ∀ i, n i ≤ n' i) : I7 n ≤ I7 n' :=
  mono e7PosRoots e7Omegas 133 (by norm_num) e7facts.1 e7facts.2.1 e7facts.2.2 n n' h

lemma e7vals : ∀ i : Fin 7, I7 (fundWt i) = (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) i :=
  part1.2.2.2.2.2.2.2.1

lemma e7two : I7 (fun j => if j = 6 then 2 else 0) = 660 := part1.2.2.2.2.2.2.2.2.1

lemma lb (n : Fin 7 → ℕ) (i : Fin 7) (hi : 1 ≤ n i) :
    (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) i ≤ I7 n := by
  rw [← e7vals i]
  apply e7mono
  intro j
  unfold fundWt
  split_ifs with h
  · subst h; exact hi
  · exact Nat.zero_le _

lemma part3a : ∀ n : Fin 7 → ℕ, n ≠ 0 → 12 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n := by
  intro n hn
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (funext h)
  have := lb n i (by omega)
  have h12 : (12 : ℚ) ≤ (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) i := by
    fin_cases i <;> norm_num
  exact h12.trans this

lemma part3b : ∀ n : Fin 7 → ℕ, n ≠ 0 → (n 1 + n 4 + n 6) % 2 = 0 →
        36 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n := by
  intro n hn hpar
  show 36 ≤ I7 n
  by_cases h0 : 1 ≤ n 0
  · have := lb n 0 h0; simp at this; linarith
  by_cases h1 : 1 ≤ n 1
  · have := lb n 1 h1; simp at this; linarith
  by_cases h2 : 1 ≤ n 2
  · have := lb n 2 h2; simp at this; linarith
  by_cases h3 : 1 ≤ n 3
  · have := lb n 3 h3; simp at this; linarith
  by_cases h4 : 1 ≤ n 4
  · have := lb n 4 h4; simp at this; linarith
  by_cases h5 : 1 ≤ n 5
  · have := lb n 5 h5; simp at this; linarith
  have h6 : 2 ≤ n 6 := by
    by_contra h6
    apply hn
    funext j
    fin_cases j <;> simp <;> omega
  have := e7mono (fun j => if j = 6 then 2 else 0) n (by
    intro j
    split_ifs with h
    · subst h; exact h6
    · exact Nat.zero_le _)
  rw [e7two] at this
  linarith

def P (x : ℚ) : Prop := x = 0 ∨ 12 ≤ x

lemma P_add {x y : ℚ} (hx : P x) (hy : P y) : P (x + y) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left; rw [hx, hy]; ring
  · right; rw [hx]; linarith
  · right; rw [hy]; linarith
  · right; linarith

lemma P_sum (L : List ℚ) (h : ∀ x ∈ L, P x) : P L.sum := by
  induction L with
  | nil => left; simp
  | cons a l ih =>
    rw [List.sum_cons]
    exact P_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

lemma P_I (n : Fin 7 → ℕ) : P (I7 n) := by
  by_cases h : n = 0
  · left; subst h; exact e7zero
  · right; exact part3a n h

lemma P_I2 (n : Fin 7 → ℕ) (hn : (n 1 + n 4 + n 6) % 2 = 0) : P (I7 n / 2) := by
  by_cases h : n = 0
  · left; subst h; rw [show I7 0 = 0 from e7zero]; simp
  · right; have := part3b n h hn; show (12:ℚ) ≤ I7 n / 2; linarith

lemma not6 (k : ℤ) (S : ℚ) (hS : P S) (h : ((6 : ℤ) : ℚ) = (k : ℚ) * S) : False := by
  rcases hS with hS | hS
  · rw [hS] at h; norm_num at h
  · rcases le_or_gt k 0 with hk | hk
    · have : (k : ℚ) ≤ 0 := by exact_mod_cast hk
      have : (k : ℚ) * S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this (by linarith)
      push_cast at h; linarith
    · have : (1 : ℚ) ≤ k := by exact_mod_cast hk
      have : (12 : ℚ) ≤ (k : ℚ) * S := by nlinarith
      push_cast at h; linarith

lemma notClassical6 : ¬ isClassicalE7 6 := by
  rintro (⟨k, L, h⟩ | ⟨k, Lo, Ls, ho, h⟩)
  · refine not6 k _ ?_ h
    apply P_sum
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨n, _, rfl⟩ := hx
    exact P_I n
  · refine not6 k _ ?_ h
    apply P_add
    · apply P_sum
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      exact P_I2 n (ho n hn)
    · apply P_sum
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨n, _, rfl⟩ := hx
      exact P_I n

lemma I7w0 : I7 (fundWt 0) = 36 := by rw [e7vals]; rfl
lemma I7w6 : I7 (fundWt 6) = 12 := by rw [e7vals]; rfl

lemma classical_ab (k : ℤ) (a b : ℕ) : isClassicalE7 (k * (12 * a + 18 * b)) := by
  right
  refine ⟨k, List.replicate b (fundWt 0), List.replicate a (fundWt 6), ?_, ?_⟩
  · intro n hn
    rw [List.eq_of_mem_replicate hn]
    decide
  · simp only [List.map_replicate, List.sum_replicate]
    show _ = (k : ℚ) * (b • (I7 (fundWt 0) / 2) + a • I7 (fundWt 6))
    rw [I7w0, I7w6]
    push_cast
    simp only [nsmul_eq_mul]
    ring

lemma cl12 : isClassicalE7 12 := by
  have := classical_ab 1 1 0
  simpa using this

lemma cl18 : isClassicalE7 18 := by
  have := classical_ab 1 0 1
  simpa using this

lemma vc6 : isVirtuallyClassicalE7 6 := by
  have h1 : (18 : ℤ) ∈ AddSubgroup.closure {x : ℤ | isClassicalE7 x} :=
    AddSubgroup.subset_closure cl18
  have h2 : (12 : ℤ) ∈ AddSubgroup.closure {x : ℤ | isClassicalE7 x} :=
    AddSubgroup.subset_closure cl12
  have := AddSubgroup.sub_mem _ h1 h2
  norm_num at this
  exact this

lemma vcAll : ∀ c : ℤ, (6 : ℤ) ∣ c → isVirtuallyClassicalE7 c := by
  rintro c ⟨q, rfl⟩
  have := AddSubgroup.zsmul_mem _ vc6 q
  unfold isVirtuallyClassicalE7
  rw [smul_eq_mul] at this
  rwa [mul_comm]

lemma clAll : ∀ m : ℤ, 2 ≤ |m| → isClassicalE7 (6 * m) := by
  intro m hm
  set N := m.natAbs with hN
  have hN2 : 2 ≤ N := by
    have : (2 : ℤ) ≤ (N : ℤ) := by rw [hN, Int.natCast_natAbs]; exact hm
    omega
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, N = 2 * a + 3 * b :=
    ⟨(N - 3 * (N % 2)) / 2, N % 2, by omega⟩
  have hm' : m = m.sign * (N : ℤ) := by rw [hN]; exact (Int.sign_mul_natAbs m).symm
  have := classical_ab m.sign a b
  have e : (N : ℤ) = 2 * a + 3 * b := by exact_mod_cast hab
  have e2 : 6 * m = m.sign * (12 * (a : ℤ) + 18 * b) := by
    linear_combination 6 * hm' + 6 * m.sign * e
  rw [e2]; exact this

end OMAH

theorem OMA.solution : type_of% @OMA.S_mo_370354.main := by
  refine ⟨OMAH.part1, ⟨OMAH.part2a, OMAH.part2b⟩, ⟨OMAH.part3a, OMAH.part3b⟩,
    ⟨OMAH.vc6, OMAH.notClassical6⟩, OMAH.vcAll, OMAH.clAll⟩
