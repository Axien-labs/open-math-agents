import OMAStatements.S_mo_345913
import Mathlib

-- Credit: @isaiahadams7

open Filter

namespace OMA.Aux

def Room (g u : ℕ → ℕ) : Prop := ∀ k, ∀ᶠ n in atTop, k ≤ g n - u n

lemma diag (g : ℕ → ℕ) (u : ℕ → ℕ → ℕ) (hu : ∀ i, Room g (u i)) :
    ∃ h : ℕ → ℕ, (∀ n, h n ≤ g n) ∧ (∀ i, ∀ᶠ n in atTop, u i n < h n) ∧ Room g h := by
  have hN : ∀ k, ∃ N, ∀ n ≥ N, ∀ i ≤ k, k + 1 ≤ g n - u i n := by
    intro k
    have : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), k+1 ≤ g n - u i n :=
      (Filter.eventually_all_finset _).2 (fun i _ => hu i (k+1))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 this
    exact ⟨N, fun n hn i hi => hN n hn i (Finset.mem_range.2 (by omega))⟩
  choose N hN using hN
  classical
  obtain ⟨K, hK0⟩ : ∃ K : ℕ → ℕ, ∀ n, K n = Nat.findGreatest (fun k => ∀ j ≤ k, N j ≤ n) n :=
    ⟨_, fun _ => rfl⟩
  have hK : ∀ m, ∀ n ≥ m, (∀ j ≤ m, N j ≤ n) → m ≤ K n := fun m n hmn hP => by
    rw [hK0]; exact Nat.le_findGreatest hmn hP
  have hKev : ∀ m, ∀ᶠ n in atTop, m ≤ K n := by
    intro m
    filter_upwards [eventually_ge_atTop (m + ∑ j ∈ Finset.range (m+1), N j)] with n hn
    apply hK m n (by omega)
    intro j hj
    have := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj) : j ∈ Finset.range (m+1))
    omega
  obtain ⟨S, hS0⟩ : ∃ S : ℕ → ℕ, ∀ n, S n = (Finset.range (K n + 1)).sup (fun i => u i n + 1) :=
    ⟨_, fun _ => rfl⟩
  have hS : ∀ n, 1 ≤ K n → S n + K n ≤ g n := by
    intro n hn
    have hP : ∀ j ≤ K n, N j ≤ n := Nat.findGreatest_of_ne_zero (hK0 n).symm (by omega)
    have h1 := hN (K n) n (hP _ le_rfl)
    have : S n ≤ g n - K n := by
      rw [hS0]
      exact Finset.sup_le (fun i hi => by
        have := h1 i (by simp at hi; omega)
        omega)
    have h2 := h1 0 (Nat.zero_le _)
    omega
  have hSi : ∀ n i, i ≤ K n → u i n + 1 ≤ S n := fun n i hi => by
    rw [hS0]
    exact Finset.le_sup (f := fun i => u i n + 1) (Finset.mem_range.2 (by omega))
  refine ⟨fun n => min (g n) (S n), fun n => min_le_left _ _, ?_, ?_⟩
  · intro i
    filter_upwards [hKev (max i 1)] with n hn
    have := hS n (by omega)
    have := hSi n i (by omega)
    omega
  · intro k
    filter_upwards [hKev (max k 1)] with n hn
    have := hS n (by omega)
    omega

lemma diag' (g : ℕ → ℕ) (u : ℕ → ℕ → ℕ) :
    ∃ h : ℕ → ℕ, (∀ n, h n ≤ g n) ∧
      ((∀ i, Room g (u i)) → (∀ i, ∀ᶠ n in atTop, u i n < h n) ∧ Room g h) := by
  by_cases hu : ∀ i, Room g (u i)
  · obtain ⟨h, h1, h2, h3⟩ := diag g u hu
    exact ⟨h, h1, fun _ => ⟨h2, h3⟩⟩
  · exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun h => absurd h hu⟩

end OMA.Aux

open OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_345913.main := by
  intro I _ _ e he L hL g
  constructor
  · rintro ⟨F, hF, hFg⟩ k
    have : ∀ k, ∀ᶠ n in atTop, k ≤ F (e k) n := by
      intro k
      induction k with
      | zero => exact Filter.Eventually.of_forall (fun _ => Nat.zero_le _)
      | succ k ih =>
        filter_upwards [ih, hF (e k) (e (k+1)) (he (Nat.lt_succ_self k))] with n h1 h2
        omega
    filter_upwards [this k] with n hn
    exact hn.trans (hFg _ _)
  · intro hg
    choose step hstep using fun u : ℕ → ℕ → ℕ => diag' g u
    obtain ⟨F, hFeq⟩ : ∃ F : I → ℕ → ℕ,
        ∀ b, F b = step (fun i => if L b i < b then F (L b i) else 0) := by
      refine ⟨WellFounded.fix (wellFounded_lt (α := I))
        (fun b rec => step (fun i => if h : L b i < b then rec (L b i) h else 0)), fun b => ?_⟩
      rw [WellFounded.fix_eq]
      simp only [dite_eq_ite]
    have key : ∀ b, Room g (F b) ∧ ∀ a < b, ∀ᶠ n in atTop, F a n < F b n := by
      intro b
      induction b using WellFoundedLT.induction with
      | _ b ih =>
      have hroom : ∀ i, Room g (if L b i < b then F (L b i) else 0) := by
        intro i
        split_ifs with h
        · exact (ih _ h).1
        · intro k
          filter_upwards [hg k] with n hn
          simpa using hn
      obtain ⟨h1, h2⟩ := (hstep _).2 hroom
      rw [hFeq b]
      refine ⟨h2, fun a hab => ?_⟩
      obtain ⟨i, hai, hib⟩ := hL b a hab
      have := h1 i
      simp only [if_pos hib] at this
      rcases hai.lt_or_eq with hlt | heq
      · filter_upwards [(ih _ hib).2 a hlt, this] with n hn1 hn2
        exact hn1.trans hn2
      · rw [heq]; exact this
    refine ⟨F, fun a b hab => (key b).2 a hab, fun a n => ?_⟩
    rw [hFeq a]
    exact (hstep _).1 n
