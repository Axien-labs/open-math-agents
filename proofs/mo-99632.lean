import OMAStatements.S_mo_99632
import Mathlib

-- Problem: mo-99632

namespace OMA.S_mo_99632

lemma finSum_eq : ∀ {n : Nat} (f : Fin n → Int), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by
      rw [finSum, finSum_eq, Fin.sum_univ_castSucc]
      rfl

lemma fiber_split {n₁ n₂ : Nat} (φ : Fin n₁ → Fin n₂) (h : Fin n₁ → Int) :
    ∑ P, h P = ∑ Q, ∑ P, (if φ P = Q then h P else 0) := by
  rw [Finset.sum_comm]
  simp

lemma keyK {n₁ n₂ : Nat} (M : FiniteCurveMap n₁ n₂) (D : Fin n₂ → Int) (Q : Fin n₂) :
    ∑ P, (if M.toFun P = Q then (M.ram P : Int) * D (M.toFun P) else 0) = (M.deg : Int) * D Q := by
  have h := M.fiber_deg Q
  rw [finSum_eq] at h
  rw [← h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun P _ => ?_
  split_ifs with hP
  · rw [hP]
  · simp

theorem sol_main : type_of% @main := by
  refine ⟨fun n₁ n₂ M => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro D
    simp only [divDeg, pushDiv, finSum_eq]
    rw [fiber_split M.toFun D]
  · intro P P₀ Q
    simp only [pushDiv, finSum_eq, deltaDiv]
    have : ∀ P' : Fin n₁, (if M.toFun P' = Q then ((if P' = P then (1:Int) else 0) - if P' = P₀ then 1 else 0) else 0)
        = (if P' = P then (if M.toFun P' = Q then 1 else 0) else 0) - (if P' = P₀ then (if M.toFun P' = Q then 1 else 0) else 0) := by
      intro P'; split_ifs <;> simp
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp [eq_comm]
  · intro D
    simp only [divDeg, pullDiv, finSum_eq]
    rw [fiber_split M.toFun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    exact keyK M D Q
  · intro D Q
    simp only [pushDiv, pullDiv, finSum_eq]
    exact keyK M D Q
  · intro D f
    simp only [divPair, pushDiv, finSum_eq]
    rw [fiber_split M.toFun (fun P => D P * f (M.toFun P))]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs with hP
    · rw [hP]
    · simp
  · intro D g
    simp only [divPair, pullDiv, traceFun, finSum_eq]
    rw [fiber_split M.toFun]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs with hP
    · rw [hP]; ring
    · simp
  · intro n σ σInv h1 h2 D i
    simp only [pullDiv, pushDiv, finSum_eq]
    have : ∀ P, (σInv P = i ↔ P = σ i) := by
      intro P; constructor
      · rintro rfl; rw [h2]
      · rintro rfl; rw [h1]
    simp_rw [this]
    simp
  · refine ⟨fun i => if i = 0 then 1 else if i = 1 then -1 else 0, by decide, ?_⟩
    rintro ⟨-, q, hq⟩
    simp [c5Moment, pushDiv, pullDiv, c5Mul2, finSum] at hq
    omega
  · intro v; simp [phiShear, phiDual]; constructor <;> ring
  · intro v; simp [phiShear, phiDual]; constructor <;> ring
  · exact ⟨(1, 0), by simp [phiShear, phiDual]⟩

end OMA.S_mo_99632

theorem OMA.solution : type_of% @OMA.S_mo_99632.main := OMA.S_mo_99632.sol_main
