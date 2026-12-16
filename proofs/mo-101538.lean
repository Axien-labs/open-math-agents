import OMAStatements.S_mo_101538
import Mathlib

namespace OMA.S_mo_101538

lemma finSumInt_eq : ∀ {n : Nat} (f : Fin n → Int), finSumInt f = ∑ i, f i
  | 0, f => by simp [finSumInt]
  | n + 1, f => by
    rw [finSumInt, finSumInt_eq, Fin.sum_univ_castSucc]
    rfl

lemma mm_split {g : Nat} (X Y : Mat (g + g) Int) (i j : Fin (g + g)) :
    matMul X Y i j = (∑ a : Fin g, X i (Fin.castAdd g a) * Y (Fin.castAdd g a) j)
      + ∑ a : Fin g, X i (a.addNat g) * Y (a.addNat g) j := by
  rw [matMul, finSumInt_eq, Fin.sum_univ_add]
  simp [Fin.natAdd_eq_addNat]

section
variable {g : Nat} (H : Mat g Int) (a b : Fin g)

@[simp] lemma R_cc : realInvMat H (Fin.castAdd g a) (Fin.castAdd g b) = if a = b then 1 else 0 := by
  simp [realInvMat, Fin.ext_iff]
@[simp] lemma R_cn : realInvMat H (Fin.castAdd g a) (b.addNat g) = H a b := by
  simp [realInvMat]
@[simp] lemma R_nc : realInvMat H (a.addNat g) (Fin.castAdd g b) = 0 := by
  simp [realInvMat]
@[simp] lemma R_nn : realInvMat H (a.addNat g) (b.addNat g) = if a = b then -1 else 0 := by
  simp [realInvMat, Fin.ext_iff]
@[simp] lemma J_cc : sympJ g (Fin.castAdd g a) (Fin.castAdd g b) = 0 := by
  simp [sympJ]
@[simp] lemma J_cn : sympJ g (Fin.castAdd g a) (b.addNat g) = if a = b then 1 else 0 := by
  simp [sympJ, Fin.ext_iff]
@[simp] lemma J_nc : sympJ g (a.addNat g) (Fin.castAdd g b) = if a = b then -1 else 0 := by
  simp [sympJ, Fin.ext_iff]
@[simp] lemma J_nn : sympJ g (a.addNat g) (b.addNat g) = 0 := by
  simp [sympJ]
@[simp] lemma I_cc : matId (g + g) (Fin.castAdd g a) (Fin.castAdd g b) = if a = b then 1 else 0 := by
  simp [matId]
@[simp] lemma I_cn : matId (g + g) (Fin.castAdd g a) (b.addNat g) = 0 := by
  simp [matId, Fin.ext_iff]; omega
@[simp] lemma I_nc : matId (g + g) (a.addNat g) (Fin.castAdd g b) = 0 := by
  simp [matId, Fin.ext_iff]; omega
@[simp] lemma I_nn : matId (g + g) (a.addNat g) (b.addNat g) = if a = b then 1 else 0 := by
  simp [matId]
end

lemma cases2 {g : Nat} (P : Fin (g + g) → Prop) (h1 : ∀ a : Fin g, P (Fin.castAdd g a))
    (h2 : ∀ a : Fin g, P (a.addNat g)) (i : Fin (g + g)) : P i := by
  refine Fin.addCases (fun a => h1 a) (fun a => ?_) i
  simpa [Fin.natAdd_eq_addNat] using h2 a

lemma cases22 {g : Nat} (P : Fin (g + g) → Fin (g + g) → Prop)
    (h1 : ∀ a b : Fin g, P (Fin.castAdd g a) (Fin.castAdd g b))
    (h2 : ∀ a b : Fin g, P (Fin.castAdd g a) (b.addNat g))
    (h3 : ∀ a b : Fin g, P (a.addNat g) (Fin.castAdd g b))
    (h4 : ∀ a b : Fin g, P (a.addNat g) (b.addNat g)) : ∀ i j, P i j := by
  intro i j
  refine cases2 (fun i => P i j) (fun a => ?_) (fun a => ?_) i
  · exact cases2 (fun j => P _ j) (h1 a) (h2 a) j
  · exact cases2 (fun j => P _ j) (h3 a) (h4 a) j

lemma part1a (g : Nat) (H : Mat g Int) :
    matMul (realInvMat H) (realInvMat H) = matId (g + g) := by
  funext i j
  revert i j
  apply cases22 <;> intro a b <;>
    simp [mm_split, Finset.sum_ite_eq, Finset.sum_ite_eq'] <;>
    by_cases h : a = b <;> simp [h]

lemma triple_cc (g : Nat) (H : Mat g Int) (a b : Fin g) :
    matMul (matMul (matTranspose (realInvMat H)) (sympJ g)) (realInvMat H) (Fin.castAdd g a) (Fin.castAdd g b) = 0 := by
  simp [mm_split, matTranspose, Finset.sum_ite_eq, Finset.sum_ite_eq']
lemma triple_cn (g : Nat) (H : Mat g Int) (a b : Fin g) :
    matMul (matMul (matTranspose (realInvMat H)) (sympJ g)) (realInvMat H) (Fin.castAdd g a) (b.addNat g) = if a = b then -1 else 0 := by
  simp [mm_split, matTranspose, Finset.sum_ite_eq']
  by_cases h : a = b <;> simp [h, eq_comm]
lemma triple_nc (g : Nat) (H : Mat g Int) (a b : Fin g) :
    matMul (matMul (matTranspose (realInvMat H)) (sympJ g)) (realInvMat H) (a.addNat g) (Fin.castAdd g b) = if a = b then 1 else 0 := by
  simp [mm_split, matTranspose, Finset.sum_ite_eq']
  by_cases h : a = b <;> simp [h, eq_comm]
lemma triple_nn (g : Nat) (H : Mat g Int) (a b : Fin g) :
    matMul (matMul (matTranspose (realInvMat H)) (sympJ g)) (realInvMat H) (a.addNat g) (b.addNat g) = H a b - H b a := by
  simp [mm_split, matTranspose, Finset.sum_ite_eq']
  ring


lemma part1b (g : Nat) (H : Mat g Int) :
    matMul (matMul (matTranspose (realInvMat H)) (sympJ g)) (realInvMat H) =
        matNeg (sympJ g) ↔ IsSymmetric H := by
  constructor
  · intro h a b
    have := congrFun (congrFun h (a.addNat g)) (b.addNat g)
    rw [triple_nn] at this
    simp [matNeg] at this
    linarith
  · intro h
    funext i j
    revert i j
    apply cases22 <;> intro a b
    · simp [triple_cc, matNeg]
    · rw [triple_cn]; simp [matNeg]; by_cases h : a = b <;> simp [h]
    · rw [triple_nc]; simp [matNeg]; by_cases h : a = b <;> simp [h]
    · rw [triple_nn, h a b]; simp [matNeg]

lemma of_matMul {n : Nat} (A B : Mat n Int) :
    Matrix.of (matMul A B) = Matrix.of A * Matrix.of B := by
  ext i j
  simp [matMul, finSumInt_eq, Matrix.mul_apply]

lemma of_matT {n : Nat} (A : Mat n Int) : Matrix.of (matTranspose A) = (Matrix.of A).transpose := by
  ext i j; rfl

lemma of_matId (n : Nat) : Matrix.of (matId n) = 1 := by
  ext i j; simp [matId, Matrix.one_apply]

lemma sympAct_apply {g : Nat} (A B H : Mat g Int) (i j : Fin g) :
    sympAct A B H i j = (Matrix.of A * Matrix.of H * (Matrix.of A).transpose) i j + 2 * B i j := by
  have : matMul (matMul A H) (matTranspose A) i j = Matrix.of (matMul (matMul A H) (matTranspose A)) i j := rfl
  simp only [sympAct, matAdd, matScale, this, of_matMul, of_matT]

lemma isEven_iff {n : Nat} (X : Mat n Int) : IsEvenMat X ↔ ∀ i j, (2 : Int) ∣ X i j := by
  simp [IsEvenMat, Dvd.dvd]

lemma even_mul_left {n : Nat} (X Y : Matrix (Fin n) (Fin n) Int) (h : ∀ i j, (2 : Int) ∣ X i j) :
    ∀ i j, (2 : Int) ∣ (Y * X) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (h k j) _

lemma even_mul_right {n : Nat} (X Y : Matrix (Fin n) (Fin n) Int) (h : ∀ i j, (2 : Int) ∣ X i j) :
    ∀ i j, (2 : Int) ∣ (X * Y) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (h i k) _

lemma part3a (g : Nat) (A B H : Mat g Int) (hA : IsGLInt A) :
    IsEvenMat (sympAct A B H) ↔ IsEvenMat H := by
  obtain ⟨Ai, h1, h2⟩ := hA
  rw [isEven_iff, isEven_iff]
  simp only [sympAct_apply]
  have hI : Matrix.of Ai * Matrix.of A = 1 := by
    rw [← of_matMul, h1, of_matId]
  constructor
  · intro h
    have h' : ∀ i j, (2 : Int) ∣ (Matrix.of A * Matrix.of H * (Matrix.of A).transpose) i j := by
      intro i j
      exact (dvd_add_left (dvd_mul_right 2 (B i j))).mp (h i j)
    have e : Matrix.of H = Matrix.of Ai * (Matrix.of A * Matrix.of H * (Matrix.of A).transpose) * (Matrix.of Ai).transpose := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hI, Matrix.one_mul, Matrix.mul_assoc,
        ← Matrix.transpose_mul, hI, Matrix.transpose_one, Matrix.mul_one]
    intro i j
    have := even_mul_right _ ((Matrix.of Ai).transpose) (even_mul_left _ (Matrix.of Ai) h') i j
    rw [← e] at this
    exact this
  · intro h i j
    exact dvd_add (even_mul_right _ _ (even_mul_left (Matrix.of H) _ h) i j) (dvd_mul_right _ _)

lemma part3b (g : Nat) (H : Mat g Int) :
    (∃ B : Mat g Int, IsSymmetric B ∧ sympAct (matId g) B H = matZero g) ↔
      (IsSymmetric H ∧ IsEvenMat H) := by
  have key : ∀ B : Mat g Int, ∀ i j, sympAct (matId g) B H i j = H i j + 2 * B i j := by
    intro B i j
    rw [sympAct_apply, of_matId]; simp
  constructor
  · rintro ⟨B, hB, hz⟩
    have e : ∀ i j, H i j = -2 * B i j := by
      intro i j
      have := congrFun (congrFun hz i) j
      rw [key] at this
      simp [matZero] at this
      linarith
    refine ⟨fun i j => by rw [e, e, hB], fun i j => ⟨-B i j, by rw [e]; ring⟩⟩
  · rintro ⟨hs, he⟩
    choose m hm using he
    refine ⟨fun i j => -m i j, fun i j => ?_, ?_⟩
    · have := hm i j; have := hm j i; rw [hs i j] at *; simp; linarith
    · funext i j; rw [key, hm]; simp [matZero]

lemma zero_even (g : Nat) : IsEvenMat (matZero g) := fun _ _ => ⟨0, rfl⟩

lemma not_zero_of_odd {g : Nat} (H : Mat g Int) (i j : Fin g) (hodd : H i j = 1)
    (A B : Mat g Int) (hA : IsGLInt A) : sympAct A B H ≠ matZero g := by
  intro h
  have := (part3a g A B H hA).mp (h ▸ zero_even g) i j
  rw [hodd] at this
  omega

theorem final_aux : type_of% @OMA.S_mo_101538.main := by
  refine ⟨fun g H => ⟨part1a g H, part1b g H⟩, ?_, ⟨part3a, part3b⟩, ?_⟩
  · intro g k _ h2
    refine ⟨fun H Z => ?_, fun Z => ?_⟩
    · simp only [IsRealPeriodFor]
      push_cast at h2 ⊢
      constructor
      · intro h i j; linear_combination h i j
      · intro h i j; linear_combination h i j
    · simp only [IsRealPeriodFor, IsPurelyImaginary, matZero]
      push_cast at h2 ⊢
      constructor
      · intro h i j
        have : (2 : k) * Z.re i j = 0 := by linear_combination h i j
        exact (mul_eq_zero.mp this).resolve_left h2
      · intro h i j; rw [h i j]; simp
  · refine ⟨⟨fun _ _ => rfl, fun A B hA => not_zero_of_odd _ 0 0 rfl A B hA⟩,
      ⟨fun i j => ?_, fun A B hA => not_zero_of_odd _ 0 1 rfl A B hA⟩⟩
    simp only [nonDividingH2]
    by_cases h : i = j <;> simp [h, eq_comm]

end OMA.S_mo_101538

theorem OMA.solution : type_of% @OMA.S_mo_101538.main := by
  exact OMA.S_mo_101538.final_aux
