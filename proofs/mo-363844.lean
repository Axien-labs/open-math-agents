import OMAStatements.S_mo_363844
import Mathlib

open OMA.S_mo_363844

lemma OMA.cycPow_val (A : E1Algebra) {n : Nat} (x : CycBar A n) :
    ∀ k, k ≤ n + 1 → ∀ j : Fin (n+1), cyclicPow A k x j =
      if h : k ≤ j.val then x ⟨j.val - k, by omega⟩ else x ⟨j.val + (n + 1) - k, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _ j; simp [cyclicPow]
  | succ k ih =>
    intro hk j
    show cyclicOp A (cyclicPow A k x) j = _
    unfold cyclicOp
    by_cases hj : j.val = 0
    · simp only [hj, if_true]
      rw [ih (by omega)]
      split_ifs with h1 h2 <;> (try simp only at h1) <;> first | omega | (congr 1; ext; simp only; omega)
    · simp only [hj, if_false]
      rw [ih (by omega)]
      split_ifs with h1 h2 <;> (try simp only at h1) <;> first | omega | (congr 1; ext; simp only; omega)

theorem OMA.solution : type_of% @OMA.S_mo_363844.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B n
    refine ⟨fun x => rfl, fun p => rfl, ?_, ?_, ?_, ?_⟩
    · intro i x
      refine Prod.ext ?_ ?_ <;> funext j <;> simp only [cycPhi, face] <;> (repeat' split) <;> rfl
    · intro i x
      refine Prod.ext ?_ ?_ <;> funext j <;> simp only [cycPhi, degen] <;> (repeat' split) <;> rfl
    · intro x
      refine Prod.ext ?_ ?_ <;> funext j <;> simp only [cycPhi, cyclicOp] <;> (repeat' split) <;> rfl
    · intro x
      funext j
      rw [OMA.cycPow_val A x (n+1) le_rfl j]
      have := j.isLt
      rw [dif_neg (by omega)]
      congr 1; ext; simp
  · intro A B
    have hA : ∀ (b : B.Carrier) (a a' : A.Carrier), HH0Rel A a a' →
        Quot.mk (HH0Rel (tensorAlg A B)) (a, b) = Quot.mk (HH0Rel (tensorAlg A B)) (a', b) := by
      rintro b a a' ⟨u, v, rfl, rfl⟩
      apply Quot.sound
      refine ⟨(u, b), (v, B.one), ?_, ?_⟩
      · show _ = (_, _); rw [B.mul_one]
      · show _ = (_, _); rw [B.one_mul]
    have hB : ∀ (a : A.Carrier) (b b' : B.Carrier), HH0Rel B b b' →
        Quot.mk (HH0Rel (tensorAlg A B)) (a, b) = Quot.mk (HH0Rel (tensorAlg A B)) (a, b') := by
      rintro a b b' ⟨u, v, rfl, rfl⟩
      apply Quot.sound
      refine ⟨(a, u), (A.one, v), ?_, ?_⟩
      · show _ = (_, _); rw [A.mul_one]
      · show _ = (_, _); rw [A.one_mul]
    let f : HH0 (tensorAlg A B) → HH0 A × HH0 B :=
      Quot.lift (fun p => (Quot.mk (HH0Rel A) p.1, Quot.mk (HH0Rel B) p.2)) (by
        rintro _ _ ⟨u, v, rfl, rfl⟩
        exact Prod.ext (Quot.sound ⟨u.1, v.1, rfl, rfl⟩) (Quot.sound ⟨u.2, v.2, rfl, rfl⟩))
    let g : HH0 A × HH0 B → HH0 (tensorAlg A B) := fun q =>
      Quot.lift (fun a => Quot.lift (fun b => Quot.mk (HH0Rel (tensorAlg A B)) (a, b))
        (fun b b' h => hB a b b' h) q.2)
        (fun a a' h => by
          induction q.2 using Quot.ind with
          | mk b => exact hA b a a' h) q.1
    refine ⟨f, ⟨g, ?_, ?_⟩, fun a b => rfl⟩
    · intro x
      induction x using Quot.ind with
      | mk p => rfl
    · rintro ⟨qa, qb⟩
      induction qa using Quot.ind
      induction qb using Quot.ind
      rfl
  · refine ⟨⟨Bool → Bool, id, fun f g => f ∘ g, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩, ?_⟩
    refine ⟨fun _ => true, not, fun h => ?_⟩
    have := congrFun h true
    simp at this
