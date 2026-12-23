import OMAStatements.S_mo_167710
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_167710.main := by
  refine ⟨?_, ?_⟩
  · intro R A B C _ _ _ _ _ _ _ f g
    refine ⟨Algebra.TensorProduct.lift f g (fun a b => Commute.all _ _), ⟨?_, ?_⟩, ?_⟩
    · ext a; simp
    · ext b; simp
    · rintro h ⟨h1, h2⟩
      refine AlgHom.ext fun x => ?_
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        have e : a ⊗ₜ[R] b = (Algebra.TensorProduct.includeLeft (R := R) (S := R) a) * (Algebra.TensorProduct.includeRight (R := R) b) := by
          simp
        rw [e, map_mul, map_mul]
        have h1' : h (Algebra.TensorProduct.includeLeft (R := R) (S := R) a) = f a :=
          DFunLike.congr_fun h1 a
        have h2' : h (Algebra.TensorProduct.includeRight (R := R) b) = g b :=
          DFunLike.congr_fun h2 b
        rw [h1', h2']
        simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
  · refine ⟨ℤ, Matrix (Fin 2) (Fin 2) ℤ, Matrix (Fin 2) (Fin 2) ℤ, Matrix (Fin 2) (Fin 2) ℤ,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, AlgHom.id _ _, AlgHom.id _ _, ?_⟩
    rintro ⟨h, h1, h2⟩
    have key : ∀ a b : Matrix (Fin 2) (Fin 2) ℤ, a * b = b * a := by
      intro a b
      have e : (Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) (A := Matrix (Fin 2) (Fin 2) ℤ) (B := Matrix (Fin 2) (Fin 2) ℤ)) a
          * (Algebra.TensorProduct.includeRight (R := ℤ) (A := Matrix (Fin 2) (Fin 2) ℤ) (B := Matrix (Fin 2) (Fin 2) ℤ)) b
          = (Algebra.TensorProduct.includeRight (R := ℤ) (A := Matrix (Fin 2) (Fin 2) ℤ) (B := Matrix (Fin 2) (Fin 2) ℤ)) b
            * (Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) (A := Matrix (Fin 2) (Fin 2) ℤ) (B := Matrix (Fin 2) (Fin 2) ℤ)) a := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      have := congrArg h e
      rw [map_mul, map_mul] at this
      have h1' := fun x => DFunLike.congr_fun h1 x
      have h2' := fun x => DFunLike.congr_fun h2 x
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at h1' h2'
      rwa [h1', h2'] at this
    have := key (Matrix.single 0 1 1) (Matrix.single 1 0 1)
    have := congrFun (congrFun this 0) 0
    simp [Matrix.mul_apply] at this
