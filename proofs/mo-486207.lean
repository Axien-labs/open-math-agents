import OMAStatements.S_mo_486207
import Mathlib

namespace OMA.P486207
open OMA.S_mo_486207
open Fin.NatCast

variable {A : Type} [CommRing A] {r s : ℕ}

lemma mem_H0 (D : Matrix (Fin s) (Fin r) A) (M : Type) [AddCommGroup M] [Module A M]
    (v : Fin r → M) : v ∈ LinearMap.ker (dM D M) ↔ ∀ i, ∑ j : Fin r, D i j • v j = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  rfl

def ev (D : Matrix (Fin s) (Fin r) A) (M : Type) [AddCommGroup M] [Module A M]
    (v : H0 D M) : repMod D →ₗ[A] M :=
  Submodule.liftQ _ (Fintype.linearCombination A v.1) (by
    rintro w ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    have hv := (mem_H0 D M v.1).1 v.2
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [mul_comm (D i _) (y i), mul_smul, ← Finset.smul_sum, hv i, smul_zero])

lemma ev_mk (D : Matrix (Fin s) (Fin r) A) (M : Type) [AddCommGroup M] [Module A M]
    (v : H0 D M) (w : Fin r → A) :
    ev D M v (Submodule.Quotient.mk w) = ∑ j, w j • v.1 j := by
  simp [ev, Fintype.linearCombination_apply]

lemma map_mk (D : Matrix (Fin s) (Fin r) A) {M : Type} [AddCommGroup M] [Module A M]
    (ψ : repMod D →ₗ[A] M) (w : Fin r → A) :
    ψ (Submodule.Quotient.mk w) =
      ∑ j, w j • ψ (Submodule.Quotient.mk (Pi.single j 1)) := by
  have h : ψ (Submodule.Quotient.mk w) = (ψ ∘ₗ Submodule.mkQ _) w := rfl
  rw [h]
  conv_lhs => rw [pi_eq_sum_univ w]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (fun i => if j = i then (1:A) else 0) = Pi.single j 1 by
    ext i; simp [Pi.single_apply, eq_comm]]
  rfl

def coev (D : Matrix (Fin s) (Fin r) A) (M : Type) [AddCommGroup M] [Module A M]
    (ψ : repMod D →ₗ[A] M) : H0 D M :=
  ⟨fun j => ψ (Submodule.Quotient.mk (Pi.single j 1)), by
    rw [mem_H0]
    intro i
    have h : (Submodule.Quotient.mk (Matrix.mulVecLin D.transpose (Pi.single i 1)) : repMod D)
        = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
    rw [← map_zero ψ, ← h, map_mk]
    congr 1
    ext j
    congr 1
    simp [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩

def repEquiv (D : Matrix (Fin s) (Fin r) A) (M : Type) [AddCommGroup M] [Module A M] :
    H0 D M ≃ₗ[A] (repMod D →ₗ[A] M) where
  toFun := ev D M
  map_add' v w := by
    ext x
    simp [ev_mk, smul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    ext x
    simp [ev_mk, Finset.smul_sum, smul_comm a]
  invFun := coev D M
  left_inv v := by
    ext j
    simp [coev, ev_mk, Pi.single_apply]
  right_inv ψ := by
    ext x
    simp [coev, ev_mk]

lemma dualUnit_mk (D : Matrix (Fin s) (Fin r) A) (u : H0 D A) (w : Fin r → A) :
    dualUnit D u (Submodule.Quotient.mk w) = ∑ j, w j * u.1 j := rfl

lemma dualUnit_single (D : Matrix (Fin s) (Fin r) A) (u : H0 D A) (j : Fin r) :
    dualUnit D u (Submodule.Quotient.mk (Pi.single j 1)) = u.1 j := by
  rw [dualUnit_mk]; simp [Pi.single_apply]

lemma pullbackMap_apply (D : Matrix (Fin s) (Fin r) A) (u : H0 D A)
    (M : Type) [AddCommGroup M] [Module A M] (m : M) (j : Fin r) :
    (pullbackMap D u M m).1 j = u.1 j • m := rfl


lemma ev_single (D : Matrix (Fin s) (Fin r) A) (M : Type) [AddCommGroup M] [Module A M]
    (v : H0 D M) (j : Fin r) :
    ev D M v (Submodule.Quotient.mk (Pi.single j 1)) = v.1 j := by
  rw [ev_mk]; simp [Pi.single_apply]

lemma eq_smul (D : Matrix (Fin s) (Fin r) A) (u : H0 D A) {M : Type} [AddCommGroup M]
    [Module A M] (ψ : repMod D →ₗ[A] M) (x : M)
    (hx : ∀ j, ψ (Submodule.Quotient.mk (Pi.single j 1)) = u.1 j • x) (q : repMod D) :
    ψ q = dualUnit D u q • x := by
  induction q using Submodule.Quotient.induction_on with
  | H w =>
    rw [map_mk, dualUnit_mk, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hx, mul_smul]

lemma key (D : Matrix (Fin s) (Fin r) A) (u : H0 D A)
    (hφ : Function.Bijective (dualUnit D u)) (M : Type) [AddCommGroup M] [Module A M] :
    Function.Bijective (pullbackMap D u M) := by
  obtain ⟨t, ht⟩ := hφ.2 1
  have hq : ∀ q : repMod D, q = dualUnit D u q • t := by
    intro q
    apply hφ.1
    rw [map_smul, ht, smul_eq_mul, mul_one]
  have hev : ∀ m : M, ∀ q, ev D M (pullbackMap D u M m) q = dualUnit D u q • m := by
    intro m q
    apply eq_smul
    intro j
    rw [ev_single]; rfl
  refine ⟨fun m₁ m₂ h => ?_, fun v => ⟨ev D M v t, ?_⟩⟩
  · have := hev m₁ t
    rw [h, hev m₂ t, ht, one_smul, one_smul] at this
    exact this.symm
  · apply Subtype.ext
    funext j
    rw [pullbackMap_apply, ← ev_single D M v j, hq (Submodule.Quotient.mk (Pi.single j 1)),
      map_smul, dualUnit_single]

lemma part2 (D : Matrix (Fin s) (Fin r) A) (u : H0 D A)
    (h : ∀ (𝔪 : Ideal A) [𝔪.IsMaximal], Function.Bijective (pullbackMap D u (A ⧸ 𝔪))) :
    Function.Bijective (dualUnit D u) := by
  set φ := dualUnit D u with hφdef
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have h1 : pullbackMap D u (A ⧸ m) 1 = pullbackMap D u (A ⧸ m) 0 := by
      apply Subtype.ext
      funext j
      rw [pullbackMap_apply, pullbackMap_apply, smul_zero, Algebra.smul_def, mul_one]
      rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
      apply hle
      rw [← dualUnit_single D u j]
      exact LinearMap.mem_range_self _ _
    exact one_ne_zero ((h m).1 h1)
  obtain ⟨t, ht⟩ := hsurj 1
  have hspan : Submodule.span A {t} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := (eq_top_or_exists_le_coatom (Submodule.span A {t})).resolve_left hne
    have : IsSimpleModule A (repMod D ⧸ P) := isSimpleModule_iff_isCoatom.mpr hP
    obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp this
    let ψ : repMod D →ₗ[A] A ⧸ m := e.toLinearMap ∘ₗ P.mkQ
    obtain ⟨x, hx⟩ := (h m).2 (coev D (A ⧸ m) ψ)
    have hψ : ∀ q, ψ q = φ q • x := by
      apply eq_smul
      intro j
      have := congrArg (fun v => v.1 j) hx
      simp only [pullbackMap_apply, coev] at this
      exact this.symm
    have hx0 : x = 0 := by
      have h0 : ψ t = 0 := by
        simp only [ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
          LinearEquiv.coe_coe]
        rw [(Submodule.Quotient.mk_eq_zero P).2 (hle (Submodule.mem_span_singleton_self t)),
          map_zero]
      rw [hψ, ht, one_smul] at h0
      exact h0
    obtain ⟨q, hq⟩ : ∃ q, ψ q = 1 := by
      obtain ⟨y, hy⟩ := e.surjective 1
      obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective P y
      exact ⟨q, hy⟩
    rw [hψ, hx0, smul_zero] at hq
    exact zero_ne_one hq
  refine ⟨fun q₁ q₂ hq => ?_, hsurj⟩
  have hq' : ∀ q : repMod D, q = φ q • t := by
    intro q
    have hq : q ∈ Submodule.span A {t} := hspan ▸ Submodule.mem_top
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hq
    rw [map_smul, ht, smul_eq_mul, mul_one]
  rw [hq' q₁, hq' q₂, hq]


lemma dM_neron (k : ℕ) [NeZero k] (M : Type) [AddCommGroup M] [Module A M]
    (v : Fin k → M) (i : Fin k) : dM (neronGonDiff A k) M v i = v i - v (i + 1) := by
  change ∑ j : Fin k, neronGonDiff A k i j • v j = _
  simp [neronGonDiff, sub_smul, Finset.sum_sub_distrib, ite_smul]

lemma neron_const (k : ℕ) [NeZero k] {M : Type} [AddCommGroup M] [Module A M]
    (v : Fin k → M) (hv : ∀ i : Fin k, v i = v (i + 1)) (i : Fin k) : v i = v 0 := by
  have : ∀ n : ℕ, v (n : Fin k) = v 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← hv, ih]
  rw [← this i.val, Fin.cast_val_eq_self]

lemma part4a (k : ℕ) [NeZero k] (M : Type) [AddCommGroup M] [Module A M] :
    Function.Bijective (pullbackMap (neronGonDiff A k) (neronGonUnit A k) M) := by
  refine ⟨fun m₁ m₂ h => ?_, fun v => ⟨v.1 0, ?_⟩⟩
  · have := congrArg (fun v => v.1 0) h
    simpa [pullbackMap_apply, neronGonUnit] using this
  · apply Subtype.ext
    funext j
    rw [pullbackMap_apply]
    have hv : ∀ i : Fin k, v.1 i = v.1 (i + 1) := by
      intro i
      have := congrFun (LinearMap.mem_ker.mp v.2) i
      rw [dM_neron] at this
      exact sub_eq_zero.mp this
    rw [neron_const (A := A) k v.1 hv j]
    simp [neronGonUnit]

lemma part4b (k : ℕ) [NeZero k] (M : Type) [AddCommGroup M] [Module A M] :
    Nonempty (((Fin k → M) ⧸ LinearMap.range (dM (neronGonDiff A k) M)) ≃ₗ[A] M) := by
  let S : (Fin k → M) →ₗ[A] M := ∑ i : Fin k, LinearMap.proj i
  have hS : ∀ v, S v = ∑ i, v i := by intro v; simp [S]
  have hsurj : Function.Surjective S := by
    intro m
    refine ⟨Pi.single 0 m, ?_⟩
    rw [hS]; simp
  have hker : LinearMap.ker S = LinearMap.range (dM (neronGonDiff A k) M) := by
    apply le_antisymm
    · intro w hw
      rw [LinearMap.mem_ker, hS] at hw
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := NeZero.pos k; omega⟩
      refine ⟨fun i => -∑ n ∈ Finset.range i.val, w (n : Fin (k' + 1)), ?_⟩
      funext i
      rw [dM_neron]
      by_cases hi : i = Fin.last k'
      · subst hi
        rw [Fin.last_add_one]
        simp only [Fin.val_zero, Finset.range_zero, Finset.sum_empty, neg_zero, sub_zero,
          Fin.val_last]
        have hw' : ∑ n ∈ Finset.range (k' + 1), w (n : Fin (k' + 1)) = 0 := by
          rw [← Fin.sum_univ_eq_sum_range (fun n => w (n : Fin (k' + 1)))]
          simpa using hw
        rw [Finset.sum_range_succ, Fin.natCast_eq_last] at hw'
        have hw := hw'
        rw [neg_eq_iff_eq_neg, eq_neg_iff_add_eq_zero]
        exact hw
      · have hlt : i.val + 1 < k' + 1 := by
          have := Fin.val_lt_last hi
          omega
        rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hi), Finset.sum_range_succ,
          Fin.cast_val_eq_self]
        abel
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, hS]
      simp only [dM_neron, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      exact (Equiv.sum_comp (Equiv.addRight (1 : Fin k)) v).symm
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (S.quotKerEquivOfSurjective hsurj)⟩

lemma part3b :
     (let D4 : Matrix (Fin 1) (Fin 1) (ZMod 4) := Matrix.of fun _ _ => (2 : ZMod 4)
      (∀ (𝔪 : Ideal (ZMod 4)) [𝔪.IsMaximal],
        Nonempty (H0 D4 (ZMod 4 ⧸ 𝔪) ≃ₗ[ZMod 4] (ZMod 4 ⧸ 𝔪))) ∧
      (∀ u : H0 D4 (ZMod 4), ¬ Function.Bijective (pullbackMap D4 u (ZMod 4)))) := by
  intro D4
  refine ⟨fun 𝔪 h𝔪 => ?_, fun u hu => ?_⟩
  · have h2 : (2 : ZMod 4) ∈ 𝔪 := by
      apply h𝔪.isPrime.mem_of_pow_mem 2
      have : (2 : ZMod 4) ^ 2 = 0 := by decide
      rw [this]; exact 𝔪.zero_mem
    have htop : LinearMap.ker (dM D4 (ZMod 4 ⧸ 𝔪)) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      rw [mem_H0]
      intro i
      simp only [Fin.sum_univ_one, D4, Matrix.of_apply]
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        (Ideal.Quotient.eq_zero_iff_mem).2 h2, zero_mul]
    exact ⟨(LinearEquiv.ofTop _ htop).trans (LinearEquiv.funUnique (Fin 1) (ZMod 4) _)⟩
  · have h0 : (2 : ZMod 4) * u.1 0 = 0 := by
      have := (mem_H0 D4 (ZMod 4) u.1).1 u.2 0
      simpa [D4] using this
    have h1 : pullbackMap D4 u (ZMod 4) 2 = pullbackMap D4 u (ZMod 4) 0 := by
      apply Subtype.ext
      funext j
      rw [pullbackMap_apply, pullbackMap_apply, Subsingleton.elim j 0, smul_eq_mul, smul_zero,
        mul_comm, h0]
    exact absurd (hu.1 h1) (by decide)

end OMA.P486207

open OMA.P486207 in
theorem OMA.solution : type_of% @OMA.S_mo_486207.main := by
  refine ⟨?_, ?_, ⟨?_, part3b⟩, ?_⟩
  · intro A _ r s D M _ _
    exact ⟨⟨repEquiv D M⟩, inferInstance⟩
  · intro A _ r s D u h
    have hφ := part2 D u h
    exact ⟨hφ, fun M _ _ => key D u hφ M, fun B _ _ => key D u hφ B⟩
  · intro A _ r s D u h 𝔪 _
    exact h (A ⧸ 𝔪)
  · intro A _ k _ M _ _
    exact ⟨part4a k M, part4b k M⟩
