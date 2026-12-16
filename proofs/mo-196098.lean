import OMAStatements.S_mo_196098
import Mathlib
open OMA.S_mo_196098

noncomputable def inner' {k : Type} [Field k] {n : ℕ} (I : Equations k n) (x : Mat n (LaurentSeries k))
    (L : Type) [Field L] (φ : k →+* L) (T : Set L → ℕ∞) : WithBot ℕ∞ :=
  letI := φ.toAlgebra
  let y := x.map (fun a => HahnSeries.map a (algebraMap k L))
  ⨆ (g : Mat n (LaurentSeries L)) (_ : points I g) (_ : integral (g⁻¹ * y * g)),
      ⨅ (h : Mat n (LaurentSeries L)) (_ : points I h) (_ : integral h),
        ((T {a : L | ∃ i j m, ((g * h) i j).coeff m = a}) : WithBot ℕ∞)

theorem unfold_fd {k : Type} [Field k] {n : ℕ} (I : Equations k n) (x : Mat n (LaurentSeries k))
    (K : Type) [Field K] [Algebra k K] :
    fiberDim I x K = ⨆ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L),
      inner' I x L ((algebraMap K L).comp (algebraMap k K))
        (fun S => Cardinal.toENat (Algebra.trdeg K (Algebra.adjoin K S))) := rfl

theorem key {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [Algebra.IsAlgebraic k K] (S : Set L) :
    Algebra.trdeg K (Algebra.adjoin K S) = Algebra.trdeg k (Algebra.adjoin k S) := by
  set A := Algebra.adjoin K S
  set B := Algebra.adjoin k S
  have h1 : Algebra.trdeg k K + Algebra.trdeg K A = Algebra.trdeg k A := trdeg_add_eq k K
  rw [trdeg_eq_zero, zero_add] at h1
  rw [h1]
  have hle : B ≤ A.restrictScalars k :=
    Algebra.adjoin_le (fun s hs => (Algebra.subset_adjoin hs : s ∈ A))
  let f : B →ₐ[k] A := Subalgebra.inclusion hle
  have hf : Function.Injective f := Subalgebra.inclusion_injective hle
  let _ : Algebra B A := f.toRingHom.toAlgebra
  have _ : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
  have _ : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hf
  have _ : Algebra.IsIntegral B A := by
    constructor
    rintro ⟨a, ha⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      have : (⟨x, Algebra.subset_adjoin hx⟩ : A) = algebraMap B A ⟨x, Algebra.subset_adjoin hx⟩ := rfl
      rw [this]; exact isIntegral_algebraMap
    | algebraMap c =>
      have hc : IsIntegral k c := Algebra.IsIntegral.isIntegral c
      have h2 : IsIntegral k (algebraMap K A c) := hc.map (IsScalarTower.toAlgHom k K A)
      exact h2.tower_top
    | add x y hx hy ihx ihy => exact ihx.add ihy
    | mul x y hx hy ihx ihy => exact ihx.mul ihy
  have h2 := trdeg_add_eq k B (A := A)
  rw [trdeg_eq_zero (R := B), add_zero] at h2
  exact h2.symm

theorem OMA.solution : type_of% @OMA.S_mo_196098.main := by
  intro k _ _ n I _ x _ K _ _ _
  have : Algebra.IsAlgebraic k K := inferInstance
  rw [unfold_fd, unfold_fd]
  apply le_antisymm
  · refine iSup_le fun L => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_
    let iA : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq (fun r => rfl)
    refine le_trans (le_of_eq ?_) (le_iSup_of_le L (le_iSup_of_le ‹_› (le_iSup_of_le iA
      (le_iSup_of_le ‹_› le_rfl))))
    have hT : (fun S : Set L => Cardinal.toENat (Algebra.trdeg K (Algebra.adjoin K S))) =
        (fun S => Cardinal.toENat (Algebra.trdeg k (Algebra.adjoin k S))) := by
      funext S; rw [key (k := k)]
    rw [hT, Algebra.algebraMap_self, RingHom.comp_id]
    rfl
  · refine iSup_le fun L => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_
    let ψ : K →ₐ[k] L := IsAlgClosed.lift
    let iA : Algebra K L := ψ.toRingHom.toAlgebra
    have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq (fun r => (ψ.commutes r).symm)
    refine le_trans (le_of_eq ?_) (le_iSup_of_le L (le_iSup_of_le ‹_› (le_iSup_of_le iA
      (le_iSup_of_le ‹_› le_rfl))))
    have hT : (fun S : Set L => Cardinal.toENat (Algebra.trdeg K (Algebra.adjoin K S))) =
        (fun S => Cardinal.toENat (Algebra.trdeg k (Algebra.adjoin k S))) := by
      funext S; rw [key (k := k)]
    rw [hT, Algebra.algebraMap_self, RingHom.comp_id, ← IsScalarTower.algebraMap_eq]
