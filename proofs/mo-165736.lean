import OMAStatements.S_mo_165736
import Mathlib
open OMA.S_mo_165736

namespace OMAX

def gA (t : ℂ) : Vec ≃ₗ[ℂ] Vec where
  toFun v := ![v 0, v 1 + t * v 0, v 2]
  invFun v := ![v 0, v 1 - t * v 0, v 2]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by funext i; fin_cases i <;> simp <;> ring
  left_inv v := by funext i; fin_cases i <;> simp
  right_inv v := by funext i; fin_cases i <;> simp

def gB (t : ℂ) : Vec ≃ₗ[ℂ] Vec where
  toFun v := ![v 0, v 1, v 2 + t * v 1]
  invFun v := ![v 0, v 1, v 2 - t * v 1]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by funext i; fin_cases i <;> simp <;> ring
  left_inv v := by funext i; fin_cases i <;> simp
  right_inv v := by funext i; fin_cases i <;> simp

lemma gA_apply (t : ℂ) (v : Vec) : gA t v = ![v 0, v 1 + t * v 0, v 2] := rfl
lemma gB_apply (t : ℂ) (v : Vec) : gB t v = ![v 0, v 1, v 2 + t * v 1] := rfl

lemma e0_mem (g : Vec ≃ₗ[ℂ] Vec) (hg : g ![1,0,0] = ![1,0,0]) (d : Fin 4) (hd : 1 ≤ d.val) :
    (![1,0,0] : Vec) ∈ cut g d := by
  refine ⟨![1,0,0], ?_, hg⟩
  intro i hi
  fin_cases i <;> simp_all <;> omega

lemma mem_univ (g : Vec ≃ₗ[ℂ] Vec) (x : Vec) : x ∈ cut g 3 := by
  refine ⟨g.symm x, ?_, by simp⟩
  intro i hi; have := i.isLt; simp at hi; omega

lemma cut0 (g : Vec ≃ₗ[ℂ] Vec) (x : Vec) (hx : x ∈ cut g 0) : x = 0 := by
  obtain ⟨v, hv, rfl⟩ := hx
  have : v = 0 := by funext i; exact hv i (by simp)
  simp [this]

lemma pairing_e0 : pairing ![1,0,0] ![1,0,0] = 1 := by
  simp [pairing, Fin.sum_univ_three]

lemma A_inj (s t : ℂ) (h : cut (gA s) 1 = cut (gA t) 1) : s = t := by
  have hm : (![1, s, 0] : Vec) ∈ cut (gA s) 1 := by
    refine ⟨![1,0,0], ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all
    · funext i; fin_cases i <;> simp [gA_apply]
  rw [h] at hm
  obtain ⟨v, hv, he⟩ := hm
  have h1 := hv 1 (by simp)
  have h2 := hv 2 (by simp)
  have e0 := congrFun he 0
  have e1 := congrFun he 1
  simp [gA_apply] at e0 e1
  rw [e0, h1] at e1; simp at e1; exact e1.symm

lemma B_inj (s t : ℂ) (h : cut (gB s) 2 = cut (gB t) 2) : s = t := by
  have hm : (![0, 1, s] : Vec) ∈ cut (gB s) 2 := by
    refine ⟨![0,1,0], ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all
    · funext i; fin_cases i <;> simp [gB_apply]
  rw [h] at hm
  obtain ⟨v, hv, he⟩ := hm
  have h2 := hv 2 (by simp)
  have e1 := congrFun he 1
  have e2 := congrFun he 2
  simp [gB_apply, h2] at e1 e2
  rw [e1] at e2; simp at e2; exact e2.symm

theorem X : type_of% @OMA.S_mo_165736.main := by
  intro D h0 h3 p q hM hS
  -- p ≠ 0
  have hp0 : p.val ≠ 0 := by
    intro hp
    obtain ⟨⟨F, ⟨g, hg⟩, ha, -⟩⟩ := (hM ![1,0,0] 0).2 (by simp [pairing])
    rw [hg, hp] at ha
    have := cut0 g _ ha
    have := congrFun this 0; simp at this
  have hq3 : q.val ≠ 3 := by
    intro hq
    obtain ⟨⟨F, ⟨g, hg⟩, -, hb⟩⟩ := (hM 0 ![1,0,0]).2 (by simp [pairing])
    have := hb ![1,0,0] (by rw [hg, hq]; exact mem_univ g _)
    rw [pairing_e0] at this; simp at this
  by_cases h1 : (1 : Fin 4) ∈ D
  · -- family A, a = 0, b = e2*
    have hfin := hS 0 ![0,0,1] (by simp [pairing]) (by
      have : (![0,0,1] : Vec) ≠ 0 := fun h => by simpa using congrFun h 2
      simp [orbitCodim, this])
    let f : ℂ → Fiber D p q 0 ![0,0,1] := fun t =>
      ⟨fun k => cut (gA t) k.val, ⟨gA t, fun k => rfl⟩, ⟨0, by simp, by simp⟩, by
        rintro x ⟨v, hv, rfl⟩
        have : v 2 = 0 := hv 2 (by have := q.val.isLt; simp; omega)
        simp [pairing, Fin.sum_univ_three, gA_apply, this]⟩
    have hf : Function.Injective f := by
      intro s t hst
      have := congrArg (fun F : Fiber D p q 0 ![0,0,1] => F.1 ⟨1, h1⟩) hst
      exact A_inj s t this
    have := Infinite.of_injective f hf
    exact not_finite (Fiber D p q 0 ![0,0,1])
  by_cases h2 : (2 : Fin 4) ∈ D
  · have hfin := hS ![1,0,0] 0 (by simp [pairing]) (by
      have : (![1,0,0] : Vec) ≠ 0 := fun h => by simpa using congrFun h 0
      simp [orbitCodim, this])
    have hp1 : 1 ≤ p.val.val := by
      have : p.val ≠ 1 := fun h => h1 (h ▸ p.2)
      have : p.val.val ≠ 0 := fun h => hp0 (Fin.ext h)
      omega
    let f : ℂ → Fiber D p q ![1,0,0] 0 := fun t =>
      ⟨fun k => cut (gB t) k.val, ⟨gB t, fun k => rfl⟩,
        e0_mem _ (by funext i; fin_cases i <;> simp [gB_apply]) _ hp1, by
        intro x _; simp [pairing]⟩
    have hf : Function.Injective f := by
      intro s t hst
      have := congrArg (fun F : Fiber D p q ![1,0,0] 0 => F.1 ⟨2, h2⟩) hst
      exact B_inj s t this
    have := Infinite.of_injective f hf
    exact not_finite (Fiber D p q ![1,0,0] 0)
  · -- D ⊆ {0,3}: p = 3, q = 0
    have hp : p.val = 3 := by
      have := p.2; have : p.val ≠ 1 := fun h => h1 (h ▸ p.2)
      have : p.val ≠ 2 := fun h => h2 (h ▸ p.2)
      revert hp0 this; revert this; generalize p.val = x; intros; fin_cases x <;> simp_all
    have hq : q.val = 0 := by
      have : q.val ≠ 1 := fun h => h1 (h ▸ q.2)
      have : q.val ≠ 2 := fun h => h2 (h ▸ q.2)
      revert hq3 this; revert this; generalize q.val = x; intros; fin_cases x <;> simp_all
    have := (hM ![1,0,0] ![1,0,0]).1
      ⟨⟨fun k => cut (LinearEquiv.refl ℂ Vec) k.val, ⟨_, fun k => rfl⟩,
        by simp only [hp]; exact mem_univ _ _,
        by intro x hx; simp only [hq] at hx; rw [cut0 _ x hx]; simp [pairing]⟩⟩
    rw [pairing_e0] at this; simp at this

end OMAX

theorem OMA.solution : type_of% @OMA.S_mo_165736.main := OMAX.X
