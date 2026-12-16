import OMAStatements.S_mo_501427
import Mathlib
namespace OMA.S_mo_501427

lemma zVecSum_eq {d : Nat} (k : Nat) (f : Fin k → (Fin d → Int)) :
    zVecSum k f = fun m => ∑ i, f i m := by
  induction k with
  | zero => funext m; simp [zVecSum, zVecZero]
  | succ k ih =>
    funext m
    simp only [zVecSum, zVecAdd]
    rw [ih, Fin.sum_univ_castSucc]
    rfl

lemma linindep_shift {d n : Nat} (v : Fin (n+1) → (Fin d → Int)) (c : Fin n → Int)
    (h : ZLinIndep (n+1) v) :
    ZLinIndep n (fun i => zVecAdd (v i.succ) (zVecSmul (c i) (v 0))) := by
  intro c' hc i
  rw [zVecSum_eq] at hc
  have key := h (Fin.cons (∑ i, c' i * c i) c') (by
    rw [zVecSum_eq]
    funext m
    have := congrFun hc m
    simp only [zVecAdd, zVecSmul, zVecZero] at this ⊢
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    simp only [mul_add, Finset.sum_add_distrib] at this
    have e : ∑ x : Fin n, c' x * (c x * v 0 m) = (∑ i, c' i * c i) * v 0 m := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [e] at this
    linarith) i.succ
  simpa using key

lemma ω_add_right {d : Nat} (L : SympLattice d) (u v w) :
    L.ω u (zVecAdd v w) = L.ω u v + L.ω u w := by
  rw [L.ω_skew u, L.ω_add_left, L.ω_skew v, L.ω_skew w]; ring

lemma ω_smul_right {d : Nat} (L : SympLattice d) (u v) (c : Int) :
    L.ω u (zVecSmul c v) = c * L.ω u v := by
  rw [L.ω_skew u, L.ω_smul_left, L.ω_skew v]; ring

lemma ω_comb {d : Nat} (L : SympLattice d) (u v w z) (c e : Int) :
    L.ω (zVecAdd u (zVecSmul c v)) (zVecAdd w (zVecSmul e z)) =
      L.ω u w + e * L.ω u z + c * L.ω v w + c * e * L.ω v z := by
  rw [L.ω_add_left, ω_add_right, ω_add_right, L.ω_smul_left, L.ω_smul_left, ω_smul_right,
    ω_smul_right]; ring

lemma part3 (d n : Nat) (L : SympLattice d) (α β : Fin (n+1) → (Fin d → Int))
    (hε : L.ω (α 0) (β 0) = 1 ∨ L.ω (α 0) (β 0) = -1)
    (hα : ∀ i j : Fin (n+1), L.ω (α i) (α j) = 0)
    (hβ : ∀ i j : Fin (n+1), L.ω (β i) (β j) = 0) :
    (∀ x : Fin d → Int,
        ∃ (a b : Int) (y : Fin d → Int),
          x = zVecAdd (zVecAdd (zVecSmul a (α 0)) (zVecSmul b (β 0))) y ∧
          L.ω y (α 0) = 0 ∧ L.ω y (β 0) = 0 ∧
          (∀ (a' b' : Int) (y' : Fin d → Int),
            x = zVecAdd (zVecAdd (zVecSmul a' (α 0)) (zVecSmul b' (β 0))) y' →
            L.ω y' (α 0) = 0 → L.ω y' (β 0) = 0 →
            a' = a ∧ b' = b ∧ y' = y)) ∧
      (∃ (α' β' : Fin n → (Fin d → Int)),
        (∀ i : Fin n,
          L.ω (α' i) (α 0) = 0 ∧ L.ω (α' i) (β 0) = 0 ∧
          L.ω (β' i) (α 0) = 0 ∧ L.ω (β' i) (β 0) = 0) ∧
        (∀ i j : Fin n, L.ω (α' i) (α' j) = 0 ∧ L.ω (β' i) (β' j) = 0) ∧
        (ZLinIndep (n+1) α → ZLinIndep n α') ∧
        (ZLinIndep (n+1) β → ZLinIndep n β')) := by
  set ε := L.ω (α 0) (β 0) with hεdef
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have lin : ∀ (a b : Int) (y w : Fin d → Int),
      L.ω (zVecAdd (zVecAdd (zVecSmul a (α 0)) (zVecSmul b (β 0))) y) w =
        a * L.ω (α 0) w + b * L.ω (β 0) w + L.ω y w := by
    intro a b y w
    rw [L.ω_add_left, L.ω_add_left, L.ω_smul_left, L.ω_smul_left]
  have hβα : L.ω (β 0) (α 0) = -ε := by rw [L.ω_skew]
  have h0α := L.ω_alt (α 0)
  have h0β := L.ω_alt (β 0)
  refine ⟨?_, ?_⟩
  · intro x
    refine ⟨ε * L.ω x (β 0), -ε * L.ω x (α 0),
      zVecAdd x (zVecAdd (zVecSmul (-(ε * L.ω x (β 0))) (α 0))
        (zVecSmul (-(-ε * L.ω x (α 0))) (β 0))), ?_, ?_, ?_, ?_⟩
    · funext m; simp only [zVecAdd, zVecSmul]; ring
    · rw [L.ω_add_left, L.ω_add_left, L.ω_smul_left, L.ω_smul_left, h0α, hβα]
      linear_combination (-(L.ω x (α 0))) * hε2
    · rw [L.ω_add_left, L.ω_add_left, L.ω_smul_left, L.ω_smul_left, h0β]
      have : L.ω (α 0) (β 0) = ε := rfl
      rw [this]
      linear_combination (-(L.ω x (β 0))) * hε2
    · intro a' b' y' hx h1 h2
      have e1 := congrArg (fun z => L.ω z (α 0)) hx
      have e2 := congrArg (fun z => L.ω z (β 0)) hx
      simp only [lin, h0α, h0β, h1, h2, hβα] at e1 e2
      have hb : b' = -ε * L.ω x (α 0) := by
        linear_combination ε * e1 - b' * hε2
      have ha : a' = ε * L.ω x (β 0) := by
        linear_combination (-ε) * e2 - a' * hε2
      refine ⟨ha, hb, ?_⟩
      subst ha hb
      funext m
      have := congrFun hx m
      simp only [zVecAdd, zVecSmul] at this ⊢
      linarith
  · refine ⟨fun i => zVecAdd (α i.succ) (zVecSmul (-ε * L.ω (α i.succ) (β 0)) (α 0)),
      fun i => zVecAdd (β i.succ) (zVecSmul (ε * L.ω (β i.succ) (α 0)) (β 0)), ?_, ?_, ?_, ?_⟩
    · intro i
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [L.ω_add_left, L.ω_smul_left, h0α, hα]; ring
      · rw [L.ω_add_left, L.ω_smul_left]
        have : L.ω (α 0) (β 0) = ε := rfl
        rw [this]
        linear_combination (-(L.ω (α i.succ) (β 0))) * hε2
      · rw [L.ω_add_left, L.ω_smul_left, hβα]
        linear_combination (-(L.ω (β i.succ) (α 0))) * hε2
      · rw [L.ω_add_left, L.ω_smul_left, h0β, hβ]; ring
    · intro i j
      refine ⟨?_, ?_⟩
      · rw [ω_comb, hα, hα, hα, hα]; ring
      · rw [ω_comb, hβ, hβ, hβ, hβ]; ring
    · intro h; exact linindep_shift α _ h
    · intro h; exact linindep_shift β _ h



lemma part4 (V : Nat) (G : RegionGraph V) (inRest onBdry : Fin V → Bool)
    (h1 : ∀ u v : Fin V, inRest u = true → inRest v = false → G.adj u v → onBdry u = true)
    (h2 : ∀ u v : Fin V, Reachable G.adj u v) (u v : Fin V)
    (hu : inRest u = true) (hv : inRest v = true) :
    Reachable (cappedAdj G inRest onBdry) (some u) (some v) := by
  have key : ∀ w : Fin V, inRest w = true → ∀ x : Fin V, Reachable G.adj x w →
      (inRest x = true → Reachable (cappedAdj G inRest onBdry) (some x) (some w)) ∧
      (inRest x = false → Reachable (cappedAdj G inRest onBdry) none (some w)) := by
    intro w hw x hx
    induction hx with
    | refl x =>
      refine ⟨fun _ => Reachable.refl _, fun h => ?_⟩
      rw [hw] at h; exact absurd h (by simp)
    | @step x y z hxy _ ih =>
      have hs := G.symm _ _ hxy
      by_cases hx : inRest x = true <;> by_cases hy : inRest y = true
      · refine ⟨fun _ => Reachable.step (show cappedAdj G inRest onBdry (some x) (some y) from ⟨hx, hy, hxy⟩) ((ih hw).1 hy), fun h => by simp_all⟩
      · have hy' : inRest y = false := by simpa using hy
        have hb := h1 x y hx hy' hxy
        exact ⟨fun _ => Reachable.step (show cappedAdj G inRest onBdry (some x) none from ⟨hx, hb⟩) ((ih hw).2 hy'), fun h => by simp_all⟩
      · have hx' : inRest x = false := by simpa using hx
        have hb := h1 y x hy hx' hs
        exact ⟨fun h => by simp_all, fun _ => Reachable.step (show cappedAdj G inRest onBdry none (some y) from ⟨hy, hb⟩) ((ih hw).1 hy)⟩
      · have hx' : inRest x = false := by simpa using hx
        have hy' : inRest y = false := by simpa using hy
        exact ⟨fun h => by simp_all, fun _ => (ih hw).2 hy'⟩
  exact (key v hv u (h2 u v)).1 hu

lemma part2 (g : Nat) (hg : g ≥ 1) (M : Fin g → Fin g → Int)
    (h : M ⟨0, hg⟩ ⟨0, hg⟩ = 1 ∨ M ⟨0, hg⟩ ⟨0, hg⟩ = -1) :
    ∃ (cs ds : Fin g → Int),
        let M' := applyColSlides (applyRowSlides M cs) ds
        M' ⟨0, hg⟩ ⟨0, hg⟩ = M ⟨0, hg⟩ ⟨0, hg⟩ ∧
        (∀ j : Fin g, j.val ≠ 0 → M' ⟨0, hg⟩ j = 0) ∧
        (∀ i : Fin g, i.val ≠ 0 → M' i ⟨0, hg⟩ = 0) := by
  set e := M ⟨0, hg⟩ ⟨0, hg⟩ with he
  have he2 : e * e = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
  refine ⟨fun i => -e * M i ⟨0, hg⟩, fun j => -e * M ⟨0, hg⟩ j, ?_, ?_, ?_⟩
  · simp [applyColSlides, applyRowSlides]; rfl
  · intro j hj
    simp only [applyColSlides, applyRowSlides, if_neg hj]
    simp
    linear_combination (-(M ⟨0, hg⟩ j)) * he2
  · intro i hi
    simp [applyColSlides, applyRowSlides, hi]
    linear_combination (-(M i ⟨0, hg⟩)) * he2

theorem main_proof : type_of% @OMA.S_mo_501427.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have : ∀ x y : Fin 4, ∃ k : Fin 4, iterPerm boundaryPerm k.val x = y := by decide
    intro x y
    obtain ⟨k, hk⟩ := this x y
    exact ⟨k.val, k.isLt, hk⟩
  · decide
  · intro k h0 h4 x
    interval_cases k <;> revert x <;> decide
  · intro g hg; unfold closedSurfaceEuler; omega
  · exact part2
  · intro d g hg L α β h hα hβ
    obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    exact part3 d n L α β h hα hβ
  · exact part4

end OMA.S_mo_501427

theorem OMA.solution : type_of% @OMA.S_mo_501427.main := OMA.S_mo_501427.main_proof
