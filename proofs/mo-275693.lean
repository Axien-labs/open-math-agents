import OMAStatements.S_mo_275693
import Mathlib

-- Problem: Formalization of MO-275693: Barratt-Eccles Gamma-functor filtration quotients
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_275693

theorem finSum_ge (m : Nat) : ∀ (p : Nat) (f : Fin p → Nat), (∀ i, m ≤ f i) → m * p ≤ finSum f
  | 0, f, _ => by simp [finSum]
  | p + 1, f, h => by
    have := finSum_ge m p (fun i => f i.succ) (fun i => h _)
    have h0 := h ⟨0, Nat.zero_lt_succ _⟩
    simp only [finSum]
    rw [Nat.mul_succ]; omega

theorem finSum_const (n : Nat) : ∀ (p : Nat), finSum (fun _ : Fin p => n) = n * p
  | 0 => by simp [finSum]
  | p + 1 => by
    simp only [finSum]
    rw [finSum_const n p, Nat.mul_succ]; omega

theorem part4 (n : Nat) (H : BarrattEcclesHomology n) :
    ∀ p i, 1 ≤ p → i < n * p → H.H_smash p i ∧ H.H_Dp p i := by
  have hs : ∀ p i, 1 ≤ p → i < n * p → H.H_smash p i := by
    intro p
    induction p with
    | zero => intro i h; omega
    | succ p ih =>
      intro i _ hi
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · exact H.base_vanish i (by simpa using hi)
      · apply H.kunneth_step p i hp
        · intro a b hab
          by_cases ha : a < n * p
          · exact Or.inl (ih a hp ha)
          · right; apply H.base_vanish; rw [Nat.mul_succ] at hi; omega
        · intro a b hab
          by_cases ha : a < n * p
          · exact Or.inl (ih a hp ha)
          · right; apply H.base_vanish; rw [Nat.mul_succ] at hi; omega
  intro p i hp hi
  refine ⟨hs p i hp hi, ?_⟩
  apply H.serre_converge
  intro s t hst
  exact H.e2_from_coeff p s t (hs p t hp (by omega))

theorem part5 (n : Nat) (H : BarrattEcclesHomology n) (F : BarrattEcclesFiltration n H.H_Dp)
    (_hn : 1 ≤ n) :
    (∀ p i, 1 ≤ p → i < 2 * n → F.H_rel p i) ∧ (∀ i, i < 2 * n → F.H_inf i) := by
  have h1 : ∀ p i, 1 ≤ p → i < 2 * n → F.H_rel p i := by
    intro p
    induction p with
    | zero => intro i h; omega
    | succ p ih =>
      intro i _ hi
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · exact F.rel_base i
      · apply F.les_step p i hp (ih i hp hi)
        have : 2 * n ≤ n * (p + 1) := by nlinarith
        exact (part4 n H (p+1) i (by omega) (by omega)).2
  exact ⟨h1, fun i hi => F.colimit_step i (fun p hp => h1 p i hp hi)⟩

theorem part1 : ∀ (X : PointedSet) (p q : Nat), 1 ≤ p →
      (∀ x : X.carrier, x = X.pt) →
      ∀ z : DpSimplex X p q, z = dpPt X p q := by
  intro X p q hp hX z
  induction z using Quot.ind with
  | mk a =>
    obtain ⟨w, s⟩ := a
    cases s with
    | none => exact Quot.sound (DpRel.base _ _)
    | some t => exact absurd (hX _) (t.2 ⟨0, hp⟩)

def fq (X : PointedSet) (p q : Nat) : FiltQuot X p q → DpSimplex X p q :=
  Quot.lift (fun a : GammaFilt X p q =>
    if h : a.1.val = p then (h ▸ a.2 : DpSimplex X p q) else dpPt X p q) (by
      intro a b r
      cases r
      · rename_i ha hb
        simp [Nat.ne_of_lt ha, Nat.ne_of_lt hb]
      · rename_i ha
        simp [Nat.ne_of_lt ha])

theorem part2 : ∀ (X : PointedSet) (p q : Nat), 1 ≤ p →
      ∃ (f : FiltQuot X p q → DpSimplex X p q) (g : DpSimplex X p q → FiltQuot X p q),
        (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  intro X p q _
  refine ⟨fq X p q, fun y => Quot.mk _ ⟨⟨p, Nat.lt_succ_self p⟩, y⟩, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with
    | mk a =>
      obtain ⟨⟨k, hk⟩, z⟩ := a
      by_cases h : k = p
      · subst h
        simp [fq]
        rfl
      · have hk' : k < p := by omega
        simp only [fq, h, dite_false]
        exact (Quot.sound (FiltQuotRel.collapse_to_top_pt (X := X) ⟨⟨k, hk⟩, z⟩ hk')).symm
  · intro y; simp [fq]

end OMA.S_mo_275693

open OMA.S_mo_275693 in
theorem OMA.solution : type_of% @OMA.S_mo_275693.main := by
  refine ⟨part1, part2, ?_, part4, part5, ?_⟩
  · intro C n p hC
    refine ⟨fun c => ?_, fun c => ?_⟩
    · exact finSum_ge n p _ (fun i => hC _)
    · have := finSum_ge n p (fun i => C.dim (c.2 i)) (fun i => hC _)
      show n * p ≤ c.1 + _
      omega
  · intro n p
    refine ⟨fun _ => le_refl _, fun _ => (), ?_⟩
    exact finSum_const n p

