import OMAStatements.S_mo_95246
import Mathlib

namespace OMA.S_mo_95246

open scoped ContDiff

lemma e8_expand (x : Block) : e8 x = (∑ i, (x.1 i)^2) + (3*x.2 - ∑ i, x.1 i)^2 - x.2^2 := by
  simp [e8, dots, eighth]

lemma e8_even (x : Block) : Even (e8 x) := by
  rw [e8_expand]
  simp only [Fin.sum_univ_seven]
  obtain ⟨y, s⟩ := x
  simp only
  have h : (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 +
      (3 * s - (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6)) ^ 2 - s ^ 2) =
      2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 + 4 * s^2
        - 3 * s * (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6)
        + (y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 0 * y 4 + y 0 * y 5 + y 0 * y 6
          + y 1 * y 2 + y 1 * y 3 + y 1 * y 4 + y 1 * y 5 + y 1 * y 6
          + y 2 * y 3 + y 2 * y 4 + y 2 * y 5 + y 2 * y 6
          + y 3 * y 4 + y 3 * y 5 + y 3 * y 6
          + y 4 * y 5 + y 4 * y 6 + y 5 * y 6)) := by ring
  rw [h]; exact even_two_mul _

lemma e8_pos (x : Block) (hx : x ≠ 0) : 0 < e8 x := by
  rw [e8_expand]
  simp only [Fin.sum_univ_seven]
  obtain ⟨y, s⟩ := x
  simp only
  by_contra hneg
  push Not at hneg
  apply hx
  set y7 := 3 * s - (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6) with hy7
  have key : 8 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 +
      y7 ^ 2 - s ^ 2) = s^2 + ((y 0 - y 1)^2 + (y 0 - y 2)^2 + (y 0 - y 3)^2 + (y 0 - y 4)^2
        + (y 0 - y 5)^2 + (y 0 - y 6)^2 + (y 0 - y7)^2
        + (y 1 - y 2)^2 + (y 1 - y 3)^2 + (y 1 - y 4)^2 + (y 1 - y 5)^2 + (y 1 - y 6)^2 + (y 1 - y7)^2
        + (y 2 - y 3)^2 + (y 2 - y 4)^2 + (y 2 - y 5)^2 + (y 2 - y 6)^2 + (y 2 - y7)^2
        + (y 3 - y 4)^2 + (y 3 - y 5)^2 + (y 3 - y 6)^2 + (y 3 - y7)^2
        + (y 4 - y 5)^2 + (y 4 - y 6)^2 + (y 4 - y7)^2
        + (y 5 - y 6)^2 + (y 5 - y7)^2 + (y 6 - y7)^2) := by
    rw [hy7]; ring
  have hz : ∀ a : ℤ, a^2 ≤ 0 → a = 0 := fun a h =>
    (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg a))
  have hs : s = 0 := by
    apply hz
    have hD : 0 ≤ ((y 0 - y 1)^2 + (y 0 - y 2)^2 + (y 0 - y 3)^2 + (y 0 - y 4)^2
        + (y 0 - y 5)^2 + (y 0 - y 6)^2 + (y 0 - y7)^2
        + (y 1 - y 2)^2 + (y 1 - y 3)^2 + (y 1 - y 4)^2 + (y 1 - y 5)^2 + (y 1 - y 6)^2 + (y 1 - y7)^2
        + (y 2 - y 3)^2 + (y 2 - y 4)^2 + (y 2 - y 5)^2 + (y 2 - y 6)^2 + (y 2 - y7)^2
        + (y 3 - y 4)^2 + (y 3 - y 5)^2 + (y 3 - y 6)^2 + (y 3 - y7)^2
        + (y 4 - y 5)^2 + (y 4 - y 6)^2 + (y 4 - y7)^2
        + (y 5 - y 6)^2 + (y 5 - y7)^2 + (y 6 - y7)^2) := by positivity
    linarith
  subst hs
  have h0 : ∀ i : Fin 7, y i = 0 := by
    have q0 := sq_nonneg (y 0); have q1 := sq_nonneg (y 1); have q2 := sq_nonneg (y 2)
    have q3 := sq_nonneg (y 3); have q4 := sq_nonneg (y 4); have q5 := sq_nonneg (y 5)
    have q6 := sq_nonneg (y 6); have q7 := sq_nonneg y7
    have a0 : y 0 = 0 := hz _ (by linarith)
    have a1 : y 1 = 0 := hz _ (by linarith)
    have a2 : y 2 = 0 := hz _ (by linarith)
    have a3 : y 3 = 0 := hz _ (by linarith)
    have a4 : y 4 = 0 := hz _ (by linarith)
    have a5 : y 5 = 0 := hz _ (by linarith)
    have a6 : y 6 = 0 := hz _ (by linarith)
    intro i
    fin_cases i <;> assumption
  ext i
  · simp [h0 i]
  · simp

def Lmap : (Block × ℤ) ≃+ (Block × ℤ) where
  toFun p := ((fun i => p.1.1 i + p.2, 3 * p.1.2 - (∑ i, p.1.1 i) + p.2), p.1.2 + 3 * p.2)
  invFun q := ((fun i => q.1.1 i - (3 * q.2 - (∑ i, q.1.1 i) - q.1.2),
      q.2 - 3 * (3 * q.2 - (∑ i, q.1.1 i) - q.1.2)), 3 * q.2 - (∑ i, q.1.1 i) - q.1.2)
  left_inv p := by
    obtain ⟨⟨y, s⟩, t⟩ := p
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext i <;> simp <;> ring
  right_inv q := by
    obtain ⟨⟨y, s⟩, t⟩ := q
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext i <;> simp <;> ring
  map_add' p q := by
    obtain ⟨⟨y, s⟩, t⟩ := p
    obtain ⟨⟨y', s'⟩, t'⟩ := q
    ext i <;> simp [Finset.sum_add_distrib] <;> ring

lemma Lmap_spec (x : Block) (t : ℤ) :
    dots (Lmap (x,t)).1 - (Lmap (x,t)).2^2 = e8 x - t^2 := by
  rw [e8_expand]
  obtain ⟨y, s⟩ := x
  simp [Lmap, dots, Fin.sum_univ_seven]
  ring


lemma iso_vec (u v w : ℤ) (hdet : u*w - v^2 = -1) :
    ∃ e1 e2 f1 f2 : ℤ, u*e1^2 + 2*v*e1*e2 + w*e2^2 = 0 ∧ e1*f2 - e2*f1 = 1 := by
  by_cases hu : u = 0
  · subst hu
    exact ⟨1, 0, 0, 1, by ring, by ring⟩
  · obtain ⟨g, hg⟩ : ∃ g : ℤ, g = (Int.gcd (1 - v) u : ℤ) := ⟨_, rfl⟩
    have hg0 : g ≠ 0 := by
      rw [hg]; intro h
      have := Int.gcd_eq_zero_iff.mp (by exact_mod_cast h)
      exact hu this.2
    obtain ⟨e1, he1⟩ : g ∣ 1 - v := hg ▸ Int.gcd_dvd_left (1 - v) u
    obtain ⟨e2, he2⟩ : g ∣ u := hg ▸ Int.gcd_dvd_right (1 - v) u
    have hbez : g = (1 - v) * Int.gcdA (1 - v) u + u * Int.gcdB (1 - v) u := by
      rw [hg]; exact Int.gcd_eq_gcd_ab _ _
    set A := Int.gcdA (1 - v) u
    set B := Int.gcdB (1 - v) u
    clear_value A B
    clear hg
    have hv : v = 1 - g * e1 := by linarith
    subst hv he2
    refine ⟨e1, e2, -B, A, ?_, ?_⟩
    · apply mul_left_cancel₀ hg0
      linear_combination e2 * hdet
    · apply mul_left_cancel₀ hg0
      linear_combination -hbez

lemma two_by_two (u v w : ℤ) (hdet : u*w - v^2 = -1) (hodd : ¬ ∀ z, Even (quad u v w z)) :
    ∃ p q r s : ℤ, ∀ z : ℤ × ℤ, quad u v w z = (p*z.1 + q*z.2)^2 - (r*z.1 + s*z.2)^2 := by
  obtain ⟨e1, e2, f1, f2, hQe, hdt⟩ := iso_vec u v w hdet
  obtain ⟨B, hBdef⟩ : ∃ B, B = u*e1*f1 + v*(e1*f2 + e2*f1) + w*e2*f2 := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C, C = u*f1^2 + 2*v*f1*f2 + w*f2^2 := ⟨_, rfl⟩
  have hB : B^2 = 1 := by
    have : (u*e1^2 + 2*v*e1*e2 + w*e2^2) * C - B^2 = (u*w - v^2) * (e1*f2 - e2*f1)^2 := by
      rw [hBdef, hCdef]; ring
    rw [hQe, hdt, hdet] at this; linarith
  have hsplit : ∀ z : ℤ × ℤ, ∃ a b : ℤ, z = (a*e1 + b*f1, a*e2 + b*f2) := fun z =>
    ⟨f2*z.1 - f1*z.2, -e2*z.1 + e1*z.2, by
      ext
      · simp only; linear_combination (-z.1) * hdt
      · simp only; linear_combination (-z.2) * hdt⟩
  have hC : Odd C := by
    by_contra hC
    rw [Int.not_odd_iff_even] at hC
    obtain ⟨m, hm⟩ := hC
    apply hodd
    intro z
    obtain ⟨a, b, rfl⟩ := hsplit z
    refine ⟨B * a * b + m * b^2, ?_⟩
    unfold quad
    simp only
    linear_combination a^2 * hQe - 2*a*b*hBdef + b^2*hm - b^2*hCdef
  obtain ⟨m, hm⟩ := hC
  refine ⟨B*f2 - (1+m)*e2, -B*f1 + (1+m)*e1, f2 - B*m*e2, -f1 + B*m*e1, ?_⟩
  intro z
  obtain ⟨a, b, rfl⟩ := hsplit z
  have hX : (B*f2 - (1+m)*e2) * (a*e1 + b*f1) + (-B*f1 + (1+m)*e1) * (a*e2 + b*f2)
      = B*a + (1+m)*b := by linear_combination (B*a + (1+m)*b) * hdt
  have hY : (f2 - B*m*e2) * (a*e1 + b*f1) + (-f1 + B*m*e1) * (a*e2 + b*f2)
      = a + B*m*b := by linear_combination (a + B*m*b) * hdt
  simp only
  rw [hX, hY]
  unfold quad
  simp only
  linear_combination a^2 * hQe - 2*a*b*hBdef + b^2*hm - b^2*hCdef - (a^2 - m^2*b^2) * hB

lemma two_by_two' (u v w : ℤ) (hdet : u*w - v^2 = -1) (hodd : ¬ ∀ z, Even (quad u v w z)) :
    ∃ p q r s : ℤ, (p*s - q*r = 1 ∨ p*s - q*r = -1) ∧
      ∀ z : ℤ × ℤ, quad u v w z = (p*z.1 + q*z.2)^2 - (r*z.1 + s*z.2)^2 := by
  obtain ⟨p, q, r, s, h⟩ := two_by_two u v w hdet hodd
  refine ⟨p, q, r, s, ?_, h⟩
  have h1 := h (1, 0)
  have h2 := h (0, 1)
  have h3 := h (1, 1)
  simp [quad] at h1 h2 h3
  apply mul_self_eq_one_iff.mp
  nlinarith

def mat2 (p q r s : ℤ) (h : p*s - q*r = 1 ∨ p*s - q*r = -1) : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun z := (p*z.1 + q*z.2, r*z.1 + s*z.2)
  invFun y := ((p*s - q*r) * (s*y.1 - q*y.2), (p*s - q*r) * (-r*y.1 + p*y.2))
  left_inv z := by
    have hd : (p*s - q*r) * (p*s - q*r) = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
    ext
    · simp only; linear_combination z.1 * hd
    · simp only; linear_combination z.2 * hd
  right_inv y := by
    have hd : (p*s - q*r) * (p*s - q*r) = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
    ext
    · simp only; linear_combination y.1 * hd
    · simp only; linear_combination y.2 * hd
  map_add' z z' := by
    ext <;> simp <;> ring


def stepE {n : ℕ} (L : (Block × ℤ) ≃+ (Block × ℤ)) (M : (Pile n × ℤ) ≃+ (Pile n × ℤ)) :
    (Pile (n+1) × ℤ) ≃+ (Pile (n+1) × ℤ) :=
  AddEquiv.mk'
    { toFun := fun p => (Fin.cons (L (p.1 0, (M (Fin.tail p.1, p.2)).2)).1
          (M (Fin.tail p.1, p.2)).1, (L (p.1 0, (M (Fin.tail p.1, p.2)).2)).2)
      invFun := fun p => (Fin.cons (L.symm (p.1 0, p.2)).1
          (M.symm (Fin.tail p.1, (L.symm (p.1 0, p.2)).2)).1,
          (M.symm (Fin.tail p.1, (L.symm (p.1 0, p.2)).2)).2)
      left_inv := fun p => by
        obtain ⟨x, t⟩ := p
        simp [Fin.tail_cons, Fin.cons_zero]
      right_inv := fun p => by
        obtain ⟨x, t⟩ := p
        simp [Fin.tail_cons, Fin.cons_zero] }
    (fun p q => by
      obtain ⟨x, t⟩ := p
      obtain ⟨y, s⟩ := q
      have h1 : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
      have h2 : M (Fin.tail x + Fin.tail y, t + s) = M (Fin.tail x, t) + M (Fin.tail y, s) := by
        rw [← map_add]; rfl
      have h3 : L (x 0 + y 0, (M (Fin.tail x, t)).2 + (M (Fin.tail y, s)).2) =
          L (x 0, (M (Fin.tail x, t)).2) + L (y 0, (M (Fin.tail y, s)).2) := by
        rw [← map_add]; rfl
      simp only [Equiv.coe_fn_mk, Prod.fst_add, Prod.snd_add, Pi.add_apply, h1, h2, h3]
      refine Prod.ext ?_ rfl
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp)

lemma stepE_apply {n : ℕ} (L : (Block × ℤ) ≃+ (Block × ℤ)) (M : (Pile n × ℤ) ≃+ (Pile n × ℤ))
    (p : Pile (n+1) × ℤ) : stepE L M p = (Fin.cons (L (p.1 0, (M (Fin.tail p.1, p.2)).2)).1
          (M (Fin.tail p.1, p.2)).1, (L (p.1 0, (M (Fin.tail p.1, p.2)).2)).2) := rfl

lemma stack (L : (Block × ℤ) ≃+ (Block × ℤ))
    (hL : ∀ x t, dots (L (x,t)).1 - (L (x,t)).2^2 = e8 x - t^2) (n : ℕ) :
    ∃ M : (Pile n × ℤ) ≃+ (Pile n × ℤ), ∀ x t,
      (∑ i, dots ((M (x,t)).1 i)) - (M (x,t)).2^2 = (∑ i, e8 (x i)) - t^2 := by
  induction n with
  | zero => exact ⟨AddEquiv.refl _, fun x t => by simp⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨stepE L M, fun x t => ?_⟩
    rw [stepE_apply]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h1 := hL (x 0) (M (Fin.tail x, t)).2
    have h2 := hM (Fin.tail x) t
    simp only [Fin.tail] at h2
    linarith


lemma blocks_true : blocks := ⟨e8_even, e8_pos, Lmap, Lmap_spec⟩

def finalE {n : ℕ} (M : (Pile n × ℤ) ≃+ (Pile n × ℤ)) (Φ : (ℤ × ℤ) ≃+ (ℤ × ℤ)) :
    Body n ≃+ Body n :=
  AddEquiv.mk'
    { toFun := fun x => ((M (x.1, (Φ x.2).2)).1, (Φ x.2).1, (M (x.1, (Φ x.2).2)).2)
      invFun := fun y => ((M.symm (y.1, y.2.2)).1, Φ.symm (y.2.1, (M.symm (y.1, y.2.2)).2))
      left_inv := fun x => by
        obtain ⟨P, z⟩ := x
        simp
      right_inv := fun y => by
        obtain ⟨P, a, b⟩ := y
        simp }
    (fun x y => by
      obtain ⟨P, z⟩ := x
      obtain ⟨Q, z'⟩ := y
      have h2 : M (P + Q, (Φ (z + z')).2) = M (P, (Φ z).2) + M (Q, (Φ z').2) := by
        rw [← map_add, map_add]; rfl
      simp only [Equiv.coe_fn_mk, Prod.fst_add, Prod.snd_add, map_add]
      rw [show (P + Q, (Φ z).2 + (Φ z').2) = (P, (Φ z).2) + (Q, (Φ z').2) from rfl, map_add]
      rfl)

lemma finalE_apply {n : ℕ} (M : (Pile n × ℤ) ≃+ (Pile n × ℤ)) (Φ : (ℤ × ℤ) ≃+ (ℤ × ℤ))
    (x : Body n) : finalE M Φ x =
      ((M (x.1, (Φ x.2).2)).1, (Φ x.2).1, (M (x.1, (Φ x.2).2)).2) := rfl

lemma final_iso (n : ℕ) (u v w : ℤ) (hdet : u*w - v^2 = -1)
    (hodd : ¬ ∀ z, Even (quad u v w z)) :
    ∃ L : Body n ≃+ Body n, ∀ x, after u v w x = diagonal (L x) := by
  obtain ⟨p, q, r, s, hd, hq⟩ := two_by_two' u v w hdet hodd
  obtain ⟨M, hM⟩ := stack Lmap Lmap_spec n
  refine ⟨finalE M (mat2 p q r s hd), fun x => ?_⟩
  rw [finalE_apply]
  obtain ⟨P, z⟩ := x
  have h1 := hM P (mat2 p q r s hd z).2
  have h2 := hq z
  have e : mat2 p q r s hd z = (p*z.1 + q*z.2, r*z.1 + s*z.2) := rfl
  rw [e] at h1 ⊢
  simp only [after, diagonal] at h1 h2 ⊢
  linarith

def Aeq (k : ℤ) : Wind ≃+ Wind where
  toFun x := (x.2.2, x.2.1, k*x.2.2 - x.1)
  invFun y := (k*y.1 - y.2.2, y.2.1, y.1)
  left_inv x := by obtain ⟨a, b, c⟩ := x; simp
  right_inv y := by obtain ⟨a, b, c⟩ := y; simp
  map_add' x y := by
    obtain ⟨a, b, c⟩ := x; obtain ⟨a', b', c'⟩ := y
    simp only [Prod.mk_add_mk, Prod.mk.injEq]; refine ⟨trivial, trivial, ?_⟩; ring

def Feq (k : ℤ) : Plane ≃ₜ Plane where
  toFun x := (x.2.2, x.2.1, (k : ℝ)*x.2.2 - x.1)
  invFun y := ((k : ℝ)*y.1 - y.2.2, y.2.1, y.1)
  left_inv x := by obtain ⟨a, b, c⟩ := x; simp
  right_inv y := by obtain ⟨a, b, c⟩ := y; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def Teq (k : ℤ) : Tor ≃ₜ Tor where
  toFun x := (x.2.2, x.2.1, k • x.2.2 - x.1)
  invFun y := (k • y.1 - y.2.2, y.2.1, y.1)
  left_inv x := by obtain ⟨a, b, c⟩ := x; simp
  right_inv y := by obtain ⟨a, b, c⟩ := y; simp
  continuous_toFun := by
    refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) ?_)
    exact ((continuous_zsmul k).comp (by fun_prop)).sub (by fun_prop)
  continuous_invFun := by
    refine Continuous.prodMk ?_ (Continuous.prodMk (by fun_prop) (by fun_prop))
    exact ((continuous_zsmul k).comp (by fun_prop)).sub (by fun_prop)

lemma reattach_ok (k : ℤ) : reattach k (Aeq k) (Teq k) := by
  refine ⟨fun x => rfl, Feq k, ?_, ?_, fun x => rfl, ?_, ?_⟩
  · show ContDiff ℝ ∞ (fun x : Plane => (x.2.2, x.2.1, (k : ℝ)*x.2.2 - x.1))
    fun_prop
  · show ContDiff ℝ ∞ (fun y : Plane => ((k : ℝ)*y.1 - y.2.2, y.2.1, y.1))
    fun_prop
  · intro x
    obtain ⟨a, b, c⟩ := x
    show ((c : Circle1), (b : Circle1), k • (c : Circle1) - (a : Circle1)) =
      ((c : Circle1), (b : Circle1), (((k : ℝ)*c - a : ℝ) : Circle1))
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  · intro x w
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := w
    show ((c + c' : ℝ), (b + b' : ℝ), (k : ℝ) * (c + c') - (a + a')) =
      ((c : ℝ) + ((c' : ℤ) : ℝ), (b : ℝ) + ((b' : ℤ) : ℝ), ((k : ℝ)*c - a) + ((k*c' - a' : ℤ) : ℝ))
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (k : ℝ) * (c + c') - (a + a') = ((k : ℝ)*c - a) + ((k*c' - a' : ℤ) : ℝ)
    push_cast; ring

lemma odd_one : ¬ ∀ z, Even (quad 1 0 (-1) z) := by
  intro h
  have := h (1, 0)
  simp [quad] at this

theorem main_proof : type_of% @main := by
  refine ⟨blocks_true, ?_, ?_⟩
  · refine ⟨(Int.castAddHom (ZMod 2)).comp ((AddMonoidHom.snd ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))),
      ⟨0, fun x => by simp⟩⟩
  intro r hr
  refine ⟨?_, ?_⟩
  · refine ⟨fun v => ?_, ?_, ?_, ?_⟩
    · unfold form
      simp only [zero_mul, add_zero]
      refine Even.add (Finset.even_sum _ fun i _ => e8_even _) ?_
      exact ⟨v.2.1 * v.2.2, by ring⟩
    · simp [Module.finrank_pi_fintype, Module.finrank_prod]; ring
    · simp [Module.finrank_pi_fintype, Module.finrank_prod]; ring
    · simp [Module.finrank_pi_fintype, Module.finrank_prod]; omega
  intro χ hχ
  obtain ⟨b, hb⟩ := hχ
  have hc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  obtain ⟨k, hk01, hk⟩ : ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ b (1, 0) + (k : ZMod 2) ≠ 1 := by
    rcases hc (b (1, 0)) with h | h
    · exact ⟨0, Or.inl rfl, by rw [h]; decide⟩
    · exact ⟨1, Or.inr rfl, by rw [h]; decide⟩
  have hnf : ¬ fills (χ.comp (Aeq k).toAddMonoidHom) := by
    rintro ⟨b', hb'⟩
    have h1 := hb' (0, 0, 1)
    have h2 := hb (1, 0, k)
    have e : (χ.comp (Aeq k).toAddMonoidHom) (0, 0, 1) = χ (1, 0, k) := by
      show χ (Aeq k (0,0,1)) = _
      congr 1
      show ((1 : ℤ), (0 : ℤ), k * 1 - 0) = _
      simp
    rw [e, h2, show ((0:ℤ), (0:ℤ)) = 0 from rfl, map_zero, zero_add] at h1
    exact hk h1
  refine ⟨k, Aeq k, Teq k, hk01, reattach_ok k, hnf, ⟨1, 0, -1, by norm_num, ?_⟩, ?_⟩
  · exact iff_of_false odd_one hnf
  · rintro u v w ⟨hdet, hiff⟩
    exact final_iso (2*r) u v w hdet (fun h => hnf (hiff.mp h))

end OMA.S_mo_95246

theorem OMA.solution : type_of% @OMA.S_mo_95246.main := OMA.S_mo_95246.main_proof
