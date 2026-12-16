import OMAStatements.S_mo_353169
import Mathlib

open OMA.S_mo_353169


lemma flip_invol : ∀ k v, flipAt k (flipAt k v) = v
  | 0, [] => rfl
  | 0, 0 :: _ => rfl
  | 0, 1 :: _ => rfl
  | 0, (n+2) :: _ => rfl
  | k+1, [] => rfl
  | k+1, 0 :: rest => by simp [flipAt, flip_invol k rest]
  | k+1, (n+1) :: rest => rfl

lemma flip_len : ∀ k v, (flipAt k v).length = v.length
  | 0, [] => rfl
  | 0, 0 :: _ => rfl
  | 0, 1 :: _ => rfl
  | 0, (n+2) :: _ => rfl
  | k+1, [] => rfl
  | k+1, 0 :: rest => by simp [flipAt, flip_len k rest]
  | k+1, (n+1) :: rest => rfl

lemma flip_lt (q : Nat) (hq : 2 ≤ q) : ∀ k v, (∀ x ∈ v, x < q) → ∀ x ∈ flipAt k v, x < q
  | 0, [] => by simp [flipAt]
  | 0, 0 :: r => by intro h x hx; simp [flipAt] at hx h ⊢; rcases hx with rfl | hx; omega; exact h.2 x hx
  | 0, 1 :: r => by intro h x hx; simp [flipAt] at hx h ⊢; rcases hx with rfl | hx; omega; exact h.2 x hx
  | 0, (n+2) :: r => by intro h; simpa [flipAt] using h
  | k+1, [] => by simp [flipAt]
  | k+1, 0 :: rest => by
      intro h x hx; simp [flipAt] at hx h
      rcases hx with rfl | hx; omega; exact flip_lt q hq k rest h.2 x hx
  | k+1, (n+1) :: rest => by intro h; simpa [flipAt] using h

lemma flip_tree (q : Nat) (hq : 2 ≤ q) (R : Nat) (hR : 1 ≤ R) (v : List Nat)
    (h : IsTreeVertex q v) : IsTreeVertex q (flipAt R v) := by
  obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
  match v, h with
  | [], _ => simp [flipAt, IsTreeVertex]
  | 0 :: rest, h => simp [flipAt, IsTreeVertex] at h ⊢; exact flip_lt q hq k rest h
  | (n+1) :: rest, h => simpa [flipAt] using h

lemma flip_snoc : ∀ k u c, ∃ c', flipAt k (u ++ [c]) = flipAt k u ++ [c']
  | 0, [], 0 => ⟨1, rfl⟩
  | 0, [], 1 => ⟨0, rfl⟩
  | 0, [], (n+2) => ⟨n+2, rfl⟩
  | 0, 0 :: r, c => ⟨c, by simp [flipAt]⟩
  | 0, 1 :: r, c => ⟨c, by simp [flipAt]⟩
  | 0, (n+2) :: r, c => ⟨c, by simp [flipAt]⟩
  | k+1, [], 0 => ⟨0, by cases k <;> simp [flipAt]⟩
  | k+1, [], (n+1) => ⟨n+1, by simp [flipAt]⟩
  | k+1, 0 :: r, c => by
      obtain ⟨c', h⟩ := flip_snoc k r c
      exact ⟨c', by simp [flipAt, h]⟩
  | k+1, (n+1) :: r, c => ⟨c, by simp [flipAt]⟩

lemma child_imp (q : Nat) (hq : 2 ≤ q) (R : Nat) (hR : 1 ≤ R) (u v : List Nat) :
    IsChild q u v → IsChild q (flipAt R u) (flipAt R v) := by
  rintro ⟨hu, hv, c, rfl⟩
  obtain ⟨c', h⟩ := flip_snoc R u c
  exact ⟨flip_tree q hq R hR _ hu, flip_tree q hq R hR _ hv, c', h⟩

lemma adj_iff (q : Nat) (hq : 2 ≤ q) (R : Nat) (hR : 1 ≤ R) (u v : List Nat) :
    IsAdj q u v ↔ IsAdj q (flipAt R u) (flipAt R v) := by
  constructor
  · rintro (h | h)
    · exact Or.inl (child_imp q hq R hR _ _ h)
    · exact Or.inr (child_imp q hq R hR _ _ h)
  · rintro (h | h)
    · have := child_imp q hq R hR _ _ h; rw [flip_invol, flip_invol] at this; exact Or.inl this
    · have := child_imp q hq R hR _ _ h; rw [flip_invol, flip_invol] at this; exact Or.inr this

lemma flip_short : ∀ k v, v.length ≤ k → flipAt k v = v
  | 0, [] => fun _ => rfl
  | 0, _ :: _ => fun h => by simp at h
  | k+1, [] => fun _ => rfl
  | k+1, 0 :: rest => fun h => by simp at h; simp [flipAt, flip_short k rest h]
  | k+1, (n+1) :: rest => fun _ => rfl

lemma flip_rep : ∀ k, flipAt k (List.replicate k 0 ++ [0]) = List.replicate k 0 ++ [1]
  | 0 => rfl
  | k+1 => by simp [List.replicate_succ, flipAt, flip_rep k]

lemma azb_zero : ∀ k (ξ : Nat → Nat), allZeroBefore (k+1) ξ = true → ξ 0 = 0
  | 0, ξ => by simp [allZeroBefore]
  | k+1, ξ => by
      intro h; simp only [allZeroBefore, Bool.and_eq_true] at h
      exact azb_zero k ξ (by simpa [allZeroBefore] using h.2)

lemma flipEnd_fix (R : Nat) (hR : 1 ≤ R) (ξ : Nat → Nat) (h : ξ 0 ≠ 0) : flipEnd R ξ = ξ := by
  obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
  funext i
  have : allZeroBefore (k+1) ξ ≠ true := fun h' => h (azb_zero k ξ h')
  simp [flipEnd, this]

lemma azb_const0 : ∀ k, allZeroBefore k (fun _ => 0) = true
  | 0 => rfl
  | k+1 => by simp [allZeroBefore, azb_const0 k]

theorem part1 : ∀ q R : Nat, 2 ≤ q → 1 ≤ R →
      (∀ v, flipAt R (flipAt R v) = v) ∧
      (∀ v, vertexType (flipAt R v) = vertexType v) ∧
      (∀ v, IsTreeVertex q v → IsTreeVertex q (flipAt R v)) ∧
      (∀ u v, IsAdj q u v ↔ IsAdj q (flipAt R u) (flipAt R v)) ∧
      (∀ v, v.length ≤ R → flipAt R v = v) ∧
      (IsTreeVertex q (List.replicate R 0 ++ [0]) ∧
       flipAt R (List.replicate R 0 ++ [0]) ≠ List.replicate R 0 ++ [0]) ∧
      (∃ ξ₁ ξ₂ ξ₃ ξ₄ : Nat → Nat,
        IsEnd q ξ₁ ∧ IsEnd q ξ₂ ∧ IsEnd q ξ₃ ∧ IsEnd q ξ₄ ∧
        ξ₁ ≠ ξ₂ ∧ ξ₁ ≠ ξ₃ ∧ ξ₂ ≠ ξ₃ ∧
        flipEnd R ξ₁ = ξ₁ ∧ flipEnd R ξ₂ = ξ₂ ∧ flipEnd R ξ₃ = ξ₃ ∧
        flipEnd R ξ₄ ≠ ξ₄) := by
  intro q R hq hR
  refine ⟨flip_invol R, fun v => by simp [vertexType, flip_len], flip_tree q hq R hR,
    adj_iff q hq R hR, flip_short R, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
    simp [List.replicate_succ, IsTreeVertex]
    intro x hx; rcases hx with ⟨_, rfl⟩ | rfl <;> omega
  · rw [flip_rep]; simp
  · refine ⟨fun i => if i = 0 then 1 else 0, fun i => if i = 0 then 2 else 0, fun _ => 1,
      fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by simp; omega, fun i hi => by simp [show i ≠ 0 by omega]; omega⟩
    · refine ⟨by simp; omega, fun i hi => by simp [show i ≠ 0 by omega]; omega⟩
    · refine ⟨by simp; omega, fun i hi => by simp; omega⟩
    · refine ⟨by simp, fun i hi => by simp; omega⟩
    · intro h; have := congrFun h 0; simp at this
    · intro h; have := congrFun h 1; simp at this
    · intro h; have := congrFun h 1; simp at this
    · exact flipEnd_fix R hR _ (by simp)
    · exact flipEnd_fix R hR _ (by simp)
    · exact flipEnd_fix R hR _ (by simp)
    · intro h; have := congrFun h R; simp [flipEnd, azb_const0] at this


theorem part2 : ∀ M : IntMat2, intMat2Det M ≠ 0 →
      ∀ P₁ P₂ P₃ : P1Pt,
        ¬ P1Eq P₁ P₂ → ¬ P1Eq P₁ P₃ → ¬ P1Eq P₂ P₃ →
        P1Eq (pgl2Act M P₁) P₁ → P1Eq (pgl2Act M P₂) P₂ → P1Eq (pgl2Act M P₃) P₃ →
        (M.2.1 = 0 ∧ M.2.2.1 = 0 ∧ M.1 = M.2.2.2 ∧ M.1 ≠ 0) ∧
        ∀ P : P1Pt, P1Eq (pgl2Act M P) P := by
  rintro ⟨a, b, c, d⟩ hdet ⟨x1, y1⟩ ⟨x2, y2⟩ ⟨x3, y3⟩ h12 h13 h23 h1 h2 h3
  simp only [P1Eq, pgl2Act, intMat2Det] at *
  have hD : (x1*y2 - x2*y1)*(x1*y3 - x3*y1)*(x2*y3 - x3*y2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> intro h <;> [exact h12 (by linarith); exact h13 (by linarith); exact h23 (by linarith)]
  have hb : (x1*y2 - x2*y1)*(x1*y3 - x3*y1)*(x2*y3 - x3*y2) * b = 0 := by
    linear_combination (x2*x3*(x2*y3 - x3*y2)) * h1 + (-x1*x3*(x1*y3 - x3*y1)) * h2 + (x1*x2*(x1*y2 - x2*y1)) * h3
  have had : (x1*y2 - x2*y1)*(x1*y3 - x3*y1)*(x2*y3 - x3*y2) * (a - d) = 0 := by
    linear_combination (-(x2*y3 - x3*y2)*(x2*y3 + x3*y2)) * h1 + ((x1*y3 - x3*y1)*(x1*y3 + x3*y1)) * h2 + (-(x1*y2 - x2*y1)*(x1*y2 + x2*y1)) * h3
  have hc : (x1*y2 - x2*y1)*(x1*y3 - x3*y1)*(x2*y3 - x3*y2) * c = 0 := by
    linear_combination (-y2*y3*(x2*y3 - x3*y2)) * h1 + (y1*y3*(x1*y3 - x3*y1)) * h2 + (-y1*y2*(x1*y2 - x2*y1)) * h3
  have hb0 := (mul_eq_zero.mp hb).resolve_left hD
  have hc0 := (mul_eq_zero.mp hc).resolve_left hD
  have had0 : a = d := by have := (mul_eq_zero.mp had).resolve_left hD; linarith
  subst hb0 hc0 had0
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · rintro rfl; simp at hdet
  · rintro ⟨x, y⟩; simp only; ring


lemma tree_snoc (q : Nat) (w : List Nat) (hw : w ≠ []) (c : Nat) :
    IsTreeVertex q (w ++ [c]) ↔ IsTreeVertex q w ∧ c < q := by
  match w, hw with
  | a :: r, _ =>
    simp only [List.cons_append, IsTreeVertex, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun x hx => h2 x (Or.inl hx)⟩, h2 c (Or.inr rfl)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun x hx => hx.elim (h2 x) (fun h => h ▸ h3)⟩

lemma sphere_mem (q : Nat) : ∀ R (v : List Nat),
    v ∈ sphereVerts q R ↔ IsTreeVertex q v ∧ v.length = R
  | 0, v => by
      simp [sphereVerts]; rintro rfl; simp [IsTreeVertex]
  | 1, v => by
      simp only [sphereVerts, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩; simp [IsTreeVertex, ha]
      · rintro ⟨h1, h2⟩
        match v, h2 with
        | [a], _ => exact ⟨a, h1.1, rfl⟩
  | R+2, v => by
      simp only [sphereVerts, List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨w, hw, c, hc, rfl⟩
        rw [sphere_mem q (R+1) w] at hw
        have hne : w ≠ [] := by intro h; simp [h] at hw
        refine ⟨(tree_snoc q w hne c).2 ⟨hw.1, hc⟩, by simp [hw.2]⟩
      · rintro ⟨h1, h2⟩
        rcases List.eq_nil_or_concat v with h | ⟨w, c, rfl⟩
        · simp [h] at h2
        · simp only [List.concat_eq_append] at h1 h2 ⊢
          have hlen : w.length = R + 1 := by simp at h2; omega
          have hne : w ≠ [] := by intro h; simp [h] at hlen
          have := (tree_snoc q w hne c).1 h1
          exact ⟨w, (sphere_mem q (R+1) w).2 ⟨this.1, hlen⟩, c, this.2, rfl⟩

lemma len_aux (q : Nat) (l : List (List Nat)) :
    (l.flatMap (fun v => (List.range q).map (fun c => v ++ [c]))).length = l.length * q := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]; ring

lemma sphere_len (q : Nat) : ∀ R, 1 ≤ R → (sphereVerts q R).length = (q + 1) * q ^ (R - 1)
  | 0, h => by omega
  | 1, _ => by simp [sphereVerts]
  | R+2, _ => by
      rw [sphereVerts, len_aux, sphere_len q (R+1) (by omega)]
      simp [pow_succ]; ring

lemma natFact_eq : ∀ n, natFact n = Nat.factorial n
  | 0 => rfl
  | n+1 => by simp [natFact, natFact_eq n, Nat.factorial_succ]

theorem part3c : ∀ p R : Nat, 2 ≤ p → 2 ≤ R → p ^ 3 < (natFact p) ^ (sphereVerts p R).length := by
  intro p R hp hR
  rw [sphere_len p R (by omega), natFact_eq]
  have h1 : p ≤ p.factorial := Nat.self_le_factorial p
  have h2 : 2 ≤ p.factorial := le_trans hp h1
  have hlen : 4 ≤ (p + 1) * p ^ (R - 1) := by
    have : 2 ≤ p ^ (R - 1) := le_trans hp (Nat.le_self_pow (by omega) p)
    nlinarith
  have hp3 : 0 < p ^ 3 := by positivity
  calc p ^ 3 < p ^ 3 * 2 := by omega
    _ ≤ p.factorial ^ 3 * p.factorial := Nat.mul_le_mul (Nat.pow_le_pow_left h1 3) h2
    _ = p.factorial ^ 4 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hlen

theorem part3d : ∀ p : Nat, 5 ≤ p → p * (p * p - 1) < natFact (p + 1) := by
  intro p hp
  rw [natFact_eq]
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  have : 2 ≤ m.factorial := by
    have := Nat.self_le_factorial m; omega
  have e : (m + 2) * (m + 2) - 1 = (m + 3) * (m + 1) := by
    have : 1 ≤ (m+2)*(m+2) := by nlinarith
    zify [this]; ring
  rw [e]
  have hpos : 0 < (m + 2 + 1) * ((m + 1 + 1) * (m + 1)) := by positivity
  nlinarith

theorem part4a : ∀ σ : Rat → Rat,
      σ 0 = 0 → σ 1 = 1 →
      (∀ x y : Rat, σ (x + y) = σ x + σ y) →
      (∀ x y : Rat, σ (x * y) = σ x * σ y) →
      ∀ x : Rat, σ x = x := by
  intro σ h0 h1 hadd hmul x
  let f : ℚ →+* ℚ := { toFun := σ, map_one' := h1, map_mul' := hmul, map_zero' := h0, map_add' := hadd }
  have := RingHom.ext_rat f (RingHom.id ℚ)
  exact congrArg (fun g : ℚ →+* ℚ => g x) this


lemma foldl_eq (h : Nat → Int) : ∀ m (a : Int),
    List.foldl (fun acc i => acc + h i) a (List.range m) = a + ∑ i ∈ Finset.range m, h i
  | 0, a => by simp
  | m+1, a => by
      rw [List.range_succ, List.foldl_append, foldl_eq h m a, Finset.sum_range_succ]
      simp [add_assoc]

lemma eqmod_iff (p N : Nat) (f g : Nat → Int) :
    SeriesEqMod p N f g ↔ ∀ n, n < N → ((f n : ZMod p) = (g n : ZMod p)) := by
  simp [SeriesEqMod, ZMod.intCast_eq_intCast_iff']

lemma cast_subst (p k : Nat) (c : Int) (f : Nat → Int) (n : Nat) :
    ((seriesSubst p k c f n : Int) : ZMod p) =
      if n = k then (f k : ZMod p) + (c : ZMod p) * (f 1 : ZMod p) else (f n : ZMod p) := by
  unfold seriesSubst; rw [ZMod.intCast_mod]; split_ifs <;> push_cast <;> rfl

lemma cast_add (p : Nat) (f g : Nat → Int) (n : Nat) :
    ((seriesAdd p f g n : Int) : ZMod p) = (f n : ZMod p) + (g n : ZMod p) := by
  unfold seriesAdd; rw [ZMod.intCast_mod]; push_cast; rfl

lemma cast_mul (p : Nat) (f g : Nat → Int) (n : Nat) :
    ((seriesMul p f g n : Int) : ZMod p) =
      ∑ i ∈ Finset.range (n + 1), (f i : ZMod p) * (g (n - i) : ZMod p) := by
  unfold seriesMul; rw [ZMod.intCast_mod, foldl_eq]; push_cast; simp

theorem part4b : ∀ p k : Nat, 2 ≤ p → 2 ≤ k →
      (∀ f g : Nat → Int,
        SeriesEqMod p (k + 1)
          (seriesSubst p k 1 (seriesAdd p f g))
          (seriesAdd p (seriesSubst p k 1 f) (seriesSubst p k 1 g))) ∧
      (∀ f g : Nat → Int,
        SeriesEqMod p (k + 1)
          (seriesSubst p k 1 (seriesMul p f g))
          (seriesMul p (seriesSubst p k 1 f) (seriesSubst p k 1 g))) ∧
      (∀ f : Nat → Int,
        SeriesEqMod p (k + 1) (seriesSubst p k (-1) (seriesSubst p k 1 f)) f ∧
        SeriesEqMod p (k + 1) (seriesSubst p k 1 (seriesSubst p k (-1) f)) f) ∧
      (∀ f : Nat → Int, SeriesEqMod p k (seriesSubst p k 1 f) f) ∧
      ¬ SeriesEqMod p (k + 1) (seriesSubst p k 1 seriesT) seriesT := by
  intro p k hp hk
  have hk1 : (1 : Nat) ≠ k := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f g; rw [eqmod_iff]; intro n hn
    simp only [cast_subst, cast_add, if_neg hk1]
    split_ifs <;> ring
  · intro f g; rw [eqmod_iff]; intro n hn
    simp only [cast_subst, cast_mul]
    split_ifs with h
    · subst h
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ (n := m + 2),
        Finset.sum_range_succ' (n := m + 1)]
      have hmid : ∀ i ∈ Finset.range (m + 1),
          (if i + 1 = m + 2 then (f (m+2) : ZMod p) + ((1:Int) : ZMod p) * (f 1 : ZMod p) else (f (i+1) : ZMod p)) *
          (if m + 2 - (i + 1) = m + 2 then (g (m+2) : ZMod p) + ((1:Int) : ZMod p) * (g 1 : ZMod p) else (g (m + 2 - (i+1)) : ZMod p))
          = (f (i+1) : ZMod p) * (g (m + 2 - (i+1)) : ZMod p) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [if_neg (by omega), if_neg (by omega)]
      rw [Finset.sum_congr rfl hmid]
      simp [Finset.sum_range_succ]
      ring
    · apply Finset.sum_congr rfl
      intro i hi
      simp at hi
      rw [if_neg (by omega), if_neg (by omega)]
  · intro f; constructor
    · rw [eqmod_iff]; intro n hn
      simp only [cast_subst, if_neg hk1]
      split_ifs with h <;> (try subst h) <;> push_cast <;> ring
    · rw [eqmod_iff]; intro n hn
      simp only [cast_subst, if_neg hk1]
      split_ifs with h <;> (try subst h) <;> push_cast <;> ring
  · intro f; rw [eqmod_iff]; intro n hn
    simp only [cast_subst, if_neg (show n ≠ k by omega)]
  · rw [eqmod_iff]; intro h
    have := h k (by omega)
    simp only [cast_subst, if_pos rfl, seriesT, if_neg hk1.symm, if_pos rfl] at this
    have h1 : ((1 : Int) : ZMod p) ≠ 0 := by
      have : Fact (1 < p) := ⟨by omega⟩
      simp
    apply h1; simpa using this


theorem OMA.solution : type_of% @OMA.S_mo_353169.main := by
  refine ⟨part1, part2, sphere_mem, sphere_len, part3c, part3d, part4a, part4b⟩
