import OMAStatements.S_mo_262820
import Mathlib

-- Problem: # mo-262820: Relating Inflation Maps from Spectral Sequences in Lower and Higher Dimensions
-- Upstream: formal-conjectures statements/mo-262820.lean:0 (declaration OMA.S_mo_262820.main)
open OMA.S_mo_262820 Finset

namespace X

def faceN {G : Type} (mulG : G → G → G) (n i : ℕ) (g : Fin (n + 1) → G) (j : Fin n) : G :=
  if i = 0 then
    g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
  else if j.1 + 1 < i then
    g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩
  else if j.1 + 1 = i then
    mulG (g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩)
         (g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
  else
    g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩

lemma barFace_eq {G : Type} (mulG : G → G → G) (n : ℕ) (i : Fin (n+2)) (g : Fin (n + 1) → G) :
    barFace mulG n i g = faceN mulG n i.1 g := rfl

lemma faceN_lt {G : Type} (mulG : G → G → G) (n i k : ℕ) (g : Fin (n + 1) → G) (hk : k < n)
    (h : k + 1 < i) : faceN mulG n i g ⟨k, hk⟩ = g ⟨k, by omega⟩ := by
  unfold faceN; dsimp only; rw [if_neg (by omega), if_pos h]

lemma faceN_eq {G : Type} (mulG : G → G → G) (n i k : ℕ) (g : Fin (n + 1) → G) (hk : k < n)
    (h : k + 1 = i) : faceN mulG n i g ⟨k, hk⟩ = mulG (g ⟨k, by omega⟩) (g ⟨k+1, by omega⟩) := by
  unfold faceN; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos h]

lemma faceN_gt {G : Type} (mulG : G → G → G) (n i k : ℕ) (g : Fin (n + 1) → G) (hk : k < n)
    (h : i < k + 1) : faceN mulG n i g ⟨k, hk⟩ = g ⟨k + 1, by omega⟩ := by
  unfold faceN; dsimp only
  by_cases h0 : i = 0
  · rw [if_pos h0]
  · rw [if_neg h0, if_neg (by omega), if_neg (by omega)]

lemma face_face {G : Type} (mulG : G → G → G) (hA : ∀ x y w, mulG (mulG x y) w = mulG x (mulG y w))
    (n i j : ℕ) (hji : j < i) (g : Fin (n + 2) → G) :
    faceN mulG n j (faceN mulG (n+1) i g) = faceN mulG n (i-1) (faceN mulG (n+1) j g) := by
  funext k
  obtain ⟨k, hk⟩ := k
  rcases lt_trichotomy (k+1) j with h1 | h1 | h1 <;>
  rcases lt_trichotomy (k+1+1) i with h2 | h2 | h2 <;>
  simp (disch := omega) only [faceN_lt, faceN_eq, faceN_gt] <;> first | rfl | exact hA _ _ _ | exact (hA _ _ _).symm | omega

abbrev toACG {M : Type} (z : M) (add : M → M → M) (neg : M → M)
    (h : IsAbGroup M z add neg) : AddCommGroup M :=
  letI : Zero M := ⟨z⟩
  letI : Add M := ⟨add⟩
  letI : Neg M := ⟨neg⟩
  { add_assoc := h.1
    zero_add := h.2.2.1
    add_zero := fun x => by
      show add x z = x
      rw [h.2.1]; exact h.2.2.1 x
    add_comm := h.2.1
    neg_add_cancel := h.2.2.2
    nsmul := nsmulRec
    zsmul := zsmulRec
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl }

lemma finSum_eq {M : Type} [AddCommMonoid M] : ∀ {m : ℕ} (f : Fin m → M),
    finSum (0 : M) (· + ·) f = ∑ i, f i
  | 0, f => by simp [finSum]
  | m + 1, f => by
    rw [Fin.sum_univ_succ, finSum, finSum_eq]
    rfl

lemma altSign_eq {M : Type} [AddCommGroup M] (k : ℕ) (x : M) :
    altSign Neg.neg k x = (-1 : ℤ) ^ k • x := by
  unfold altSign
  rcases Nat.even_or_odd k with h | h
  · have : k % 2 = 0 := Nat.even_iff.mp h
    simp [this, h.neg_one_pow]
  · have : k % 2 = 1 := Nat.odd_iff.mp h
    simp [this, h.neg_one_pow]

lemma cob_eq {G M : Type} [AddCommGroup M] (mulG : G → G → G) (n : ℕ) (f : Cochain G M n)
    (g : Fin (n + 1) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg n f g =
      ∑ i ∈ range (n + 2), (-1 : ℤ) ^ i • f (faceN mulG n i g) := by
  unfold coboundary
  rw [finSum_eq]
  simp only [altSign_eq, barFace_eq]
  exact Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i • f (faceN mulG n i g)) (n + 2)

theorem d_sq {G M : Type} [AddCommGroup M] (mulG : G → G → G)
    (hA : ∀ x y w, mulG (mulG x y) w = mulG x (mulG y w)) (n : ℕ) (f : Cochain G M n)
    (g : Fin (n + 2) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg (n + 1)
      (coboundary mulG (0 : M) (· + ·) Neg.neg n f) g = 0 := by
  rw [cob_eq]
  simp_rw [cob_eq, Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Finset.sum_product' (f := fun i j => (-1 : ℤ) ^ (i + j) •
      f (faceN mulG n j (faceN mulG (n + 1) i g)))]
  refine Finset.sum_involution (fun p _ => if p.2 < p.1 then (p.2, p.1 - 1) else (p.2 + 1, p.1))
    ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [mem_product, mem_range] at hp
    try dsimp only
    split_ifs with h
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [face_face mulG hA n _ _ h, show j + (i' + 1 - 1) = i' + j by omega,
        show i' + 1 - 1 = i' by omega, show i' + 1 + j = (i' + j) + 1 by omega, pow_succ]
      simp
    · rw [face_face mulG hA n (j + 1) i (by omega),
        show j + 1 + i = (i + j) + 1 by omega, show j + 1 - 1 = j by omega, pow_succ]
      simp
  · rintro ⟨i, j⟩ hp _
    try dsimp only
    split_ifs with h <;> simp [Prod.ext_iff] <;> omega
  · rintro ⟨i, j⟩ hp
    simp only [mem_product, mem_range] at hp ⊢
    try dsimp only
    split_ifs with h <;> simp <;> omega
  · rintro ⟨i, j⟩ hp
    try dsimp only
    split_ifs with h h' h' <;> simp [Prod.ext_iff] <;> omega

lemma T1a {G : Type} (mulG : G → G → G) (p q i : ℕ) (hi : i < p + 1) (g : Fin (p + q + 1) → G) :
    takeTuple p q (faceN mulG (p + q) i g) =
      faceN mulG p i (takeTuple (p + 1) q (fun j => g ⟨j.1, by omega⟩)) := by
  funext ⟨k, hk⟩
  simp only [takeTuple]
  rcases lt_trichotomy (k+1) i with h | h | h <;>
    simp (disch := omega) only [faceN_lt, faceN_eq, faceN_gt] <;> rfl

lemma T1b {G : Type} (mulG : G → G → G) (p q i : ℕ) (hi : i < p + 1) (g : Fin (p + q + 1) → G) :
    dropTuple p q (faceN mulG (p + q) i g) =
      dropTuple (p + 1) q (fun j => g ⟨j.1, by omega⟩) := by
  funext ⟨k, hk⟩
  simp only [dropTuple]
  rw [faceN_gt _ _ _ _ _ _ (by omega)]
  congr 1; apply Fin.ext; simp; omega

lemma T2a {G : Type} (mulG : G → G → G) (p q j : ℕ) (g : Fin (p + q + 1) → G) :
    takeTuple p q (faceN mulG (p + q) (p + 1 + j) g) = takeTuple p (q + 1) g := by
  funext ⟨k, hk⟩
  simp only [takeTuple]
  rw [faceN_lt _ _ _ _ _ _ (by omega)]

lemma T2b {G : Type} (mulG : G → G → G) (p q j : ℕ) (g : Fin (p + q + 1) → G) :
    dropTuple p q (faceN mulG (p + q) (p + 1 + j) g) =
      faceN mulG q (j + 1) (dropTuple p (q + 1) g) := by
  funext ⟨k, hk⟩
  simp only [dropTuple]
  rcases lt_trichotomy (k+1) (j+1) with h | h | h
  · rw [faceN_lt _ _ _ _ _ _ (by omega), faceN_lt _ _ _ _ _ _ h]; rfl
  · rw [faceN_eq _ _ _ _ _ _ (by omega), faceN_eq _ _ _ _ _ _ h]; rfl
  · rw [faceN_gt _ _ _ _ _ _ (by omega), faceN_gt _ _ _ _ _ _ h]; rfl

lemma T3a {G : Type} (mulG : G → G → G) (p q : ℕ) (g : Fin (p + q + 1) → G) :
    faceN mulG p (p + 1) (takeTuple (p + 1) q (fun j => g ⟨j.1, by omega⟩)) =
      takeTuple p (q + 1) g := by
  funext ⟨k, hk⟩
  simp only [takeTuple]
  rw [faceN_lt _ _ _ _ _ _ (by omega)]; rfl

lemma T3b {G : Type} (mulG : G → G → G) (p q : ℕ) (g : Fin (p + q + 1) → G) :
    faceN mulG q 0 (dropTuple p (q + 1) g) =
      dropTuple (p + 1) q (fun j => g ⟨j.1, by omega⟩) := by
  funext ⟨k, hk⟩
  simp only [dropTuple]
  rw [faceN_gt _ _ _ _ _ _ (by omega)]
  show g _ = g _
  congr 1; apply Fin.ext; simp; omega

theorem leib {G A B M : Type} [AddCommGroup B] [AddCommGroup M] (mulG : G → G → G)
    (pair : A → B → M) (hp : ∀ a b1 b2, pair a (b1 + b2) = pair a b1 + pair a b2)
    (p q : ℕ) (α : Cochain G A p) (β : Cochain G B q) (g : Fin (p + q + 1) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg (p + q) (cupProd pair p q α β) g =
      coboundary mulG (0 : M) (· + ·) Neg.neg p
        (fun t => pair (α t) (β (dropTuple (p + 1) q (fun j => g ⟨j.1, by omega⟩))))
        (takeTuple (p + 1) q (fun j => g ⟨j.1, by omega⟩)) +
      (-1 : ℤ) ^ p • pair (α (takeTuple p (q + 1) g))
        (coboundary mulG (0 : B) (· + ·) Neg.neg q β (dropTuple p (q + 1) g)) := by
  let φ : B →+ M := AddMonoidHom.mk' (pair (α (takeTuple p (q + 1) g))) (hp _)
  rw [cob_eq, cob_eq, cob_eq]
  change _ = _ + _ • φ (∑ i ∈ range (q + 2), _)
  rw [map_sum]
  simp_rw [map_zsmul]
  rw [show p + q + 2 = (p + 1) + (q + 1) by omega, sum_range_add, sum_range_succ _ (p + 1),
    sum_range_succ' _ (q + 1)]
  have e1 : ∑ i ∈ range (p + 1), (-1 : ℤ) ^ i • cupProd pair p q α β (faceN mulG (p + q) i g) =
      ∑ i ∈ range (p + 1), (-1 : ℤ) ^ i • pair (α (faceN mulG p i
        (takeTuple (p + 1) q (fun j => g ⟨j.1, by omega⟩))))
        (β (dropTuple (p + 1) q (fun j => g ⟨j.1, by omega⟩))) := by
    refine sum_congr rfl (fun i hi => ?_)
    rw [mem_range] at hi
    simp only [cupProd]
    rw [T1a mulG p q i hi g, T1b mulG p q i hi g]
  have e2 : ∑ j ∈ range (q + 1), (-1 : ℤ) ^ (p + 1 + j) •
        cupProd pair p q α β (faceN mulG (p + q) (p + 1 + j) g) =
      (-1 : ℤ) ^ p • ∑ j ∈ range (q + 1), (-1 : ℤ) ^ (j + 1) •
        φ (β (faceN mulG q (j + 1) (dropTuple p (q + 1) g))) := by
    rw [smul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    simp only [cupProd]
    rw [T2a mulG p q j g, T2b mulG p q j g, smul_smul, ← pow_add,
      show p + 1 + j = p + (j + 1) by omega]
    rfl
  rw [e1, e2, T3a, T3b]
  have e3 : φ (β (dropTuple (p + 1) q (fun j => g ⟨j.1, by omega⟩))) =
      pair (α (takeTuple p (q + 1) g)) (β (dropTuple (p + 1) q (fun j => g ⟨j.1, by omega⟩))) := rfl
  rw [e3, pow_succ, smul_add]
  simp only [pow_zero, one_smul, mul_neg, mul_one, neg_smul]
  abel

lemma infl {G Q M : Type} (mulG : G → G → G) (mulQ : Q → Q → Q) (R : G → Q)
    (zM : M) (addM : M → M → M) (negM : M → M) (hR : IsGroupHom mulG mulQ R)
    (n : Nat) (α : Cochain Q M n) (g : Fin (n + 1) → G) :
    coboundary mulG zM addM negM n (infMap R n α) g =
      infMap R (n + 1) (coboundary mulQ zM addM negM n α) g := by
  simp only [coboundary, infMap]
  congr 1; funext i; congr 2; funext j
  simp only [barFace]
  split_ifs <;> first | rfl | exact hR _ _

lemma cob_pair_left {G A B M : Type} [AddCommGroup A] [AddCommGroup M] (mulG : G → G → G)
    (pair : A → B → M) (hp : ∀ a1 a2 b, pair (a1 + a2) b = pair a1 b + pair a2 b)
    (p : ℕ) (α : Cochain G A p) (b : B) (x : Fin (p + 1) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg p (fun t => pair (α t) b) x =
      pair (coboundary mulG (0 : A) (· + ·) Neg.neg p α x) b := by
  let ψ : A →+ M := AddMonoidHom.mk' (fun a => pair a b) (fun a1 a2 => hp a1 a2 b)
  rw [cob_eq, cob_eq]
  change _ = ψ _
  rw [map_sum]
  simp_rw [map_zsmul]
  rfl

lemma pair_zero_right {A B M : Type} [AddCommGroup B] [AddCommGroup M]
    (pair : A → B → M) (hp : ∀ a b1 b2, pair a (b1 + b2) = pair a b1 + pair a b2) (a : A) :
    pair a 0 = 0 := by
  have h := hp a 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

lemma pair_zero_left {A B M : Type} [AddCommGroup A] [AddCommGroup M]
    (pair : A → B → M) (hp : ∀ a1 a2 b, pair (a1 + a2) b = pair a1 b + pair a2 b) (b : B) :
    pair 0 b = 0 := by
  have h := hp 0 0 b
  rw [add_zero] at h
  exact left_eq_add.mp h

lemma cup_cocycle {G A B M : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (mulG : G → G → G) (pair : A → B → M)
    (hp1 : ∀ a1 a2 b, pair (a1 + a2) b = pair a1 b + pair a2 b)
    (hp2 : ∀ a b1 b2, pair a (b1 + b2) = pair a b1 + pair a b2)
    (p q : ℕ) (α : Cochain G A p) (β : Cochain G B q)
    (hα : ∀ g, coboundary mulG (0 : A) (· + ·) Neg.neg p α g = 0)
    (hβ : ∀ g, coboundary mulG (0 : B) (· + ·) Neg.neg q β g = 0) (g : Fin (p + q + 1) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg (p + q) (cupProd pair p q α β) g = 0 := by
  rw [leib mulG pair hp2, cob_pair_left mulG pair hp1, hα, hβ, pair_zero_left pair hp1,
    pair_zero_right pair hp2]
  simp

lemma cup_lift {G A B M : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (mulG : G → G → G) (pair : A → B → M)
    (hp1 : ∀ a1 a2 b, pair (a1 + a2) b = pair a1 b + pair a2 b)
    (hp2 : ∀ a b1 b2, pair a (b1 + b2) = pair a b1 + pair a b2)
    (p : ℕ) (a : Cochain G A (p + 1)) (c : Cochain G A p)
    (hc : ∀ g, coboundary mulG (0 : A) (· + ·) Neg.neg p c g = a g) (b : Cochain G B 1)
    (hb : ∀ g, coboundary mulG (0 : B) (· + ·) Neg.neg 1 b g = 0) (g : Fin (p + 1 + 1) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg (p + 1) (cupProd pair p 1 c b) g =
      cupProd pair (p + 1) 1 a b g := by
  rw [leib mulG pair hp2, cob_pair_left mulG pair hp1, hc, hb, pair_zero_right pair hp2]
  simp only [smul_zero, add_zero]
  rfl

theorem P1a : ∀ (G : Type) (eG : G) (mulG : G → G → G) (invG : G → G)
       (M : Type) (zM : M) (addM : M → M → M) (negM : M → M),
       IsGroup G eG mulG invG →
       IsAbGroup M zM addM negM →
       ∀ (n : Nat) (f : Cochain G M n) (g : Fin (n + 2) → G),
         coboundary mulG zM addM negM (n + 1) (coboundary mulG zM addM negM n f) g = zM := by
  intro G eG mulG invG M zM addM negM hG hM n f g
  letI := toACG zM addM negM hM
  exact d_sq mulG hG.1 n f g

theorem P1b : ∀ (G Q : Type) (mulG : G → G → G) (mulQ : Q → Q → Q) (R : G → Q)
       (M : Type) (zM : M) (addM : M → M → M) (negM : M → M),
       IsGroupHom mulG mulQ R →
       (∀ (n : Nat) (α : Cochain Q M n) (g : Fin (n + 1) → G),
         coboundary mulG zM addM negM n (infMap R n α) g =
         infMap R (n + 1) (coboundary mulQ zM addM negM n α) g) ∧
       (∀ (n : Nat) (α : Cochain Q M n),
         IsCocycle mulQ zM addM negM n α → IsCocycle mulG zM addM negM n (infMap R n α)) ∧
       (∀ (n : Nat) (α : Cochain Q M n),
         IsCoboundary mulQ zM addM negM n α → IsCoboundary mulG zM addM negM n (infMap R n α)) := by
  intro G Q mulG mulQ R M zM addM negM hR
  refine ⟨infl mulG mulQ R zM addM negM hR, ?_, ?_⟩
  · intro n α h g
    rw [infl mulG mulQ R zM addM negM hR]
    exact h _
  · intro n α h
    cases n with
    | zero => intro g; exact h _
    | succ k =>
      obtain ⟨c, hc⟩ := h
      exact ⟨infMap R k c, fun g => by rw [infl mulG mulQ R zM addM negM hR]; exact hc _⟩

theorem P2L : ∀ (G : Type) (eG : G) (mulG : G → G → G) (invG : G → G)
       (A B M : Type) (zA : A) (addA : A → A → A) (negA : A → A)
       (zB : B) (addB : B → B → B) (negB : B → B)
       (zM : M) (addM : M → M → M) (negM : M → M) (pair : A → B → M),
       IsGroup G eG mulG invG →
       IsAbGroup A zA addA negA →
       IsAbGroup B zB addB negB →
       IsAbGroup M zM addM negM →
       IsBilinearPairing addA addB addM pair →
       ∀ (p q : Nat) (α : Cochain G A p) (β : Cochain G B q) (g : Fin (p + q + 1) → G),
         coboundary mulG zM addM negM (p + q) (cupProd pair p q α β) g =
           addM (cupProd pair (p + 1) q (coboundary mulG zA addA negA p α) β (fun i => g ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.add_right_comm p 1 q)⟩))
                (altSign negM p (cupProd pair p (q + 1) α (coboundary mulG zB addB negB q β) g)) := by
  intro G eG mulG invG A B M zA addA negA zB addB negB zM addM negM pair hG hA hB hM hP p q α β g
  letI := toACG zA addA negA hA
  letI := toACG zB addB negB hB
  letI := toACG zM addM negM hM
  refine (leib mulG pair hP.2 p q α β g).trans ?_
  rw [cob_pair_left mulG pair hP.1]
  rw [show altSign negM p = fun x => (-1 : ℤ) ^ p • x from funext (altSign_eq p)]
  rfl

theorem P2Q : ∀ (G Q : Type) (eG : G) (mulG : G → G → G) (invG : G → G)
       (eQ : Q) (mulQ : Q → Q → Q) (invQ : Q → Q) (R : G → Q)
       (A B M : Type) (zA : A) (addA : A → A → A) (negA : A → A)
       (zB : B) (addB : B → B → B) (negB : B → B)
       (zM : M) (addM : M → M → M) (negM : M → M) (pair : A → B → M),
       IsGroup G eG mulG invG →
       IsGroup Q eQ mulQ invQ →
       IsGroupHom mulG mulQ R →
       IsAbGroup A zA addA negA →
       IsAbGroup B zB addB negB →
       IsAbGroup M zM addM negM →
       IsBilinearPairing addA addB addM pair →
       ∀ (D : Nat) (α : Cochain Q A (D + 1)) (β : Cochain Q B 1),
         IsCocycle mulQ zA addA negA (D + 1) α →
         IsCocycle mulQ zB addB negB 1 β →
         IsCoboundary mulG zA addA negA (D + 1) (infMap R (D + 1) α) →
         IsCocycle mulQ zM addM negM (D + 1 + 1) (cupProd pair (D + 1) 1 α β) ∧
         IsCoboundary mulG zM addM negM (D + 1 + 1) (infMap R (D + 1 + 1) (cupProd pair (D + 1) 1 α β)) := by
  intro G Q eG mulG invG eQ mulQ invQ R A B M zA addA negA zB addB negB zM addM negM pair
    hG hQ hR hA hB hM hP D α β hα hβ hc
  letI := toACG zA addA negA hA
  letI := toACG zB addB negB hB
  letI := toACG zM addM negM hM
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun g => cup_cocycle mulQ pair hP.1 hP.2 (D + 1) 1 α β hα hβ g,
    ⟨cupProd pair D 1 c (infMap R 1 β), fun g => ?_⟩⟩
  exact cup_lift mulG pair hP.1 hP.2 D (infMap R (D + 1) α) c hc (infMap R 1 β)
    (fun g => by rw [infl mulG mulQ R _ _ _ hR]; exact hβ _) g

theorem P2P : ∀ (G Q G0 Q0 : Type) (eG : G) (mulG : G → G → G) (invG : G → G)
       (eQ : Q) (mulQ : Q → Q → Q) (invQ : Q → Q)
       (eG0 : G0) (mulG0 : G0 → G0 → G0) (invG0 : G0 → G0)
       (eQ0 : Q0) (mulQ0 : Q0 → Q0 → Q0) (invQ0 : Q0 → Q0)
       (R : G → Q) (R0 : G0 → Q0)
       (A B M : Type) (zA : A) (addA : A → A → A) (negA : A → A)
       (zB : B) (addB : B → B → B) (negB : B → B)
       (zM : M) (addM : M → M → M) (negM : M → M) (pair : A → B → M),
       IsGroup G eG mulG invG →
       IsGroup Q eQ mulQ invQ →
       IsGroup G0 eG0 mulG0 invG0 →
       IsGroup Q0 eQ0 mulQ0 invQ0 →
       IsGroupHom mulG mulQ R →
       IsGroupHom mulG0 mulQ0 R0 →
       IsAbGroup A zA addA negA →
       IsAbGroup B zB addB negB →
       IsAbGroup M zM addM negM →
       IsBilinearPairing addA addB addM pair →
       ∀ (D : Nat) (α : Cochain Q A (D + 1)) (β : Cochain Q0 B 1),
         IsCocycle mulQ zA addA negA (D + 1) α →
         IsCocycle mulQ0 zB addB negB 1 β →
         IsCoboundary mulG zA addA negA (D + 1) (infMap R (D + 1) α) →
         let α' := cupProd pair (D + 1) 1 (infMap Prod.fst (D + 1) α) (infMap Prod.snd 1 β)
         IsCocycle (prodMul mulQ mulQ0) zM addM negM (D + 1 + 1) α' ∧
         IsCoboundary (prodMul mulG mulG0) zM addM negM (D + 1 + 1)
           (infMap (prodHom R R0) (D + 1 + 1) α') := by
  intro G Q G0 Q0 eG mulG invG eQ mulQ invQ eG0 mulG0 invG0 eQ0 mulQ0 invQ0 R R0
    A B M zA addA negA zB addB negB zM addM negM pair
    hG hQ hG0 hQ0 hR hR0 hA hB hM hP D α β hα hβ hc
  letI := toACG zA addA negA hA
  letI := toACG zB addB negB hB
  letI := toACG zM addM negM hM
  obtain ⟨c, hc⟩ := hc
  intro α'
  have hRR : IsGroupHom (prodMul mulG mulG0) (prodMul mulQ mulQ0) (prodHom R R0) :=
    fun x y => Prod.ext (hR _ _) (hR0 _ _)
  refine ⟨fun g => cup_cocycle (prodMul mulQ mulQ0) pair hP.1 hP.2 (D + 1) 1
    (infMap Prod.fst (D + 1) α) (infMap Prod.snd 1 β)
    (fun g => by rw [infl (prodMul mulQ mulQ0) mulQ Prod.fst _ _ _ (fun x y => rfl)]; exact hα _)
    (fun g => by rw [infl (prodMul mulQ mulQ0) mulQ0 Prod.snd _ _ _ (fun x y => rfl)]; exact hβ _) g,
    ⟨cupProd pair D 1 (infMap Prod.fst D c) (infMap (prodHom R R0) 1 (infMap Prod.snd 1 β)),
      fun g => ?_⟩⟩
  refine cup_lift (prodMul mulG mulG0) pair hP.1 hP.2 D
    (infMap (prodHom R R0) (D + 1) (infMap Prod.fst (D + 1) α)) (infMap Prod.fst D c)
    (fun g => by rw [infl (prodMul mulG mulG0) mulG Prod.fst _ _ _ (fun x y => rfl)]; exact hc _)
    _ (fun g => ?_) g
  rw [infl (prodMul mulG mulG0) (prodMul mulQ mulQ0) (prodHom R R0) _ _ _ hRR]
  simp only [infMap]
  rw [infl (prodMul mulQ mulQ0) mulQ0 Prod.snd _ _ _ (fun x y => rfl)]
  exact hβ _


def P2 {Q : Type} (x y : Q) : Fin 2 → Q := fun i => if i.1 == 0 then x else y

lemma ev2 {Q : Type} (f : Fin 2 → Q) : f = P2 (f 0) (f 1) := by
  funext ⟨k, hk⟩
  interval_cases k <;> rfl

lemma coc2 {Q N : Type} [AddCommGroup N] (mulQ : Q → Q → Q) (e : Cochain Q N 2)
    (he : ∀ g, coboundary mulQ (0 : N) (· + ·) Neg.neg 2 e g = 0) (a b c : Q) :
    e (P2 b c) - e (P2 (mulQ a b) c) + e (P2 a (mulQ b c)) - e (P2 a b) = 0 := by
  have h := he (fun i => if i.1 = 0 then a else if i.1 = 1 then b else c)
  rw [cob_eq] at h
  simp only [sum_range_succ, sum_range_zero] at h
  rw [ev2 (faceN _ _ 0 _), ev2 (faceN _ _ 1 _), ev2 (faceN _ _ 2 _), ev2 (faceN _ _ 3 _)] at h
  simp [faceN] at h
  rw [← h]
  abel

lemma extGroup (Q N : Type) (eQ : Q) (mulQ : Q → Q → Q) (invQ : Q → Q)
    (zN : N) (addN : N → N → N) (negN : N → N) (e : Cochain Q N 2)
    (hQ : IsGroup Q eQ mulQ invQ) (hN : IsAbGroup N zN addN negN)
    (he : IsNorm2Cocycle eQ mulQ zN addN negN e) :
    IsGroup (N × Q) (zN, eQ) (extMul mulQ addN e) (extInv invQ addN negN e) := by
  letI := toACG zN addN negN hN
  obtain ⟨hc, hl, hr⟩ := he
  have key := coc2 mulQ e hc
  obtain ⟨hA, h1l, h1r, hil, hir⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y w
    refine Prod.ext ?_ (hA _ _ _)
    show x.1 + y.1 + e (P2 x.2 y.2) + w.1 + e (P2 (mulQ x.2 y.2) w.2) =
      x.1 + (y.1 + w.1 + e (P2 y.2 w.2)) + e (P2 x.2 (mulQ y.2 w.2))
    have k := key x.2 y.2 w.2
    rw [← sub_eq_zero, ← neg_eq_zero, ← k]
    abel
  · intro x
    refine Prod.ext ?_ (h1l _)
    show (0 : N) + x.1 + e (P2 eQ x.2) = x.1
    rw [show e (P2 eQ x.2) = 0 from hl x.2]; abel
  · intro x
    refine Prod.ext ?_ (h1r _)
    show x.1 + (0 : N) + e (P2 x.2 eQ) = x.1
    rw [show e (P2 x.2 eQ) = 0 from hr x.2]; abel
  · intro x
    refine Prod.ext ?_ (hil _)
    show (-x.1 + -e (P2 x.2 (invQ x.2))) + x.1 + e (P2 (invQ x.2) x.2) = (0 : N)
    have k := key x.2 (invQ x.2) x.2
    rw [hir, hil, show e (P2 eQ x.2) = 0 from hl x.2, show e (P2 x.2 eQ) = 0 from hr x.2] at k
    rw [sub_zero, add_zero, sub_eq_zero] at k
    rw [k]
    abel
  · intro x
    refine Prod.ext ?_ (hir _)
    show x.1 + (-x.1 + -e (P2 x.2 (invQ x.2))) + e (P2 x.2 (invQ x.2)) = (0 : N)
    abel

lemma extCob {Q N : Type} [AddCommGroup N] (mulQ : Q → Q → Q) (e : Cochain Q N 2)
    (g : Fin 2 → N × Q) :
    coboundary (extMul mulQ (· + ·) e) (0 : N) (· + ·) Neg.neg 1 (fun g => -(g 0).1) g =
      infMap Prod.snd 2 e g := by
  rw [cob_eq]
  simp only [sum_range_succ, sum_range_zero]
  have f0 : faceN (extMul mulQ (· + ·) e) 1 0 g 0 = g 1 := rfl
  have f1 : faceN (extMul mulQ (· + ·) e) 1 1 g 0 = extMul mulQ (· + ·) e (g 0) (g 1) := rfl
  have f2 : faceN (extMul mulQ (· + ·) e) 1 2 g 0 = g 0 := rfl
  have f3 : (extMul mulQ (· + ·) e (g 0) (g 1)).1 = (g 0).1 + (g 1).1 + e (P2 (g 0).2 (g 1).2) :=
    rfl
  have f4 : infMap Prod.snd 2 e g = e (P2 (g 0).2 (g 1).2) := by
    show e (fun i => (g i).2) = _
    rw [ev2 (fun i => (g i).2)]
  rw [f0, f1, f2, f3, f4]
  simp only [pow_zero, pow_one, one_smul, neg_smul, zero_add]
  abel

lemma cob_smul {G M : Type} [AddCommGroup M] (mulG : G → G → G) (n : ℕ) (z : ℤ)
    (f : Cochain G M n) (g : Fin (n + 1) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg n (fun t => z • f t) g =
      z • coboundary mulG (0 : M) (· + ·) Neg.neg n f g := by
  rw [cob_eq, cob_eq, smul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [smul_comm]

theorem P3 : ∀ (Q N M : Type) (eQ : Q) (mulQ : Q → Q → Q) (invQ : Q → Q)
       (zN : N) (addN : N → N → N) (negN : N → N)
       (zM : M) (addM : M → M → M) (negM : M → M)
       (e : Cochain Q N 2),
       IsGroup Q eQ mulQ invQ →
       IsAbGroup N zN addN negN →
       IsAbGroup M zM addM negM →
       IsNorm2Cocycle eQ mulQ zN addN negN e →
       IsGroup (N × Q) (zN, eQ) (extMul mulQ addN e) (extInv invQ addN negN e) ∧
       IsGroupHom (extMul mulQ addN e) mulQ Prod.snd ∧
       IsCoboundary (extMul mulQ addN e) zN addN negN 2 (infMap Prod.snd 2 e) ∧
       (∀ (k : Nat) (φ : Cochain Q (AbHom addN addM) k),
         (∀ g n, coboundary mulQ zM addM negM k (fun t => (φ t).1 n) g = zM) →
         IsCocycle mulQ zM addM negM (k + 2) (lhsD2 e k φ) ∧
         IsCoboundary (extMul mulQ addN e) zM addM negM (k + 2)
           (infMap Prod.snd (k + 2) (lhsD2 e k φ))) := by
  intro Q N M eQ mulQ invQ zN addN negN zM addM negM e hQ hN hM he
  letI := toACG zN addN negN hN
  letI := toACG zM addM negM hM
  have hR : IsGroupHom (extMul mulQ addN e) mulQ Prod.snd := fun x y => rfl
  have hp : ∀ (a : AbHom addN addM) (b1 b2 : N),
      evalPairing a (b1 + b2) = evalPairing a b1 + evalPairing a b2 := fun a b1 b2 => a.2 b1 b2
  have hc : ∀ g, coboundary (extMul mulQ addN e) (0 : N) (· + ·) Neg.neg 1
      (fun g => -(g 0).1) g = infMap Prod.snd 2 e g := extCob mulQ e
  refine ⟨extGroup Q N eQ mulQ invQ zN addN negN e hQ hN he, hR, ⟨fun g => -(g 0).1, hc⟩, ?_⟩
  intro k φ hφ
  have hφ' : ∀ g n, coboundary mulQ (0 : M) (· + ·) Neg.neg k (fun t => (φ t).1 n) g = 0 := hφ
  have he' : ∀ g, coboundary mulQ (0 : N) (· + ·) Neg.neg 2 e g = 0 := he.1
  refine ⟨fun g => ?_, ⟨fun g => (-1 : ℤ) ^ k •
    cupProd evalPairing k 1 (infMap Prod.snd k φ) (fun g => -(g 0).1) g, fun g => ?_⟩⟩
  · refine (leib mulQ evalPairing hp k 2 φ e g).trans ?_
    rw [he', pair_zero_right evalPairing hp]
    simp only [evalPairing]
    rw [hφ']
    simp only [smul_zero, add_zero]
    rfl
  · refine (cob_smul _ _ _ _ g).trans ?_
    rw [leib (extMul mulQ addN e) evalPairing hp k 1 (infMap Prod.snd k φ) _ g, hc]
    have h0 : ∀ (b : N) x, coboundary (extMul mulQ addN e) (0 : M) (· + ·) Neg.neg k
        (fun t => evalPairing (infMap Prod.snd k φ t) b) x = 0 := by
      intro b x
      have := infl (extMul mulQ addN e) mulQ Prod.snd (0 : M) (· + ·) Neg.neg hR k
        (fun t => (φ t).1 b) x
      exact this.trans (hφ' _ _)
    rw [h0, zero_add, smul_smul, ← pow_add, ← two_mul, pow_mul]
    simp only [even_two, Even.neg_pow, one_pow, one_smul]
    rfl

lemma zG : IsGroup Bool false z2Add id := by unfold IsGroup z2Add; decide
lemma zA : IsAbGroup Bool false z2Add id := by unfold IsAbGroup z2Add; decide
lemma zP : IsBilinearPairing z2Add z2Add z2Add (fun a b => a && b) := by
  unfold IsBilinearPairing z2Add; decide
lemma zE : IsCocycle z2Add false z2Add id 2 z2Cocycle2 := by
  unfold IsCocycle; decide
lemma zB : IsCocycle z2Add false z2Add id 1 z2Cocycle1 := by
  unfold IsCocycle; decide
lemma altSign_id (k : ℕ) (x : Bool) : altSign id k x = x := by
  unfold altSign; split <;> rfl

def G2 (a b : Bool) : Fin 2 → Bool := fun i => if i.1 = 0 then a else b
def G3 (a b d : Bool) : Fin 3 → Bool := fun i => if i.1 = 0 then a else if i.1 = 1 then b else d

lemma zEnc : ¬ IsCoboundary z2Add false z2Add id 2 z2Cocycle2 := by
  rintro ⟨c, hc⟩
  obtain ⟨c', hcf⟩ : ∃ c' : Bool → Bool, ∀ f, c f = c' (f 0) :=
    ⟨fun b => c (fun _ => b), fun f => congrArg c (funext fun i => by rw [Subsingleton.elim i 0])⟩
  have h1 := hc (G2 true true)
  have h2 := hc (G2 false false)
  simp [coboundary, finSum, altSign_id, barFace, hcf, G2, z2Cocycle2, z2Add] at h1 h2
  cases hx : c' true <;> cases hy : c' false <;> simp_all

lemma zA3nc : ¬ IsCoboundary z2Add false z2Add id 3
    (cupProd (fun a b => a && b) 2 1 z2Cocycle2 z2Cocycle1) := by
  rintro ⟨c, hc⟩
  obtain ⟨c', hcf⟩ : ∃ c' : Bool → Bool → Bool, ∀ f, c f = c' (f 0) (f 1) :=
    ⟨fun a b => c (P2 a b), fun f => congrArg c (ev2 f)⟩
  have h1 := hc (G3 true true true)
  have h2 := hc (G3 true true false)
  have h3 := hc (G3 true false true)
  have h4 := hc (G3 true false false)
  have h5 := hc (G3 false true true)
  have h6 := hc (G3 false true false)
  have h7 := hc (G3 false false true)
  have h8 := hc (G3 false false false)
  have H := And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4
    (And.intro h5 (And.intro h6 (And.intro h7 h8))))))
  clear h1 h2 h3 h4 h5 h6 h7 h8
  simp only [coboundary, finSum, altSign_id, barFace, hcf, G3, z2Cocycle2, z2Cocycle1, z2Add,
    cupProd, takeTuple, dropTuple] at H
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, reduceIte, Nat.reduceAdd,
    Nat.reduceEqDiff, Nat.lt_irrefl, zero_add, Nat.one_lt_ofNat, Nat.reduceLT] at H
  simp only [Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false] at H
  generalize c' true true = x1 at H
  generalize c' true false = x2 at H
  generalize c' false true = x3 at H
  generalize c' false false = x4 at H
  revert H
  revert x1 x2 x3 x4
  decide

theorem PC : let Gmul := extMul z2Add z2Add z2Cocycle2
     let α3 := cupProd (fun a b => a && b) 2 1 z2Cocycle2 z2Cocycle1
     let α3' := cupProd (fun a b => a && b) 2 1
                  (infMap (Prod.fst : Bool × Bool → Bool) 2 z2Cocycle2)
                  (infMap (Prod.snd : Bool × Bool → Bool) 1 z2Cocycle1)
     IsCocycle z2Add false z2Add id 2 z2Cocycle2 ∧
     ¬ IsCoboundary z2Add false z2Add id 2 z2Cocycle2 ∧
     IsCoboundary Gmul false z2Add id 2 (infMap Prod.snd 2 z2Cocycle2) ∧
     IsCocycle z2Add false z2Add id 3 α3 ∧
     ¬ IsCoboundary z2Add false z2Add id 3 α3 ∧
     IsCoboundary Gmul false z2Add id 3 (infMap Prod.snd 3 α3) ∧
     IsCocycle (prodMul z2Add z2Add) false z2Add id 3 α3' ∧
     ¬ IsCoboundary (prodMul z2Add z2Add) false z2Add id 3 α3' ∧
     IsCoboundary (prodMul Gmul z2Add) false z2Add id 3
       (infMap (prodHom (Prod.snd : Bool × Bool → Bool) id) 3 α3') := by
  intro Gmul α3 α3'
  have nl : ∀ q, z2Cocycle2 (fun i => if i.1 == 0 then false else q) = false := by
    intro q; cases q <;> rfl
  have nr : ∀ q, z2Cocycle2 (fun i => if i.1 == 0 then q else false) = false := by
    intro q; cases q <;> rfl
  obtain ⟨grp, hom, cobE, -⟩ := P3 Bool Bool Bool false z2Add id false z2Add id false z2Add id
    z2Cocycle2 zG zA zA ⟨zE, nl, nr⟩
  obtain ⟨a3c, a3b⟩ := P2Q (Bool × Bool) Bool (false, false) Gmul
    (extInv id z2Add id z2Cocycle2) false z2Add id Prod.snd Bool Bool Bool false z2Add id
    false z2Add id false z2Add id (fun a b => a && b) grp zG hom zA zA zA zP 1 z2Cocycle2
    z2Cocycle1 zE zB cobE
  obtain ⟨a3'c, a3'b⟩ := P2P (Bool × Bool) Bool Bool Bool (false, false) Gmul
    (extInv id z2Add id z2Cocycle2) false z2Add id false z2Add id false z2Add id Prod.snd id
    Bool Bool Bool false z2Add id false z2Add id false z2Add id (fun a b => a && b)
    grp zG zG zG hom (fun _ _ => rfl) zA zA zA zP 1 z2Cocycle2 z2Cocycle1 zE zB cobE
  refine ⟨zE, zEnc, cobE, a3c, zA3nc, a3b, a3'c, ?_, a3'b⟩
  intro h
  apply zA3nc
  exact (P1b Bool (Bool × Bool) z2Add (prodMul z2Add z2Add) (fun t => (t, t)) Bool false z2Add id
    (fun _ _ => rfl)).2.2 3 _ h

end X

theorem OMA.solution : type_of% @OMA.S_mo_262820.main :=
  ⟨X.P1a, X.P1b, fun _ _ _ _ _ _ _ _ _ => rfl, X.P2L, X.P2Q, X.P2P, X.P3, X.PC⟩
