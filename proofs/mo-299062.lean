import OMAStatements.S_mo_299062
import Mathlib

open OMA.S_mo_299062

lemma finSumR_eq {R : Type*} [CommRing R] (m : Nat) (f : Nat → R) :
    finSumR m f = ∑ a ∈ Finset.range m, f a := by
  induction m with
  | zero => simp [finSumR]
  | succ m ih => simp [finSumR, ih, Finset.sum_range_succ]

lemma finDot_eq {k : Type*} [CommRing k] : ∀ (n : Nat) (u v : Fin n → k),
    finDot u v = ∑ i, u i * v i := by
  intro n
  induction n with
  | zero => intro u v; simp [finDot]
  | succ n ih => intro u v; simp [finDot, ih, Fin.sum_univ_castSucc]

lemma flat_iff (A : Type) [CommRing A] (pi f : A)
    (h1 : ∀ a : A, pi * a = 0 → a = 0) (h2 : ∀ a : A, f * a = 0 → a = 0) :
    IsFlatQuot pi f ↔ IsNZDModPi pi f := by
  constructor
  · rintro h g ⟨q, hq⟩
    obtain ⟨r, hr⟩ := h q ⟨g, hq.symm⟩
    refine ⟨r, ?_⟩
    have : f * (g - pi * r) = 0 := by
      have : f * g = pi * q := hq
      rw [mul_sub, this, hr]; ring
    have := h2 _ this
    exact sub_eq_zero.mp this
  · rintro h g ⟨q, hq⟩
    obtain ⟨r, hr⟩ := h q ⟨g, hq.symm⟩
    refine ⟨r, ?_⟩
    have : pi * (g - f * r) = 0 := by
      rw [mul_sub]
      have : pi * g = f * q := hq
      rw [this, hr]; ring
    exact sub_eq_zero.mp (h1 _ this)

lemma nf_comm {k : Type} [CommRing k] (f g : NodeFiber k) : nfMul f g = nfMul g f := by
  have key : ∀ (F G : Nat → k) (i : Nat),
      finSumR i (fun a => F a * G (i - 1 - a)) = finSumR i (fun a => G a * F (i - 1 - a)) := by
    intro F G i
    rw [finSumR_eq, finSumR_eq]
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro a ha
    have := Finset.mem_range.mp ha
    have e : i - 1 - (i - 1 - a) = a := by omega
    simp only [e]; ring
  unfold nfMul
  congr 1
  · ring
  · funext i; rw [key f.xCoeff g.xCoeff i]; ring
  · funext i; rw [key f.yCoeff g.yCoeff i]; ring

lemma nf_one {k : Type} [CommRing k] (f : NodeFiber k) : nfMul nfOne f = f := by
  cases f
  simp [nfMul, nfOne, finSumR_eq]

lemma nf_dist {k : Type} [CommRing k] (f g h : NodeFiber k) :
    nfMul f (nfAdd g h) = nfAdd (nfMul f g) (nfMul f h) := by
  simp only [nfMul, nfAdd, finSumR_eq, mul_add, Finset.sum_add_distrib]
  congr 1
  · funext i; ring
  · funext i; ring

lemma nf_xy {k : Type} [CommRing k] : nfMul (nfX (k := k)) nfY = nfZero := by
  simp [nfMul, nfX, nfY, nfZero, finSumR_eq]

lemma lin_mul_x {k : Type} [CommRing k] (a b : k) (g : NodeFiber k) (i : Nat) :
    (nfMul (linSection a b) g).xCoeff (i+1) = a * g.xCoeff i := by
  simp [nfMul, linSection, finSumR_eq, Finset.sum_range_succ']

lemma lin_mul_y {k : Type} [CommRing k] (a b : k) (g : NodeFiber k) (i : Nat) :
    (nfMul (linSection a b) g).yCoeff (i+1) = b * g.yCoeff i := by
  simp [nfMul, linSection, finSumR_eq, Finset.sum_range_succ']

lemma lin_mul_x0 {k : Type} [CommRing k] (a b : k) (g : NodeFiber k) :
    (nfMul (linSection a b) g).xCoeff 0 = a * g.const := by
  simp [nfMul, linSection, finSumR_eq]

lemma lin_mul_y0 {k : Type} [CommRing k] (a b : k) (g : NodeFiber k) :
    (nfMul (linSection a b) g).yCoeff 0 = b * g.const := by
  simp [nfMul, linSection, finSumR_eq]

lemma lin_iff (k : Type) [Field k] (a b : k) :
    (∀ g : NodeFiber k, nfMul (linSection a b) g = nfZero → g = nfZero) ↔ (a ≠ 0 ∧ b ≠ 0) := by
  constructor
  · intro H
    constructor
    · intro ha
      subst ha
      have := H nfX (by
        simp [nfMul, linSection, nfX, nfZero, finSumR_eq])
      have h2 := congrArg NodeFiber.xCoeff this
      have := congrFun h2 0
      simp [nfX, nfZero] at this
    · intro hb
      subst hb
      have := H nfY (by
        simp [nfMul, linSection, nfY, nfZero, finSumR_eq])
      have h2 := congrArg NodeFiber.yCoeff this
      have := congrFun h2 0
      simp [nfY, nfZero] at this
  · rintro ⟨ha, hb⟩ g hg
    have hx := congrArg NodeFiber.xCoeff hg
    have hy := congrArg NodeFiber.yCoeff hg
    have c1 : g.const = 0 := by
      have := congrFun hx 0
      rw [lin_mul_x0] at this
      simpa [nfZero, ha] using this
    have c2 : g.xCoeff = fun _ => 0 := by
      funext i
      have := congrFun hx (i+1)
      rw [lin_mul_x] at this
      simpa [nfZero, ha] using this
    have c3 : g.yCoeff = fun _ => 0 := by
      funext i
      have := congrFun hy (i+1)
      rw [lin_mul_y] at this
      simpa [nfZero, hb] using this
    cases g
    simp_all [nfZero]

lemma part3 (k : Type) [Field k] (n : Nat) (c : Fin (n + 2) → k)
    (h : ∃ i : Fin (n + 2), c i ≠ 0) :
    ∃ x : Fin (n + 2) → k, (∃ j : Fin (n + 2), x j ≠ 0) ∧ finDot c x = 0 := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ : ∃ j : Fin (n+2), j ≠ i := by
    by_cases h0 : i = 0
    · exact ⟨1, by subst h0; simp⟩
    · exact ⟨0, fun h => h0 h.symm⟩
  refine ⟨fun m => if m = j then c i else if m = i then - c j else 0, ⟨j, by simpa using hi⟩, ?_⟩
  rw [finDot_eq]
  rw [Finset.sum_eq_add j i hj (by intro m _ hm; simp [hm.1, hm.2]) (by simp) (by simp)]
  simp [hj, Ne.symm hj]
  ring

lemma part4 (k : Type) [Field k] [DecidableEq k] (seq : Nat → k)
    (hs : ∀ i j : Nat, seq i = seq j → i = j) (n : Nat) (ls : List (Fin n → k))
    (h : ∀ l ∈ ls, ∃ v : Fin n → k, finDot l v ≠ 0) :
    ∃ w : Fin n → k, ∀ l ∈ ls, finDot l w ≠ 0 := by
  classical
  have : Infinite k := Infinite.of_injective seq (fun i j e => hs i j e)
  let T := {l // l ∈ ls}
  haveI : Finite T := (List.finite_toSet ls).to_subtype
  let p : T → Subspace k (Fin n → k) := fun l =>
    LinearMap.ker (∑ i : Fin n, (l.1 i) • (LinearMap.proj i : (Fin n → k) →ₗ[k] k))
  by_contra hc
  push_neg at hc
  have hcov : ⋃ l, (p l : Set (Fin n → k)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    obtain ⟨l, hl, hw⟩ := hc w
    refine Set.mem_iUnion.mpr ⟨⟨l, hl⟩, ?_⟩
    rw [finDot_eq] at hw
    simp [p, hw]
  obtain ⟨l, hl⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  obtain ⟨v, hv⟩ := h l.1 l.2
  have : v ∈ p l := by rw [hl]; trivial
  rw [finDot_eq] at hv
  apply hv
  simpa [p] using this

theorem OMA.solution : type_of% @OMA.S_mo_299062.main := by
  refine ⟨fun A _ pi f h1 h2 => flat_iff A pi f h1 h2, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k _ f g h
    exact ⟨nf_comm f g, nf_one f, nf_dist f g h, nf_xy⟩
  · intro k _ a b
    exact lin_iff k a b
  · intro k _
    refine ⟨?_, ?_⟩
    · by_contra hc
      push_neg at hc
      have := (lin_iff k 1 0).mp (fun g hg => by
        by_contra hne
        exact hc g hne hg)
      exact this.2 rfl
    · exact fun g hg => (lin_iff k 1 1).mpr ⟨one_ne_zero, one_ne_zero⟩ g hg
  · intro k _ n c h
    exact part3 k n c h
  · intro k _ _ seq hs n ls h
    exact part4 k seq hs n ls h
