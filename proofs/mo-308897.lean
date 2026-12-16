import OMAStatements.S_mo_308897
import Mathlib

-- Problem: # Picard group of symmetric product of curve
-- Upstream: formal-conjectures statements/mo-308897.lean:0 (declaration OMA.S_mo_308897.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
open OMA.S_mo_308897

lemma perm2 (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

lemma part1 (P E : Type 0) [AddCommGroup P] [Ring E] [StarRing E] :
      (∀ σ τ x, s2Act (P := P) (E := E) (σ * τ) x = s2Act σ (s2Act τ x)) ∧
      (∀ x, s2Act (P := P) (E := E) 1 x = x) ∧
      (∀ σ x y, s2Act (P := P) (E := E) σ (x + y) = s2Act σ x + s2Act σ y) ∧
      Nonempty (s2Invariants P E ≃+ P × selfAdjoint E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ τ x
    rcases perm2 σ with rfl | rfl <;> rcases perm2 τ with rfl | rfl <;>
      simp [s2Act]
  · intro x; simp [s2Act]
  · intro σ x y
    rcases perm2 σ with rfl | rfl <;> simp [s2Act]
  · refine ⟨{ toFun := fun x => (x.1.1, ⟨x.1.2.2, ?_⟩)
              invFun := fun y => ⟨(y.1, y.1, y.2.1), ?_⟩
              left_inv := ?_
              right_inv := ?_
              map_add' := ?_ }⟩
    · have h := x.2 (Equiv.swap 0 1)
      simp [s2Act, Prod.ext_iff] at h
      exact h.2.2
    · intro σ
      rcases perm2 σ with rfl | rfl
      · simp [s2Act]
      · simp [s2Act, y.2.2.star_eq]
    · rintro ⟨⟨a, b, c⟩, h⟩
      have h' := h (Equiv.swap 0 1)
      simp [s2Act, Prod.ext_iff] at h'
      ext <;> simp [h'.1]
    · rintro ⟨a, b⟩; rfl
    · intro x y; rfl

lemma part2 (P E : Type 0) [AddCommGroup P] [Ring E] [StarRing E] :
      Function.Injective (picPullback P E) ∧
      Set.range (picPullback P E) = (s2Invariants P E : Set (P × P × E)) ∧
      (∀ y : P × selfAdjoint E, picNorm P E (picPullback P E y) = y + y) ∧
      (∀ x : P × P × E, picPullback P E (picNorm P E x) = x + s2Act (Equiv.swap 0 1) x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp [picPullback, Prod.ext_iff] at h
    ext <;> simp [h.1, h.2]
  · ext ⟨a, b, c⟩
    constructor
    · rintro ⟨⟨y1, y2⟩, hy⟩
      simp [picPullback, Prod.ext_iff] at hy
      obtain ⟨rfl, rfl, rfl⟩ := hy
      intro σ
      rcases perm2 σ with rfl | rfl
      · simp [s2Act]
      · simp [s2Act, y2.2.star_eq]
    · intro h
      have h' := h (Equiv.swap 0 1)
      simp [s2Act, Prod.ext_iff] at h'
      refine ⟨(a, ⟨c, h'.2.2⟩), ?_⟩
      simp [picPullback, h'.1]
  · rintro ⟨a, b⟩
    ext
    · rfl
    · simp [picNorm, picPullback, b.2.star_eq]
  · rintro ⟨a, b, c⟩
    simp [picNorm, picPullback, s2Act, add_comm]

lemma part3 (k : Type 0) [Field k] (h2 : (2 : k) ≠ 0) :
      (∃ χ₁ χ₂ : Equiv.Perm (Fin 2) →* kˣ, χ₁ ≠ χ₂) ∧
      ∀ ε : kˣ, ε * ε = 1 →
        ∃! χ : Equiv.Perm (Fin 2) →* kˣ, χ (Equiv.swap 0 1) * ε = 1 := by
  have hne : (-1 : kˣ) ≠ 1 := by
    intro h
    have := congrArg (fun u : kˣ => (u : k)) h
    simp at this
    apply h2
    linear_combination -this
  let sg : Equiv.Perm (Fin 2) →* kˣ :=
    (Units.map (Int.castRingHom k : ℤ →* k)).comp Equiv.Perm.sign
  have hsg : sg (Equiv.swap 0 1) = -1 := by
    simp [sg]
  have uniq : ∀ χ₁ χ₂ : Equiv.Perm (Fin 2) →* kˣ,
      χ₁ (Equiv.swap 0 1) = χ₂ (Equiv.swap 0 1) → χ₁ = χ₂ := by
    intro χ₁ χ₂ h
    ext1 σ
    rcases perm2 σ with rfl | rfl
    · simp
    · exact h
  refine ⟨⟨1, sg, ?_⟩, ?_⟩
  · intro h
    have := congrArg (fun χ : Equiv.Perm (Fin 2) →* kˣ => χ (Equiv.swap 0 1)) h
    simp [hsg] at this
    exact hne this.symm
  · intro ε hε
    have hε' : ε = 1 ∨ ε = -1 := by
      have : ((ε : k) - 1) * ((ε : k) + 1) = 0 := by
        have := congrArg (fun u : kˣ => (u : k)) hε
        simp at this
        linear_combination this
      rcases mul_eq_zero.1 this with h | h
      · left; ext; simpa [sub_eq_zero] using h
      · right; ext; simp only [Units.val_neg, Units.val_one]; linear_combination h
    have key : ∀ χ : Equiv.Perm (Fin 2) →* kˣ,
        χ (Equiv.swap 0 1) * ε = 1 ↔ χ (Equiv.swap 0 1) = ε := by
      intro χ
      constructor
      · intro h
        calc χ (Equiv.swap 0 1) = χ (Equiv.swap 0 1) * (ε * ε) := by rw [hε, mul_one]
          _ = ε := by rw [← mul_assoc, h, one_mul]
      · intro h; rw [h, hε]
    rcases hε' with rfl | rfl
    · refine ⟨1, by simp, fun χ hχ => uniq _ _ ?_⟩
      rw [(key χ).1 hχ]; simp
    · refine ⟨sg, (key sg).2 hsg, fun χ hχ => uniq _ _ ?_⟩
      rw [(key χ).1 hχ, hsg]

lemma part4 (E : Type 0) [Ring E] [StarRing E] [Invertible (2 : E)] (φ : E) :
      ∃! p : selfAdjoint E × skewAdjoint E, (p.1 : E) + (p.2 : E) = φ := by
  have hs : star (⅟2 : E) = ⅟2 := by
    rw [star_invOf]; simp
  have hc : ∀ a : E, ⅟2 * a = a * ⅟2 := by
    intro a
    have : (2:E) * a = a * 2 := by rw [two_mul, mul_two]
    calc ⅟2 * a = ⅟2 * (a * 2) * ⅟2 := by rw [mul_assoc, mul_assoc, mul_invOf_self, mul_one]
      _ = ⅟2 * (2 * a) * ⅟2 := by rw [this]
      _ = a * ⅟2 := by rw [← mul_assoc, invOf_mul_self, one_mul]
  refine ⟨(⟨⅟2 * (φ + star φ), ?_⟩, ⟨⅟2 * (φ - star φ), ?_⟩), ?_, ?_⟩
  · show star _ = _
    rw [star_mul, hs, star_add, star_star, add_comm, ← hc]
  · show star _ = -_
    rw [star_mul, hs, star_sub, star_star, ← hc, ← mul_neg, neg_sub]
  · show ⅟2 * (φ + star φ) + ⅟2 * (φ - star φ) = φ
    rw [← mul_add]
    have : φ + star φ + (φ - star φ) = 2 * φ := by rw [two_mul]; abel
    rw [this, ← mul_assoc, invOf_mul_self, one_mul]
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ h
    simp only at h
    have ha' : star a = a := ha
    have hb' : star b = -b := hb
    have h1 : φ + star φ = 2 * a := by
      rw [← h, star_add, ha', hb', two_mul]; abel
    have h2 : φ - star φ = 2 * b := by
      rw [← h, star_add, ha', hb', two_mul]; abel
    ext
    · show a = ⅟2 * (φ + star φ)
      rw [h1, ← mul_assoc, invOf_mul_self, one_mul]
    · show b = ⅟2 * (φ - star φ)
      rw [h2, ← mul_assoc, invOf_mul_self, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_308897.main :=
  ⟨part1, part2, part3, part4⟩
