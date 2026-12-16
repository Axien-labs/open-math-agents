import OMAStatements.S_mo_422515
import Mathlib

-- Categoricity of second-order PA: every full model is isomorphic to the standard one.

namespace OMA.S_mo_422515

lemma transfer {D : Type} (M : Arithmetic D) (e : ℕ ≃ D)
    (h0 : e 0 = M.zero) (hs : ∀ a, e (a+1) = M.succ (e a))
    (ha : ∀ a b, e (a+b) = M.add (e a) (e b)) (hm : ∀ a b, e (a*b) = M.mul (e a) (e b)) :
    ∀ (p : Formula) (x : ℕ → ℕ) (X : ℕ → ℕ → Prop),
      holds M p (fun k => e (x k)) (fun k d => X k (e.symm d)) ↔ holds standard p x X := by
  intro p
  induction p with
  | falsum => intro x X; simp [holds]
  | eq i j => intro x X; simp [holds]
  | zero i => intro x X; simp only [holds, standard, ← h0]; exact e.injective.eq_iff
  | succ i j => intro x X; simp only [holds, standard, ← hs]; exact e.injective.eq_iff
  | add i j k => intro x X; simp only [holds, standard, ← ha]; exact e.injective.eq_iff
  | mul i j k => intro x X; simp only [holds, standard, ← hm]; exact e.injective.eq_iff
  | mem i j => intro x X; simp [holds]
  | imp p q ihp ihq => intro x X; simp only [holds]; rw [ihp, ihq]
  | allNum i p ih =>
    intro x X
    simp only [holds]
    rw [← e.forall_congr_right]
    refine forall_congr' fun a => ?_
    rw [← ih]
    have : Function.update (fun k => e (x k)) i (e a) = fun k => e (Function.update x i a k) := by
      funext k; by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    rw [this]
  | allSet i p ih =>
    intro x X
    simp only [holds]
    constructor
    · intro h Q
      rw [← ih]
      have := h (fun d => Q (e.symm d))
      refine cast (congrArg _ ?_) this
      funext k d; by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    · intro h P
      have := (ih x _).2 (h (fun n => P (e n)))
      refine cast (congrArg _ ?_) this
      funext k d; by_cases hk : k = i
      · subst hk; simp
      · simp [hk]

lemma numeral_std (n : ℕ) : numeral standard n = n := by
  induction n with
  | zero => rfl
  | succ n ih => show Nat.succ (numeral standard n) = n + 1; rw [ih]

lemma peano_std : Peano standard := by
  refine ⟨Nat.succ_injective, fun x => Nat.succ_ne_zero x, fun x => rfl, fun x y => rfl,
    fun x => rfl, fun x y => rfl, fun P h0 hs x => ?_⟩
  induction x with
  | zero => exact h0
  | succ n ih => exact hs n ih

lemma iso {D : Type} (M : Arithmetic D) (hP : Peano M) :
    ∃ e : ℕ ≃ D, (∀ n, e n = numeral M n) ∧ e 0 = M.zero ∧ (∀ a, e (a+1) = M.succ (e a)) ∧
    (∀ a b, e (a+b) = M.add (e a) (e b)) ∧ (∀ a b, e (a*b) = M.mul (e a) (e b)) := by
  obtain ⟨hinj, hne, ha0, has, hm0, hms, hind⟩ := hP
  have inj : Function.Injective (numeral M) := by
    intro a
    induction a with
    | zero => intro b hb; cases b with
      | zero => rfl
      | succ b => exact absurd hb.symm (hne _)
    | succ a ih => intro b hb; cases b with
      | zero => exact absurd hb (hne _)
      | succ b => exact congrArg _ (ih (hinj hb))
  have surj : Function.Surjective (numeral M) := by
    intro d
    refine hind (fun d => ∃ n, numeral M n = d) ⟨0, rfl⟩ ?_ d
    rintro _ ⟨n, rfl⟩; exact ⟨n+1, rfl⟩
  have hadd : ∀ a b, numeral M (a+b) = M.add (numeral M a) (numeral M b) := by
    intro a b; induction b with
    | zero => simp [numeral, ha0]
    | succ b ih => rw [← Nat.add_assoc]; simp only [numeral]; rw [ih, has]
  have hmul : ∀ a b, numeral M (a*b) = M.mul (numeral M a) (numeral M b) := by
    intro a b; induction b with
    | zero => simp [numeral, hm0]
    | succ b ih => rw [Nat.mul_succ, hadd, ih]; simp only [numeral]; rw [hms]
  refine ⟨Equiv.ofBijective _ ⟨inj, surj⟩, fun n => rfl, rfl, fun a => rfl, hadd, hmul⟩

end OMA.S_mo_422515

theorem OMA.solution : type_of% @OMA.S_mo_422515.main := by
  intro p n
  constructor
  · intro h
    have := h ℕ OMA.S_mo_422515.standard OMA.S_mo_422515.peano_std
    simpa [OMA.S_mo_422515.numeral_std] using this
  · intro h D M hP
    obtain ⟨e, he, h0, hs, ha, hm⟩ := OMA.S_mo_422515.iso M hP
    have := (OMA.S_mo_422515.transfer M e h0 hs ha hm p (fun _ => n) (fun _ _ => False)).2 h
    simpa [he] using this
