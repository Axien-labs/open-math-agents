import OMAStatements.S_mo_513730
import Mathlib
open OMA.S_mo_513730

theorem p1 (G : Type) (M : CMGroup G) (H Φ : G → Prop) (h : IsCMType G M H Φ) :
      IsCMType G M (reflexSubgroup G M Φ) (reflexType G M Φ) ∧
      IsPrimitive G M (reflexSubgroup G M Φ) (reflexType G M Φ) ∧
      (∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ rightStab G M Φ g) ∧
      (∀ g, reflexType G M (reflexType G M Φ) g ↔ Φ g) ∧
      (IsPrimitive G M H Φ ↔ ∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ H g) := by
  obtain ⟨-, hc, -, hp⟩ := h
  have inv_inv : ∀ a, M.inv (M.inv a) = a := by
    intro a
    calc M.inv (M.inv a) = M.mul (M.mul (M.inv (M.inv a)) (M.inv a)) a := by
            rw [M.mul_assoc, M.inv_mul_cancel, M.mul_one]
      _ = a := by rw [M.inv_mul_cancel, M.one_mul]
  have inv_mul : ∀ a b, M.inv (M.mul a b) = M.mul (M.inv b) (M.inv a) := by
    intro a b
    have : M.mul (M.mul a b) (M.mul (M.inv b) (M.inv a)) = M.one := by
      rw [M.mul_assoc, ← M.mul_assoc b, M.mul_inv_cancel, M.one_mul, M.mul_inv_cancel]
    calc M.inv (M.mul a b) = M.mul (M.inv (M.mul a b)) (M.mul (M.mul a b) (M.mul (M.inv b) (M.inv a))) := by rw [this, M.mul_one]
      _ = _ := by rw [← M.mul_assoc, M.inv_mul_cancel, M.one_mul]
  have cinv : M.inv M.conj = M.conj := by
    calc M.inv M.conj = M.mul (M.inv M.conj) (M.mul M.conj M.conj) := by rw [M.conj_sq, M.mul_one]
      _ = M.conj := by rw [← M.mul_assoc, M.inv_mul_cancel, M.one_mul]
  have sub_inv : ∀ g, reflexSubgroup G M Φ g → reflexSubgroup G M Φ (M.inv g) := by
    intro g hg x
    have := hg (M.mul (M.inv g) x)
    rw [← M.mul_assoc, M.mul_inv_cancel, M.one_mul] at this
    exact this.symm
  have rs_inv : ∀ g, rightStab G M Φ g → rightStab G M Φ (M.inv g) := by
    intro g hg x
    have := hg (M.mul x (M.inv g))
    rw [M.mul_assoc, M.inv_mul_cancel, M.mul_one] at this
    exact this.symm
  have key : ∀ g, reflexType G M Φ (M.mul M.conj g) ↔ ¬ reflexType G M Φ g := by
    intro g
    unfold reflexType
    rw [inv_mul, cinv, ← M.conj_comm]
    have := hp (M.inv g)
    constructor
    · intro h1 h2; exact this.2 ⟨h2, h1⟩
    · intro h1; rcases this.1 with h | h
      · exact absurd h h1
      · exact h
  have hH : IsCMType G M (reflexSubgroup G M Φ) (reflexType G M Φ) := by
    refine ⟨⟨fun x => by rw [M.one_mul], ?_, sub_inv⟩, ?_, ?_, ?_⟩
    · intro a b ha hb x
      rw [M.mul_assoc]; exact (hb x).trans (ha _)
    · intro hcj
      have h1 := hcj M.one
      have h2 := hp M.one
      rw [M.mul_one] at h1 h2
      rcases h2.1 with h | h
      · exact h2.2 ⟨h, h1.1 h⟩
      · exact h2.2 ⟨h1.2 h, h⟩
    · intro g k hg hk
      unfold reflexType at *
      rw [inv_mul]
      exact (sub_inv k hk (M.inv g)).mp hg
    · intro g
      have := key g
      constructor
      · by_cases h : reflexType G M Φ g
        · exact Or.inl h
        · exact Or.inr (this.2 h)
      · intro ⟨h1, h2⟩; exact (this.1 h2) h1
  have p3 : ∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ rightStab G M Φ g := by
    intro g
    unfold reflexSubgroup reflexType rightStab
    constructor
    · intro h
      have h2 : rightStab G M Φ (M.inv g) := by
        intro y
        have := h (M.inv y)
        rw [inv_inv, inv_mul, inv_inv] at this
        exact this
      have := rs_inv _ h2
      rwa [inv_inv] at this
    · intro h x
      have := rs_inv g h (M.inv x)
      rw [inv_mul]
      exact this
  refine ⟨hH, ?_, p3, ?_, ?_⟩
  · intro g
    unfold rightStab reflexType
    constructor
    · intro h
      have h2 : reflexSubgroup G M Φ (M.inv g) := by
        intro y
        have := h (M.inv y)
        rw [inv_inv, inv_mul, inv_inv] at this
        exact this
      have := sub_inv _ h2
      rwa [inv_inv] at this
    · intro h x
      have := sub_inv g h (M.inv x)
      rw [inv_mul]
      exact this
  · intro g; unfold reflexType; rw [inv_inv]
  · constructor
    · intro h g; rw [p3]; exact h g
    · intro h g; rw [← p3]; exact h g

theorem p2 (G : Type) (M : CMGroup G) (H Φ : G → Prop)
      (hc : ∀ a b, M.mul a b = M.mul b a) (_ : IsCMType G M H Φ) (hp : IsPrimitive G M H Φ) :
      ∀ g, reflexSubgroup G M Φ g ↔ H g := by
  intro g
  rw [← hp g]
  unfold reflexSubgroup rightStab
  simp only [hc g]

theorem p3 : ∀ Φ : Fin 4 → Prop,
      IsCMType (Fin 4) c4Group (fun g => g = 0) Φ →
      IsPrimitive (Fin 4) c4Group (fun g => g = 0) Φ ∧
      (∀ g, reflexSubgroup (Fin 4) c4Group Φ g ↔ g = 0) := by
  intro Φ h
  have h' := h.2.2.2
  simp only [IsPrimitive, reflexSubgroup, rightStab, Fin.forall_fin_succ, c4Group] at h' ⊢
  by_cases a : Φ 0 <;> by_cases b : Φ 1 <;> by_cases c : Φ 2 <;> by_cases d : Φ 3 <;>
    simp [Fin.forall_fin_succ, Fin.ext_iff, a, b, c, d] at h' ⊢ 

theorem p4 : ∀ Φ : Bool × Bool → Prop,
      IsCMType (Bool × Bool) v4Group (fun g => g = (false, false)) Φ →
      ¬ IsPrimitive (Bool × Bool) v4Group (fun g => g = (false, false)) Φ ∧
      ∃ h : Bool × Bool, h ≠ (false, false) ∧ reflexSubgroup (Bool × Bool) v4Group Φ h := by
  intro Φ h
  have h' := h.2.2.2
  simp only [IsPrimitive, reflexSubgroup, rightStab, Prod.forall, Prod.exists, Bool.forall_bool, Bool.exists_bool, v4Group] at h' ⊢
  by_cases a : Φ (false,false) <;> by_cases b : Φ (false,true) <;> by_cases c : Φ (true,false) <;> by_cases d : Φ (true,true) <;>
    simp [Prod.ext_iff, a, b, c, d] at h' ⊢

theorem p5 : ∀ Φ : D4 → Prop,
      IsCMType D4 d4Group (fun g => g = .e ∨ g = .s) Φ →
      IsPrimitive D4 d4Group (fun g => g = .e ∨ g = .s) Φ ∧
      ((∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .rs)) ∨
       (∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .r3s))) ∧
      (∀ x : D4, ¬(∀ g, reflexSubgroup D4 d4Group Φ g ↔
        (d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .e ∨
         d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .s))) ∧
      (∀ g, reflexSubgroup D4 d4Group (reflexType D4 d4Group Φ) g ↔ (g = .e ∨ g = .s)) := by
  intro Φ h
  have h' := h.2.2.2
  have h3 := h.2.2.1
  have fa : ∀ P : D4 → Prop, (∀ x, P x) ↔ P .e ∧ P .r ∧ P .r2 ∧ P .r3 ∧ P .s ∧ P .rs ∧ P .r2s ∧ P .r3s := by
    intro P; constructor
    · intro h; exact ⟨h _, h _, h _, h _, h _, h _, h _, h _⟩
    · rintro ⟨_, _, _, _, _, _, _, _⟩ x; cases x <;> assumption
  have ex : ∀ P : D4 → Prop, (∃ x, P x) ↔ P .e ∨ P .r ∨ P .r2 ∨ P .r3 ∨ P .s ∨ P .rs ∨ P .r2s ∨ P .r3s := by
    intro P; constructor
    · rintro ⟨x, hx⟩; cases x <;> simp [hx]
    · rintro (h|h|h|h|h|h|h|h) <;> exact ⟨_, h⟩
  simp only [IsCMType, IsSubgroup, IsPrimitive, reflexSubgroup, rightStab, reflexType, fa, ex, d4Group] at h' h3 ⊢
  clear h
  simp [d4Mul, d4Inv] at h' h3 ⊢
  by_cases a : Φ .e <;> by_cases b : Φ .r <;> by_cases c : Φ .r2 <;> by_cases d : Φ .r3 <;>
  by_cases a' : Φ .s <;> by_cases b' : Φ .rs <;> by_cases c' : Φ .r2s <;> by_cases d' : Φ .r3s <;>
    simp [a,b,c,d,a',b',c',d'] at h3 h' ⊢

theorem OMA.solution : type_of% @OMA.S_mo_513730.main := by
  refine ⟨fun G M H Φ h => p1 G M H Φ h, fun G M H Φ hc h hp => p2 G M H Φ hc h hp, p3, p4, p5⟩
