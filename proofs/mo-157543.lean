import OMAStatements.S_mo_157543
import Mathlib

-- Problem: # Quandle 3-Cocycle State-Sum Invariants of 2-Knots (mo-157543)

open OMA.S_mo_157543

namespace OMA.Aux

instance instAdd (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance instZero (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance instNeg (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

instance instACG (A : AbGroup) : AddCommGroup A.Carrier :=
  { AddGroup.ofLeftAxioms (G := A.Carrier) A.add_assoc
      (fun a => A.zero_add a)
      (fun a => by show A.add (A.neg a) a = A.zero; rw [A.add_comm]; exact A.add_neg_cancel a) with
    add_comm := A.add_comm }

theorem add_eq (A : AbGroup) (a b : A.Carrier) : A.add a b = a + b := rfl
theorem neg_eq (A : AbGroup) (a : A.Carrier) : A.neg a = -a := rfl
theorem zero_eq (A : AbGroup) : A.zero = 0 := rfl

theorem sd' (Q : Quandle) (x y z : Q.Carrier) :
    Q.act (Q.act x z) (Q.act y z) = Q.act (Q.act x y) z := (Q.self_distrib x y z).symm

theorem part1 (Q : Quandle) (A : AbGroup) (φ : Q.Carrier → Q.Carrier → A.Carrier)
    (h : ∀ x, φ x x = A.zero) : IsQuandle3Cocycle Q A (coboundary2 Q A φ) := by
  have h' : ∀ x, φ x x = 0 := h
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [coboundary2, add_eq, neg_eq, zero_eq, Q.idem, h']
    abel
  · intro x y
    simp only [coboundary2, add_eq, neg_eq, zero_eq, Q.idem, h']
    abel
  · intro p q r s
    simp only [coboundary2, add_eq, neg_eq, sd' Q]
    abel

theorem part2 (Q : Quandle) (A : AbGroup)
    (θ : Q.Carrier → Q.Carrier → Q.Carrier → A.Carrier) (hθ : IsQuandle3Cocycle Q A θ) :
    (∀ p q r s rest,
        boltzmannWeight Q A θ
          ((p, r, s, true) :: (Q.act p r, Q.act q r, s, true) :: (p, q, r, true) :: rest) =
        boltzmannWeight Q A θ
          ((Q.act p q, r, s, true) :: (p, q, s, true) ::
            (Q.act p s, Q.act q s, Q.act r s, true) :: rest)) ∧
      (∀ x y sgn rest,
        boltzmannWeight Q A θ ((x, x, y, sgn) :: rest) = boltzmannWeight Q A θ rest ∧
        boltzmannWeight Q A θ ((x, y, y, sgn) :: rest) = boltzmannWeight Q A θ rest) ∧
      (∀ pts, boltzmannWeight Q A θ pts ≠ A.zero → 1 ≤ pts.length) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q r s rest
    have c := hθ.cocycle p q r s
    simp only [add_eq] at c
    simp only [boltzmannWeight, if_true, add_eq]
    calc _ = (θ p r s + θ (Q.act p r) (Q.act q r) s + θ p q r) + boltzmannWeight Q A θ rest := by abel
      _ = (θ (Q.act p q) r s + θ p q s + θ (Q.act p s) (Q.act q s) (Q.act r s)) + boltzmannWeight Q A θ rest := by rw [c]
      _ = _ := by abel
  · intro x y sgn rest
    constructor
    · have := hθ.degen_left x y
      cases sgn <;> simp [boltzmannWeight, this, add_eq, neg_eq, zero_eq]
    · have := hθ.degen_right x y
      cases sgn <;> simp [boltzmannWeight, this, add_eq, neg_eq, zero_eq]
  · intro pts hne
    cases pts with
    | nil => exact absurd rfl hne
    | cons a t => simp

def Qd : Quandle where
  Carrier := Fin 3
  act := fun x y => 2 * y - x
  invAct := fun x y => 2 * y - x
  idem := by decide
  right_inv := by decide
  left_inv := by decide
  self_distrib := by decide

def Az : AbGroup where
  Carrier := ZMod 3
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel

def th : Fin 3 → Fin 3 → Fin 3 → ZMod 3 := fun x y z =>
  if (x, y, z) = (0, 1, 2) ∨ (x, y, z) = (0, 2, 1) ∨ (x, y, z) = (1, 0, 1) ∨
     (x, y, z) = (1, 0, 2) ∨ (x, y, z) = (2, 0, 1) ∨ (x, y, z) = (2, 0, 2) then 1 else 0

theorem th_cocycle : IsQuandle3Cocycle Qd Az th := by
  refine ⟨?_, ?_, ?_⟩
  · show ∀ x y : Fin 3, th x x y = 0
    decide
  · show ∀ x y : Fin 3, th x y y = 0
    decide
  · show ∀ p q r s : Fin 3,
      th p r s + th (2*r-p) (2*r-q) s + th p q r =
        th (2*q-p) r s + th p q s + th (2*s-p) (2*s-q) (2*s-r)
    decide

theorem th_cyc (φ : Fin 3 → Fin 3 → ZMod 3) (h : ∀ x, φ x x = 0) :
    boltzmannWeight Qd Az (coboundary2 Qd Az φ)
      [((0:Fin 3),(1:Fin 3),(2:Fin 3),true),((0:Fin 3),(2:Fin 3),(0:Fin 3),true)] = Az.zero := by
  have h0 := h 0
  have h2 := h 2
  have e1 : coboundary2 Qd Az φ (0:Fin 3) (1:Fin 3) (2:Fin 3)
      = φ 0 2 + -φ 2 2 + (-φ 0 1 + φ 1 0) := rfl
  have e2 : coboundary2 Qd Az φ (0:Fin 3) (2:Fin 3) (0:Fin 3)
      = φ 0 0 + -φ 1 0 + (-φ 0 2 + φ 0 1) := rfl
  have : boltzmannWeight Qd Az (coboundary2 Qd Az φ)
      [((0:Fin 3),(1:Fin 3),(2:Fin 3),true),((0:Fin 3),(2:Fin 3),(0:Fin 3),true)]
      = coboundary2 Qd Az φ (0:Fin 3) (1:Fin 3) (2:Fin 3) + (coboundary2 Qd Az φ (0:Fin 3) (2:Fin 3) (0:Fin 3) + 0) := rfl
  rw [this, e1, e2, h0, h2]
  change (φ 0 2 + -(0:ZMod 3) + (-φ 0 1 + φ 1 0)) + ((0:ZMod 3) + -φ 1 0 + (-φ 0 2 + φ 0 1) + 0) = (0 : ZMod 3)
  ring

theorem th_ne : boltzmannWeight Qd Az th
      [((0:Fin 3),(1:Fin 3),(2:Fin 3),true),((0:Fin 3),(2:Fin 3),(0:Fin 3),true)] ≠ Az.zero := by
  have : boltzmannWeight Qd Az th
      [((0:Fin 3),(1:Fin 3),(2:Fin 3),true),((0:Fin 3),(2:Fin 3),(0:Fin 3),true)]
      = th (0:Fin 3) (1:Fin 3) (2:Fin 3) + (th (0:Fin 3) (2:Fin 3) (0:Fin 3) + (0 : ZMod 3)) := rfl
  rw [this]
  show th (0:Fin 3) (1:Fin 3) (2:Fin 3) + (th (0:Fin 3) (2:Fin 3) (0:Fin 3) + (0 : ZMod 3)) ≠ (0 : ZMod 3)
  decide

theorem part3 : ∃ (Q : Quandle) (A : AbGroup)
      (θ : Q.Carrier → Q.Carrier → Q.Carrier → A.Carrier)
      (cyc : List (Q.Carrier × Q.Carrier × Q.Carrier × Bool)),
      IsQuandle3Cocycle Q A θ ∧
      boltzmannWeight Q A θ cyc ≠ A.zero ∧
      (∀ φ : Q.Carrier → Q.Carrier → A.Carrier, (∀ x, φ x x = A.zero) →
        boltzmannWeight Q A (coboundary2 Q A φ) cyc = A.zero) ∧
      ¬ ∃ φ : Q.Carrier → Q.Carrier → A.Carrier,
        (∀ x, φ x x = A.zero) ∧ ∀ x y z, coboundary2 Q A φ x y z = θ x y z := by
  refine ⟨Qd, Az, th, [((0:Fin 3),(1:Fin 3),(2:Fin 3),true),((0:Fin 3),(2:Fin 3),(0:Fin 3),true)],
    th_cocycle, th_ne, fun φ h => th_cyc φ h, ?_⟩
  rintro ⟨φ, h, hφ⟩
  apply th_ne
  have e : coboundary2 Qd Az φ = th := by
    funext x y z; exact hφ x y z
  rw [← e]
  exact th_cyc φ h

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_157543.main := by
  refine ⟨fun Q A φ h => OMA.Aux.part1 Q A φ h, fun Q A θ hθ => OMA.Aux.part2 Q A θ hθ, OMA.Aux.part3⟩
