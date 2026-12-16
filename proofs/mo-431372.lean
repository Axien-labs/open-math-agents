import OMAStatements.S_mo_431372
import Mathlib

-- Problem: MathOverflow 431372 (Scott set theory least class)
-- Upstream: formal-conjectures statements/mo-431372.lean (declaration OMA.S_mo_431372.main)

namespace OMAX
open OMA.S_mo_431372

universe u

section Logic
variable {M : SetStruct.{u}}

theorem H_neg (φ : Formula) (ρ : Nat → M.Dom) : Holds M (.neg φ) ρ ↔ ¬ Holds M φ ρ := Iff.rfl

theorem H_and (φ ψ : Formula) (ρ : Nat → M.Dom) :
    Holds M (.and φ ψ) ρ ↔ Holds M φ ρ ∧ Holds M ψ ρ := by
  simp only [Formula.and, Formula.neg, Holds]; tauto

theorem H_or (φ ψ : Formula) (ρ : Nat → M.Dom) :
    Holds M (.or φ ψ) ρ ↔ Holds M φ ρ ∨ Holds M ψ ρ := by
  simp only [Formula.or, Formula.neg, Holds]; tauto

theorem H_iff (φ ψ : Formula) (ρ : Nat → M.Dom) :
    Holds M (.iff φ ψ) ρ ↔ (Holds M φ ρ ↔ Holds M ψ ρ) := by
  simp only [Formula.iff, H_and, Holds]; tauto

theorem H_ex (φ : Formula) (ρ : Nat → M.Dom) :
    Holds M (.ex φ) ρ ↔ ∃ x, Holds M φ (consEnv x ρ) := by
  simp only [Formula.ex, Formula.neg, Holds]
  constructor
  · intro h; by_contra h'; exact h (fun x hx => h' ⟨x, hx⟩)
  · rintro ⟨x, hx⟩ h; exact h x hx

theorem H_all (φ : Formula) (ρ : Nat → M.Dom) :
    Holds M (.all φ) ρ ↔ ∀ x, Holds M φ (consEnv x ρ) := Iff.rfl

theorem H_imp (φ ψ : Formula) (ρ : Nat → M.Dom) :
    Holds M (.imp φ ψ) ρ ↔ (Holds M φ ρ → Holds M ψ ρ) := Iff.rfl

theorem H_mem (i j : Nat) (ρ : Nat → M.Dom) : Holds M (.mem i j) ρ ↔ M.mem (ρ i) (ρ j) := Iff.rfl
theorem H_eq (i j : Nat) (ρ : Nat → M.Dom) : Holds M (.eq i j) ρ ↔ ρ i = ρ j := Iff.rfl
theorem H_bot (ρ : Nat → M.Dom) : Holds M .bot ρ ↔ False := Iff.rfl

@[simp] theorem cE0 {α : Type u} (x : α) (ρ : Nat → α) : consEnv x ρ 0 = x := rfl
@[simp] theorem cES {α : Type u} (x : α) (ρ : Nat → α) (n : Nat) :
    consEnv x ρ (n + 1) = ρ n := rfl

end Logic

section Bisim
variable {M : SetStruct.{u}}

theorem bisim_refl (x : M.Dom) : Bisim M x x :=
  ⟨Eq, fun _ _ h => h ▸ ⟨fun u hu => ⟨u, hu, rfl⟩, fun v hv => ⟨v, hv, rfl⟩⟩, rfl⟩

theorem bisim_symm {a b : M.Dom} : Bisim M a b → Bisim M b a := fun ⟨R, hR, hab⟩ =>
  ⟨fun p q => R q p, fun p q hpq => ⟨(hR q p hpq).2, (hR q p hpq).1⟩, hab⟩

theorem bisim_trans {a b c : M.Dom} : Bisim M a b → Bisim M b c → Bisim M a c :=
  fun ⟨R₁, hR₁, hab⟩ ⟨R₂, hR₂, hbc⟩ => by
    refine ⟨fun p r => ∃ q, R₁ p q ∧ R₂ q r, fun p r ⟨q, hpq, hqr⟩ => ?_, _, hab, hbc⟩
    refine ⟨fun u hu => ?_, fun w hw => ?_⟩
    · rcases (hR₁ p q hpq).1 u hu with ⟨v, hv, huv⟩
      rcases (hR₂ q r hqr).1 v hv with ⟨w, hw, hvw⟩
      exact ⟨w, hw, v, huv, hvw⟩
    · rcases (hR₂ q r hqr).2 w hw with ⟨v, hv, hvw⟩
      rcases (hR₁ p q hpq).2 v hv with ⟨u, hu, huv⟩
      exact ⟨u, hu, v, huv, hvw⟩

theorem bisim_isBisim : IsBisimulation M (Bisim M) := by
  intro x y ⟨R, hR, hxy⟩
  refine ⟨fun u hu => ?_, fun v hv => ?_⟩
  · rcases (hR x y hxy).1 u hu with ⟨v, hv, h⟩; exact ⟨v, hv, R, hR, h⟩
  · rcases (hR x y hxy).2 v hv with ⟨u, hu, h⟩; exact ⟨u, hu, R, hR, h⟩

theorem LC_mem {x y : M.Dom} (hx : LeastClass M x) (hy : M.mem y x) : LeastClass M y := by
  cases hx with | intro _ _ h => exact h y hy

theorem LC_set {x : M.Dom} (hx : LeastClass M x) : IsSet M x := by
  cases hx with | intro _ h _ => exact h

theorem SQ_mem_mk (x y : SubI M) :
    (ScottQuot M).mem (Quotient.mk (bisimSetoid M) x) (Quotient.mk (bisimSetoid M) y) ↔
      ∃ u : M.Dom, M.mem u y.1 ∧ Bisim M u x.1 := Iff.rfl

theorem SQ_eq (x y : SubI M) :
    (Quotient.mk (bisimSetoid M) x : (ScottQuot M).Dom) = Quotient.mk (bisimSetoid M) y ↔
      Bisim M x.1 y.1 := Quotient.eq (r := bisimSetoid M)

theorem SQ_ind {P : (ScottQuot M).Dom → Prop} (h : ∀ x : SubI M, P (Quotient.mk _ x)) :
    ∀ a, P a := fun a => Quotient.inductionOn a h

end Bisim

section Part1
variable (M : SetStruct.{u})

theorem p1_ext : ∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b := by
  intro a b
  induction a using SQ_ind with | h x => ?_
  induction b using SQ_ind with | h y => ?_
  intro hc
  apply (SQ_eq _ _).2
  refine ⟨fun p q => Bisim M p q ∨ (p = x.1 ∧ q = y.1), ?_, Or.inr ⟨rfl, rfl⟩⟩
  intro p q hpq
  rcases hpq with hpq | ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := bisim_isBisim p q hpq
    exact ⟨fun u hu => let ⟨v, hv, h⟩ := h1 u hu; ⟨v, hv, Or.inl h⟩,
      fun v hv => let ⟨u, hu, h⟩ := h2 v hv; ⟨u, hu, Or.inl h⟩⟩
  · refine ⟨fun u hu => ?_, fun v hv => ?_⟩
    · have hu' : LeastClass M u := LC_mem x.2 hu
      have := (hc (Quotient.mk _ ⟨u, hu'⟩)).1 ⟨u, hu, bisim_refl u⟩
      obtain ⟨v, hv, h⟩ := this
      exact ⟨v, hv, Or.inl (bisim_symm h)⟩
    · have hv' : LeastClass M v := LC_mem y.2 hv
      have := (hc (Quotient.mk _ ⟨v, hv'⟩)).2 ⟨v, hv, bisim_refl v⟩
      obtain ⟨u, hu, h⟩ := this
      exact ⟨u, hu, Or.inl h⟩

theorem p1_wf : WellFounded (ScottQuot M).mem := by
  constructor
  intro a
  induction a using SQ_ind with | h x => ?_
  obtain ⟨x, hx⟩ := x
  induction hx with
  | intro x hs hm ih =>
    constructor
    intro b
    induction b using SQ_ind with | h z => ?_
    rintro ⟨u, hu, hb⟩
    have : (Quotient.mk (bisimSetoid M) z : (ScottQuot M).Dom) =
        Quotient.mk (bisimSetoid M) ⟨u, hm u hu⟩ := (SQ_eq _ _).2 (bisim_symm hb)
    rw [this]
    exact ih u hu

theorem regularity_of_wf (N : SetStruct.{u}) (h : WellFounded N.mem) :
    ∀ ρ, Holds N axiomRegularity ρ := by
  intro ρ
  simp only [axiomRegularity, H_all, H_imp, H_ex, H_and, H_mem, H_neg, cE0, cES]
  intro a ⟨x, hx⟩
  obtain ⟨y, hy, hmin⟩ := h.has_min {z | N.mem z a} ⟨x, hx⟩
  exact ⟨y, hy, fun z hz hza => hmin z hza hz⟩

theorem part1 :
      (∀ x, LeastClass M x ↔ IsSet M x ∧ ∀ y, M.mem y x → LeastClass M y) ∧
      (∀ C : M.Dom → Prop,
        (∀ x, IsSet M x → (∀ y, M.mem y x → C y) → C x) →
        ∀ x, LeastClass M x → C x) ∧
      (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
      WellFounded (ScottQuot M).mem ∧
      (∀ ρ, Holds (ScottQuot M) axiomRegularity ρ) := by
  refine ⟨fun x => ⟨fun h => ⟨LC_set h, fun y hy => LC_mem h hy⟩,
    fun ⟨h1, h2⟩ => LeastClass.intro x h1 h2⟩, ?_, p1_ext M, p1_wf M,
    regularity_of_wf _ (p1_wf M)⟩
  intro C hC x hx
  induction hx with
  | intro x hs _ ih => exact hC x hs ih

end Part1

section Part2
variable {M : SetStruct.{u}}

theorem st_empty (h : SatisfiesST M) : ∃ r : M.Dom, IsSet M r ∧ ∀ y, ¬ M.mem y r := by
  obtain ⟨I0, hI0, -⟩ := h.strongInfinity
  obtain ⟨r, hr, hm⟩ := h.extentReplacement .bot (fun _ => I0) I0 hI0
    (fun _ _ _ h => h.elim)
  exact ⟨r, hr, fun y hy => by obtain ⟨_, _, hf⟩ := (hm y).1 hy; exact hf⟩

theorem st_single (h : SatisfiesST M) (x : M.Dom) :
    ∃ s : M.Dom, IsSet M s ∧ ∀ y, M.mem y s ↔ y = x := by
  obtain ⟨r, hr, hre⟩ := st_empty h
  obtain ⟨p, hp, hpm⟩ := h.powerSet r hr
  have hrp : M.mem r p := (hpm r).2 ⟨hr, fun z hz => hz⟩
  obtain ⟨s, hs, hsm⟩ := h.extentReplacement (.eq 0 2) (fun _ => x) p hp
    (fun a b c hb hc => by
      simp only [Holds, cE0, cES] at hb hc
      subst hb; subst hc; exact fun _ => Iff.rfl)
  refine ⟨s, hs, fun y => ?_⟩
  rw [hsm]
  simp only [Holds, cE0, cES]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨r, hrp, h⟩⟩

theorem part2 (hST : SatisfiesST M) :
      (∃ e : (ScottQuot M).Dom, ∀ x, ¬ (ScottQuot M).mem x e) ∧
      (∀ a b : (ScottQuot M).Dom, ∃ p, ∀ x, (ScottQuot M).mem x p ↔ x = a ∨ x = b) ∧
      (∀ a : (ScottQuot M).Dom, ∃ u, ∀ x, (ScottQuot M).mem x u ↔
        ∃ y, (ScottQuot M).mem x y ∧ (ScottQuot M).mem y a) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r, hr, hre⟩ := st_empty hST
    have hl : LeastClass M r := LeastClass.intro r hr (fun y hy => (hre y hy).elim)
    refine ⟨Quotient.mk _ ⟨r, hl⟩, ?_⟩
    intro x
    induction x using SQ_ind with | h z => ?_
    rintro ⟨u, hu, -⟩
    exact hre u hu
  · intro a b
    induction a using SQ_ind with | h x => ?_
    induction b using SQ_ind with | h y => ?_
    obtain ⟨sx, hsx, hsxm⟩ := st_single hST x.1
    obtain ⟨sy, hsy, hsym⟩ := st_single hST y.1
    obtain ⟨p, hp, hpm⟩ := hST.finiteUnion sx sy hsx hsy
    have hpm' : ∀ z, M.mem z p ↔ z = x.1 ∨ z = y.1 := fun z => by rw [hpm, hsxm, hsym]
    have hl : LeastClass M p := LeastClass.intro p hp (fun z hz => by
      rcases (hpm' z).1 hz with rfl | rfl
      · exact x.2
      · exact y.2)
    refine ⟨Quotient.mk _ ⟨p, hl⟩, ?_⟩
    intro w
    induction w using SQ_ind with | h z => ?_
    rw [SQ_mem_mk]
    refine Iff.trans ?_ (or_congr (SQ_eq z x) (SQ_eq z y)).symm
    constructor
    · rintro ⟨u, hu, hb⟩
      rcases (hpm' u).1 hu with rfl | rfl
      · exact Or.inl (bisim_symm hb)
      · exact Or.inr (bisim_symm hb)
    · rintro (hb | hb)
      · exact ⟨x.1, (hpm' _).2 (Or.inl rfl), bisim_symm hb⟩
      · exact ⟨y.1, (hpm' _).2 (Or.inr rfl), bisim_symm hb⟩
  · intro a
    induction a using SQ_ind with | h x => ?_
    obtain ⟨u, hu, hum⟩ := hST.infiniteUnion x.1 (LC_set x.2)
    have hl : LeastClass M u := LeastClass.intro u hu (fun z hz => by
      obtain ⟨y, hzy, hyx⟩ := (hum z).1 hz
      exact LC_mem (LC_mem x.2 hyx) hzy)
    refine ⟨Quotient.mk _ ⟨u, hl⟩, ?_⟩
    intro w
    induction w using SQ_ind with | h z => ?_
    rw [SQ_mem_mk]
    constructor
    · rintro ⟨v, hv, hb⟩
      obtain ⟨y, hvy, hyx⟩ := (hum v).1 hv
      have hyl : LeastClass M y := LC_mem x.2 hyx
      exact ⟨Quotient.mk _ ⟨y, hyl⟩, ⟨v, hvy, hb⟩, ⟨y, hyx, bisim_refl y⟩⟩
    · rintro ⟨y, hzy, hyx⟩
      induction y using SQ_ind with | h y => ?_
      obtain ⟨v, hvy, hvz⟩ := hzy
      obtain ⟨y', hy'x, hy'y⟩ := hyx
      obtain ⟨v', hv'y', hv'v⟩ := (bisim_isBisim _ _ hy'y).2 v hvy
      exact ⟨v', (hum v').2 ⟨y', hv'y', hy'x⟩, bisim_trans hv'v hvz⟩

end Part2

section Part5

abbrev M5 : SetStruct.{0} where
  Dom := Fin 3
  mem x y := y = 2 ∧ (x = 0 ∨ x = 2)

theorem M5_not_lc : ∀ x : M5.Dom, LeastClass M5 x → x ≠ (2 : Fin 3) := by
  intro x hx
  induction hx with
  | intro x _ _ ih =>
    intro h2
    exact ih 2 (show (x = 2 ∧ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 2)) from ⟨h2, Or.inr rfl⟩) rfl

theorem part5 : ∃ M : SetStruct.{0},
      (∃ a b : M.Dom, a ≠ b ∧ Coext M a b) ∧
      (∃ q : M.Dom, M.mem q q ∧ ¬ LeastClass M q) ∧
      (∃ x : M.Dom, LeastClass M x) ∧
      (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
      WellFounded (ScottQuot M).mem := by
  refine ⟨M5, ⟨(0 : Fin 3), (1 : Fin 3), (by decide : (0 : Fin 3) ≠ 1), ?_⟩, ⟨(2 : Fin 3), ?_, fun h => M5_not_lc _ h rfl⟩,
    ⟨(0 : Fin 3), ?_⟩, p1_ext _, p1_wf _⟩
  · intro z; show (_ ∧ _) ↔ (_ ∧ _); simp
  · show (_ ∧ _); decide
  · refine LeastClass.intro _ ⟨(2 : Fin 3), show (_ ∧ _) from by decide⟩ ?_
    intro y hy
    exact absurd hy.1 (by decide)

end Part5

section Part3
variable {M : SetStruct.{u}}

theorem z_isSet (Z : SatisfiesZF M) (x : M.Dom) : IsSet M x := by
  obtain ⟨p, hp⟩ := Z.pairing x x
  exact ⟨p, (hp x).2 (Or.inl rfl)⟩

theorem z_ins_ex (Z : SatisfiesZF M) (a x : M.Dom) : ∃ s : M.Dom, ∀ z, M.mem z s ↔ M.mem z a ∨ z = x := by
  obtain ⟨q, hq⟩ := Z.pairing x x
  obtain ⟨p, hp⟩ := Z.pairing a q
  obtain ⟨s, hs⟩ := Z.union p
  refine ⟨s, fun z => ?_⟩
  rw [hs]
  constructor
  · rintro ⟨y, hzy, hyp⟩
    rcases (hp y).1 hyp with rfl | rfl
    · exact Or.inl hzy
    · rcases (hq z).1 hzy with h | h <;> exact Or.inr h
  · rintro (h | rfl)
    · exact ⟨a, h, (hp a).2 (Or.inl rfl)⟩
    · exact ⟨q, (hq z).2 (Or.inl rfl), (hp q).2 (Or.inr rfl)⟩

noncomputable def zins (Z : SatisfiesZF M) (a x : M.Dom) : M.Dom := Classical.choose (z_ins_ex Z a x)
theorem zins_mem (Z : SatisfiesZF M) (a x z : M.Dom) : M.mem z (zins Z a x) ↔ M.mem z a ∨ z = x :=
  Classical.choose_spec (z_ins_ex Z a x) z

noncomputable def zE (Z : SatisfiesZF M) : M.Dom := Classical.choose Z.emptySet
theorem zE_mem (Z : SatisfiesZF M) (z : M.Dom) : ¬ M.mem z (zE Z) := Classical.choose_spec Z.emptySet z

noncomputable def zpow (Z : SatisfiesZF M) (a : M.Dom) : M.Dom := Classical.choose (Z.powerSet a)
theorem zpow_mem (Z : SatisfiesZF M) (a z : M.Dom) : M.mem z (zpow Z a) ↔ Subset M z a :=
  Classical.choose_spec (Z.powerSet a) z

noncomputable def zV (Z : SatisfiesZF M) : Nat → M.Dom
  | 0 => zE Z
  | n + 1 => zpow Z (zV Z n)

noncomputable def zN (Z : SatisfiesZF M) : Nat → M.Dom
  | 0 => zE Z
  | n + 1 => zins Z (zN Z n) (zN Z n)

theorem zext (Z : SatisfiesZF M) {a b : M.Dom} (h : ∀ z, M.mem z a ↔ M.mem z b) : a = b := Z.extensionality a b h

theorem zV_sub_succ (Z : SatisfiesZF M) (n : Nat) : Subset M (zV Z n) (zV Z (n + 1)) := by
  induction n with
  | zero => intro z hz; exact absurd hz (zE_mem Z z)
  | succ n ih =>
    intro z hz
    show M.mem z (zpow Z _)
    have hz' : Subset M z (zV Z n) := (zpow_mem Z _ _).1 hz
    rw [zpow_mem]
    exact fun t ht => ih t (hz' t ht)

theorem zV_mono (Z : SatisfiesZF M) {j k : Nat} (h : j ≤ k) : Subset M (zV Z j) (zV Z k) := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun z hz => zV_sub_succ Z _ z (ih z hz)

theorem zN_not_mem (Z : SatisfiesZF M) (m : Nat) : ¬ M.mem (zN Z m) (zV Z m) := by
  induction m with
  | zero => exact zE_mem Z _
  | succ m ih =>
    intro h
    have h' : Subset M (zN Z (m + 1)) (zV Z m) := (zpow_mem Z _ _).1 h
    exact ih (h' _ ((zins_mem Z _ _ _).2 (Or.inr rfl)))

theorem zN_sub (Z : SatisfiesZF M) (k : Nat) : Subset M (zN Z k) (zV Z k) := by
  induction k with
  | zero => intro z hz; exact absurd hz (zE_mem Z z)
  | succ k ih =>
    intro z hz
    rcases (zins_mem Z _ _ _).1 hz with h | rfl
    · exact zV_sub_succ Z _ _ (ih _ h)
    · exact (zpow_mem Z _ _).2 ih

theorem zN_le (Z : SatisfiesZF M) {k j : Nat} (h : Subset M (zN Z k) (zV Z j)) : k ≤ j := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have h1 : M.mem (zN Z i) (zV Z j) := h _ ((zins_mem Z _ _ _).2 (Or.inr rfl))
  exact zN_not_mem Z i (zV_mono Z (by omega : j ≤ i) _ h1)

theorem levP_sound (Z : SatisfiesZF M) (W : WellFounded M.mem) (L : M.Dom) (hL : ∀ z, M.mem z L →
    (∀ t, ¬ M.mem t z) ∨ ∃ w, M.mem w L ∧ ∀ t, M.mem t z ↔ Subset M t w) :
    ∀ z, M.mem z L → ∃ n, z = zV Z n := by
  intro z
  induction z using W.induction with
  | _ z ih =>
    intro hz
    rcases hL z hz with h | ⟨w, hw, hzw⟩
    · exact ⟨0, zext Z fun t => ⟨fun h' => absurd h' (h t), fun h' => absurd h' (zE_mem Z t)⟩⟩
    · have hwz : M.mem w z := (hzw w).2 (fun _ h => h)
      obtain ⟨n, rfl⟩ := ih w hwz hw
      exact ⟨n + 1, zext Z fun t => by rw [hzw]; exact (zpow_mem Z _ _).symm⟩

noncomputable def zLs (Z : SatisfiesZF M) : Nat → M.Dom
  | 0 => zins Z (zE Z) (zV Z 0)
  | n + 1 => zins Z (zLs Z n) (zV Z (n + 1))

theorem zLs_mem (Z : SatisfiesZF M) (n : Nat) (z : M.Dom) : M.mem z (zLs Z n) ↔ ∃ j ≤ n, z = zV Z j := by
  induction n generalizing z with
  | zero =>
    simp only [zLs, zins_mem]
    constructor
    · rintro (h | h)
      · exact absurd h (zE_mem Z _)
      · exact ⟨0, le_refl _, h⟩
    · rintro ⟨j, hj, rfl⟩
      obtain rfl : j = 0 := by omega
      exact Or.inr rfl
  | succ n ih =>
    simp only [zLs, zins_mem, ih]
    constructor
    · rintro (⟨j, hj, rfl⟩ | h)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨n + 1, le_refl _, h⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge j (n + 1) with h | h
      · exact Or.inl ⟨j, by omega, rfl⟩
      · obtain rfl : j = n + 1 := by omega
        exact Or.inr rfl

end Part3

section Formulas
open Formula

def powF (z w : Nat) : Formula := .all (.iff (.mem 0 (z + 1)) (fmSubset 0 (w + 1)))
def LevF (k : Nat) : Formula :=
  .ex (.and (.mem (k + 1) 0) (.all (.imp (.mem 0 1)
    (.or (fmEmpty 0) (.ex (.and (.mem 0 2) (powF 1 0)))))))
def PhiF : Formula :=
  .and (LevF 0) (.and (fmSubset 1 0) (.all (.imp (.and (LevF 0) (fmSubset 2 0)) (fmSubset 1 0))))

variable {M : SetStruct.{u}}

def LevP (M : SetStruct.{u}) (y : M.Dom) : Prop :=
  ∃ L, M.mem y L ∧ ∀ z, M.mem z L →
    (∀ t, ¬ M.mem t z) ∨ ∃ w, M.mem w L ∧ ∀ t, M.mem t z ↔ Subset M t w

theorem H_sub (a b : Nat) (ρ : Nat → M.Dom) :
    Holds M (fmSubset a b) ρ ↔ Subset M (ρ a) (ρ b) := by
  simp only [fmSubset, H_all, H_imp, H_mem, cE0, cES]; exact Iff.rfl

theorem H_empty (e : Nat) (ρ : Nat → M.Dom) :
    Holds M (fmEmpty e) ρ ↔ ∀ t, ¬ M.mem t (ρ e) := by
  simp only [fmEmpty, H_all, H_neg, H_mem, cE0, cES]

theorem H_pow (z w : Nat) (ρ : Nat → M.Dom) :
    Holds M (powF z w) ρ ↔ ∀ t, M.mem t (ρ z) ↔ Subset M t (ρ w) := by
  simp only [powF, H_all, H_iff, H_mem, H_sub, cE0, cES]

theorem H_lev (k : Nat) (ρ : Nat → M.Dom) : Holds M (LevF k) ρ ↔ LevP M (ρ k) := by
  simp only [LevF, LevP, H_ex, H_and, H_all, H_imp, H_or, H_mem, H_empty, H_pow, cE0, cES]

theorem H_phi (x y : M.Dom) (ρ : Nat → M.Dom) :
    Holds M PhiF (consEnv y (consEnv x ρ)) ↔
      LevP M y ∧ Subset M x y ∧ ∀ y', LevP M y' ∧ Subset M x y' → Subset M y y' := by
  simp only [PhiF, H_and, H_all, H_imp, H_lev, H_sub, cE0, cES]

end Formulas

section Part3b
variable {M : SetStruct.{u}}

theorem levP_iff (Z : SatisfiesZF M) (W : WellFounded M.mem) (y : M.Dom) : LevP M y ↔ ∃ n, y = zV Z n := by
  constructor
  · rintro ⟨L, hy, hL⟩
    exact levP_sound Z W L hL y hy
  · rintro ⟨n, rfl⟩
    refine ⟨zLs Z n, (zLs_mem Z n _).2 ⟨n, le_refl _, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨j, hj, rfl⟩ := (zLs_mem Z n z).1 hz
    cases j with
    | zero => exact Or.inl (zE_mem Z)
    | succ i =>
      exact Or.inr ⟨zV Z i, (zLs_mem Z n _).2 ⟨i, by omega, rfl⟩, fun t => zpow_mem Z _ _⟩

theorem phi_iff (Z : SatisfiesZF M) (W : WellFounded M.mem) (x y : M.Dom) (ρ : Nat → M.Dom) :
    Holds M PhiF (consEnv y (consEnv x ρ)) ↔
      (∃ n, y = zV Z n) ∧ Subset M x y ∧ ∀ m, Subset M x (zV Z m) → Subset M y (zV Z m) := by
  rw [H_phi, levP_iff Z W]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun m hm => h3 _ ⟨(levP_iff Z W _).2 ⟨m, rfl⟩, hm⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rintro y' ⟨hl, hs⟩
    obtain ⟨m, rfl⟩ := (levP_iff Z W _).1 hl
    exact h3 m hs

theorem phi_N (Z : SatisfiesZF M) (W : WellFounded M.mem) (k : Nat) (ρ : Nat → M.Dom) :
    Holds M PhiF (consEnv (zV Z k) (consEnv (zN Z k) ρ)) := by
  rw [phi_iff Z W]
  exact ⟨⟨k, rfl⟩, zN_sub Z k, fun m hm => zV_mono Z (zN_le Z hm)⟩

theorem zR_ex (Z : SatisfiesZF M) (W : WellFounded M.mem) : ∃ R : M.Dom, ∀ y, M.mem y R ↔ ∃ n, y = zV Z n := by
  obtain ⟨ω, ⟨e, heω, he⟩, hsucc⟩ := Z.infinity
  have hN : ∀ k, M.mem (zN Z k) ω := by
    intro k
    induction k with
    | zero =>
      have : e = zE Z := zext Z fun t => ⟨fun h => absurd h (he t), fun h => absurd h (zE_mem Z t)⟩
      show M.mem (zE Z) ω
      rw [← this]; exact heω
    | succ k ih =>
      obtain ⟨s, hs, hsm⟩ := hsucc _ ih
      have : s = zN Z (k + 1) := zext Z fun t => by
        rw [hsm]; show _ ↔ M.mem t (zins Z _ _); rw [zins_mem]
      rw [← this]; exact hs
  obtain ⟨R, hR⟩ := Z.replacement PhiF (fun _ => ω) ω (by
    intro x y z hy hz
    rw [phi_iff Z W] at hy hz
    obtain ⟨⟨n, rfl⟩, hy2, hy3⟩ := hy
    obtain ⟨⟨m, rfl⟩, hz2, hz3⟩ := hz
    have h1 := hy3 m hz2
    have h2 := hz3 n hy2
    exact zext Z fun t => ⟨fun h => h1 t h, fun h => h2 t h⟩)
  refine ⟨R, fun y => ?_⟩
  rw [hR]
  constructor
  · rintro ⟨x, -, hx⟩
    exact ((phi_iff Z W x y _).1 hx).1
  · rintro ⟨n, rfl⟩
    exact ⟨zN Z n, hN n, phi_N Z W n _⟩

theorem z_strongInf (Z : SatisfiesZF M) (W : WellFounded M.mem) : ∃ I : M.Dom, IsSet M I ∧
      ∀ x : M.Dom, M.mem x I ↔
        ∀ v : M.Dom, IsSet M v →
          (∀ w : M.Dom, IsSet M w → (∀ u : M.Dom, ¬ M.mem u w) → M.mem w v) →
          (∀ w u : M.Dom, IsSet M w → IsSet M u → M.mem w v →
            (∀ y : M.Dom, M.mem y u ↔ IsSet M y ∧ Subset M y w) → M.mem u v) →
          M.mem x v := by
  obtain ⟨R, hR⟩ := zR_ex Z W
  refine ⟨R, z_isSet Z R, fun x => ⟨?_, ?_⟩⟩
  · intro hx v _ h1 h2
    obtain ⟨n, rfl⟩ := (hR x).1 hx
    induction n with
    | zero => exact h1 _ (z_isSet Z _) (zE_mem Z)
    | succ n ih =>
      exact h2 _ _ (z_isSet Z _) (z_isSet Z _) (ih ((hR _).2 ⟨n, rfl⟩))
        (fun y => by
          show M.mem y (zpow Z _) ↔ _
          rw [zpow_mem]; exact ⟨fun h => ⟨z_isSet Z y, h⟩, fun h => h.2⟩)
  · intro h
    apply h R (z_isSet Z R)
    · intro w _ hw
      have : w = zE Z := zext Z fun t => ⟨fun h => absurd h (hw t), fun h => absurd h (zE_mem Z t)⟩
      exact (hR w).2 ⟨0, this⟩
    · intro w u _ _ hw hu
      obtain ⟨n, rfl⟩ := (hR w).1 hw
      refine (hR u).2 ⟨n + 1, zext Z fun t => ?_⟩
      show _ ↔ M.mem t (zpow Z _)
      rw [hu, zpow_mem]; exact ⟨fun h => h.2, fun h => ⟨z_isSet Z t, h⟩⟩

end Part3b

section Part3c

theorem iso_holds {M N : SetStruct.{u}} (e : SetStructIso M N) :
    ∀ (φ : Formula) (ρ : Nat → M.Dom), Holds M φ ρ ↔ Holds N φ (fun n => e.toFun (ρ n)) := by
  intro φ
  induction φ with
  | eq i j =>
    intro ρ
    show ρ i = ρ j ↔ e.toFun (ρ i) = e.toFun (ρ j)
    constructor
    · intro h; rw [h]
    · intro h
      have := congrArg e.invFun h
      rwa [e.left_inv, e.left_inv] at this
  | mem i j => intro ρ; exact e.map_mem _ _
  | bot => intro ρ; exact Iff.rfl
  | imp φ ψ ih1 ih2 => intro ρ; exact imp_congr (ih1 ρ) (ih2 ρ)
  | all φ ih =>
    intro ρ
    have hc : ∀ x : M.Dom, (fun n => e.toFun (consEnv x ρ n)) =
        consEnv (e.toFun x) (fun n => e.toFun (ρ n)) := by
      intro x; funext n; cases n <;> rfl
    show (∀ x, Holds M φ (consEnv x ρ)) ↔ ∀ y, Holds N φ (consEnv y _)
    constructor
    · intro h y
      have := (ih (consEnv (e.invFun y) ρ)).1 (h _)
      rwa [hc, e.right_inv] at this
    · intro h x
      rw [ih, hc]; exact h _

variable {M : SetStruct.{u}}

theorem z_lc_all (Z : SatisfiesZF M) (W : WellFounded M.mem) : ∀ x : M.Dom, LeastClass M x := by
  intro x
  induction x using W.induction with
  | _ x ih => exact LeastClass.intro x (z_isSet Z x) (fun y hy => ih y hy)

theorem z_bisim_eq (Z : SatisfiesZF M) (W : WellFounded M.mem) : ∀ x y : M.Dom, Bisim M x y → x = y := by
  intro x
  induction x using W.induction with
  | _ x ih =>
    intro y ⟨R, hR, hxy⟩
    apply zext Z
    intro z
    constructor
    · intro hz
      obtain ⟨v, hv, hzv⟩ := (hR x y hxy).1 z hz
      rwa [ih z hz v ⟨R, hR, hzv⟩]
    · intro hz
      obtain ⟨u, hu, huz⟩ := (hR x y hxy).2 z hz
      rwa [← ih u hu z ⟨R, hR, huz⟩]

theorem z_ST (Z : SatisfiesZF M) (W : WellFounded M.mem) : SatisfiesST M where
  strongInfinity := z_strongInf Z W
  finiteUnion := by
    intro a b _ _
    obtain ⟨p, hp⟩ := Z.pairing a b
    obtain ⟨u, hu⟩ := Z.union p
    refine ⟨u, z_isSet Z u, fun x => ?_⟩
    rw [hu]
    constructor
    · rintro ⟨y, hxy, hyp⟩
      rcases (hp y).1 hyp with rfl | rfl
      · exact Or.inl hxy
      · exact Or.inr hxy
    · rintro (h | h)
      · exact ⟨a, h, (hp a).2 (Or.inl rfl)⟩
      · exact ⟨b, h, (hp b).2 (Or.inr rfl)⟩
  infiniteUnion := by
    intro a _
    obtain ⟨u, hu⟩ := Z.union a
    exact ⟨u, z_isSet Z u, hu⟩
  powerSet := by
    intro a _
    obtain ⟨p, hp⟩ := Z.powerSet a
    exact ⟨p, z_isSet Z p, fun x => by rw [hp]; exact ⟨fun h => ⟨z_isSet Z x, h⟩, fun h => h.2⟩⟩
  extentReplacement := by
    intro φ ρ a _ hf
    obtain ⟨r, hr⟩ := Z.replacement φ ρ a (fun x y z hy hz => zext Z (hf x y z hy hz))
    exact ⟨r, z_isSet Z r, hr⟩

noncomputable def zIso (Z : SatisfiesZF M) (W : WellFounded M.mem) : SetStructIso (ScottQuot M) M where
  toFun := Quotient.lift (fun x : SubI M => x.1) (fun a b h => z_bisim_eq Z W a.1 b.1 h)
  invFun x := Quotient.mk _ ⟨x, z_lc_all Z W x⟩
  left_inv := by
    intro x
    induction x using SQ_ind with | h x => rfl
  right_inv := fun _ => rfl
  map_mem := by
    intro x y
    induction x using SQ_ind with | h x => ?_
    induction y using SQ_ind with | h y => ?_
    show (∃ u : M.Dom, M.mem u y.1 ∧ Bisim M u x.1) ↔ M.mem x.1 y.1
    constructor
    · rintro ⟨u, hu, hb⟩
      rwa [← z_bisim_eq Z W _ _ hb]
    · intro h; exact ⟨x.1, h, bisim_refl _⟩

theorem part3 (Z : SatisfiesZF M) (W : WellFounded M.mem) :
      SatisfiesST M ∧
      (∀ x : M.Dom, LeastClass M x) ∧
      (∃ e : SetStructIso (ScottQuot M) M,
        ∀ (φ : Formula) (ρ : Nat → (ScottQuot M).Dom),
          Holds (ScottQuot M) φ ρ ↔ Holds M φ (fun n => e.toFun (ρ n))) ∧
      ((∀ ρ, Holds M (.neg axiomAC) ρ) → (∀ ρ, Holds (ScottQuot M) (.neg axiomAC) ρ)) ∧
      ((∀ ρ, Holds M (.neg axiomCH) ρ) → (∀ ρ, Holds (ScottQuot M) (.neg axiomCH) ρ)) :=
  ⟨z_ST Z W, z_lc_all Z W, ⟨zIso Z W, iso_holds _⟩,
    fun h ρ => (iso_holds (zIso Z W) _ ρ).2 (h _),
    fun h ρ => (iso_holds (zIso Z W) _ ρ).2 (h _)⟩

end Part3c

section Part4

abbrev MZ : SetStruct.{1} where
  Dom := ZFSet.{0}
  mem x y := x ∈ y

theorem MZ_wf : WellFounded MZ.mem := ZFSet.mem_wf

theorem MZ_ZF : SatisfiesZF MZ where
  extensionality := fun a b h => ZFSet.ext h
  regularity := by
    intro a ⟨x, hx⟩
    obtain ⟨y, hy, hmin⟩ := MZ_wf.has_min {z | MZ.mem z a} ⟨x, hx⟩
    exact ⟨y, hy, fun z hz hza => hmin z hza hz⟩
  emptySet := ⟨∅, fun x => ZFSet.notMem_empty x⟩
  pairing := fun a b => ⟨{a, b}, fun x => ZFSet.mem_pair⟩
  union := fun a => ⟨ZFSet.sUnion (a : ZFSet.{0}), fun x => by
    show x ∈ ZFSet.sUnion (a : ZFSet.{0}) ↔ ∃ y : ZFSet.{0}, x ∈ y ∧ y ∈ a
    rw [ZFSet.mem_sUnion]
    exact ⟨fun ⟨z, hz, h⟩ => ⟨z, h, hz⟩, fun ⟨z, h, hz⟩ => ⟨z, hz, h⟩⟩⟩
  powerSet := fun a => ⟨ZFSet.powerset a, fun x => by
    show x ∈ ZFSet.powerset a ↔ _
    rw [ZFSet.mem_powerset, ZFSet.subset_def]; rfl⟩
  infinity := by
    refine ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, fun z => ZFSet.notMem_empty z⟩, ?_⟩
    intro x hx
    refine ⟨insert x x, ZFSet.omega_succ hx, fun z => ?_⟩
    show z ∈ insert x x ↔ _
    rw [ZFSet.mem_insert_iff]; exact Or.comm
  replacement := by
    intro φ ρ a hf
    classical
    let f : a → ZFSet.{0} := fun t =>
      if h : ∃ y, Holds MZ φ (consEnv y (consEnv t.1 ρ)) then Classical.choose h else ∅
    refine ⟨ZFSet.sep (fun y => ∃ x, MZ.mem x a ∧ Holds MZ φ (consEnv y (consEnv x ρ)))
      (ZFSet.range f), fun y => ?_⟩
    show y ∈ ZFSet.sep _ _ ↔ _
    rw [ZFSet.mem_sep]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨x, hx, hφ⟩ := h
      rw [ZFSet.mem_range]
      refine ⟨⟨x, hx⟩, ?_⟩
      have hex : ∃ y, Holds MZ φ (consEnv y (consEnv x ρ)) := ⟨y, hφ⟩
      simp only [f, dif_pos hex]
      exact hf x _ _ (Classical.choose_spec hex) hφ

theorem part4 : ∃ M : SetStruct.{1},
      SatisfiesZF M ∧ WellFounded M.mem ∧ SatisfiesST M ∧
      (∀ x : M.Dom, LeastClass M x) ∧
      (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
      WellFounded (ScottQuot M).mem :=
  ⟨MZ, MZ_ZF, MZ_wf, z_ST MZ_ZF MZ_wf, z_lc_all MZ_ZF MZ_wf, p1_ext _, p1_wf _⟩

end Part4

theorem final_aux : type_of% @OMA.S_mo_431372.main :=
  ⟨fun M => part1 M, fun _ h => part2 h, fun _ Z W => part3 Z W, part4, part5⟩

end OMAX

theorem OMA.solution : type_of% @OMA.S_mo_431372.main := OMAX.final_aux
