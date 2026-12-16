import OMAStatements.S_mo_426197
import Mathlib

-- Problem: MO-426197 (Lean statement OMA.S_mo_426197.main)

namespace OMA.S_mo_426197

instance AbGroup.instZero (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance AbGroup.instAdd (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance AbGroup.instNeg (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

instance AbGroup.instACG (A : AbGroup) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  neg_add_cancel := A.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma ab_add (A : AbGroup) (a b : A.Carrier) : A.add a b = a + b := rfl
@[simp] lemma ab_zero (A : AbGroup) : A.zero = 0 := rfl
@[simp] lemma ab_neg (A : AbGroup) (a : A.Carrier) : A.neg a = -a := rfl
@[simp] lemma ab_sub (A : AbGroup) (a b : A.Carrier) : A.sub a b = a - b :=
  (sub_eq_add_neg a b).symm

lemma sumList_eq (A : AbGroup) (l : List A.Carrier) : A.sumList l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [AbGroup.sumList, ih]

lemma altSum_add (A : AbGroup) : ∀ {m : Nat} (f g : Fin m → A.Carrier),
    altSum A (fun i => f i + g i) = altSum A f + altSum A g
  | 0, f, g => by simp [altSum]
  | m + 1, f, g => by
    have ih := altSum_add A (fun i : Fin m => f i.succ) (fun i => g i.succ)
    simp only [altSum, ab_add, ab_neg]
    rw [ih]; abel

lemma altSum_zero (A : AbGroup) : ∀ {m : Nat}, altSum A (fun _ : Fin m => (0 : A.Carrier)) = 0
  | 0 => rfl
  | m + 1 => by
    have ih := altSum_zero A (m := m)
    simp only [altSum, ab_add, ab_neg]
    rw [ih]; simp

lemma altSum_map (A B : AbGroup) (φ : A.Carrier →+ B.Carrier) : ∀ {m : Nat} (f : Fin m → A.Carrier),
    altSum B (fun i => φ (f i)) = φ (altSum A f)
  | 0, f => by simp [altSum]
  | m + 1, f => by
    have ih := altSum_map A B φ (fun i : Fin m => f i.succ)
    simp only [altSum, ab_add, ab_neg]
    rw [ih]; simp

lemma altSum_sub (A : AbGroup) : ∀ {m : Nat} (f g : Fin m → A.Carrier),
    altSum A (fun i => f i - g i) = altSum A f - altSum A g
  | 0, f, g => by simp [altSum]
  | m + 1, f, g => by
    have ih := altSum_sub A (fun i : Fin m => f i.succ) (fun i => g i.succ)
    simp only [altSum, ab_add, ab_neg]
    rw [ih]; abel

lemma altSum_listsum {ι : Type} (A : AbGroup) {m : Nat} (L : List ι) (g : ι → Fin m → A.Carrier) :
    altSum A (fun r => (L.map (fun α => g α r)).sum) = (L.map (fun α => altSum A (g α))).sum := by
  induction L with
  | nil => simpa using altSum_zero A
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [altSum_add, ih]

lemma list_sum_map_sub {ι : Type} {G : Type} [AddCommGroup G] (L : List ι) (f g : ι → G) :
    (L.map (fun α => f α - g α)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; abel

def wHom {I : Type} {A : AbGroup} (P : PartOfUnity I A) (α : I) : A.Carrier →+ A.Carrier where
  toFun := P.weight α
  map_zero' := P.weight_zero α
  map_add' := P.weight_add α

def dHom {I : Type} (ctx : CechDeRhamCtx I) (k : Nat) :
    (ctx.forms k).Carrier →+ (ctx.forms (k + 1)).Carrier where
  toFun := ctx.d k
  map_zero' := ctx.d_zero k
  map_add' := ctx.d_add k

def Kop {I : Type} {A : AbGroup} (P : PartOfUnity I A) {p : Nat} (c : CechCochain I A (p + 1)) :
    CechCochain I A p :=
  fun σ => (P.cover.map (fun α => P.weight α (c (Fin.cons α σ)))).sum

lemma Kop_zero {I : Type} {A : AbGroup} (P : PartOfUnity I A) {p : Nat} (c : CechCochain I A (p + 1))
    (hc : ∀ τ, c τ = 0) (σ : Fin (p + 1) → I) : Kop P c σ = 0 := by
  unfold Kop
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨α, _, rfl⟩ := hx
  rw [hc]; exact (wHom P α).map_zero

lemma face_zero_cons {I : Type} {p : Nat} (α : I) (σ : Fin (p + 1) → I) (h : 0 < p + 2) (j : Fin (p + 1)) :
    (Fin.cons α σ : Fin (p + 2) → I) (face ⟨0, h⟩ j) = σ j := by
  have : face (⟨0, h⟩ : Fin (p + 2)) j = j.succ := by
    ext; simp [face]
  rw [this, Fin.cons_succ]

lemma face_succ_cons {I : Type} {q : Nat} (α : I) (σ : Fin (q + 2) → I) (r : Fin (q + 2)) (j : Fin (q + 2)) :
    (Fin.cons α σ : Fin (q + 3) → I) (face r.succ j) =
      (Fin.cons α (fun j => σ (face r j)) : Fin (q + 2) → I) j := by
  refine Fin.cases ?_ (fun j => ?_) j
  · have : face r.succ (0 : Fin (q + 2)) = 0 := by
      ext; simp [face]
    rw [this, Fin.cons_zero, Fin.cons_zero]
  · have : face r.succ j.succ = (face r j).succ := by
      ext; simp only [face, Fin.val_succ]; split_ifs <;> simp_all
    rw [this, Fin.cons_succ, Fin.cons_succ]

lemma homotopy {I : Type} (A : AbGroup) (P : PartOfUnity I A) (p : Nat) (c : CechCochain I A (p + 1))
    (σ : Fin (p + 2) → I) :
    cechDelta A p (Kop P c) σ + Kop P (cechDelta A (p + 1) c) σ = c σ := by
  have h1 : ∀ α, cechDelta A (p + 1) c (Fin.cons α σ) =
      c σ - altSum A (fun r : Fin (p + 2) => c (Fin.cons α (fun j => σ (face r j)))) := by
    intro α
    simp only [cechDelta, altSum, ab_add, ab_neg, face_zero_cons, face_succ_cons]
    rw [sub_eq_add_neg]
  have hw : (P.cover.map (fun α => P.weight α (c σ))).sum = c σ := by
    have := P.sum_weight (c σ); rwa [sumList_eq] at this
  simp only [Kop, h1]
  have h2 : ∀ α, P.weight α (c σ - altSum A (fun r : Fin (p + 2) => c (Fin.cons α (fun j => σ (face r j))))) =
      P.weight α (c σ) - altSum A (fun r : Fin (p + 2) => P.weight α (c (Fin.cons α (fun j => σ (face r j))))) := by
    intro α
    change (wHom P α) (_ - _) = (wHom P α) _ - altSum A (fun r => (wHom P α) _)
    rw [map_sub, altSum_map]
  simp only [h2]
  rw [list_sum_map_sub, hw]
  unfold cechDelta
  simp only [Kop]
  rw [altSum_listsum A P.cover (fun α r => P.weight α (c (Fin.cons α (fun j => σ (face r j)))))]
  abel

lemma delta_K_closed {I : Type} (A : AbGroup) (P : PartOfUnity I A) (p : Nat) (c : CechCochain I A (p + 1))
    (hc : ∀ τ, cechDelta A (p + 1) c τ = 0) (σ : Fin (p + 2) → I) :
    cechDelta A p (Kop P c) σ = c σ := by
  have := homotopy A P p c σ
  rwa [Kop_zero P _ hc, add_zero] at this

lemma delta_dCochain {I : Type} (ctx : CechDeRhamCtx I) (k p : Nat) (c : CechCochain I (ctx.forms k) p)
    (σ : Fin (p + 2) → I) :
    cechDelta (ctx.forms (k + 1)) p (dCochain ctx k p c) σ = ctx.d k (cechDelta (ctx.forms k) p c σ) :=
  altSum_map (ctx.forms k) (ctx.forms (k + 1)) (dHom ctx k) _

lemma cechDelta_add {I : Type} (A : AbGroup) (p : Nat) (c c' : CechCochain I A p) (σ : Fin (p + 2) → I) :
    cechDelta A p (fun τ => c τ + c' τ) σ = cechDelta A p c σ + cechDelta A p c' σ :=
  altSum_add A _ _

lemma cechDelta_sub {I : Type} (A : AbGroup) (p : Nat) (c c' : CechCochain I A p) (σ : Fin (p + 2) → I) :
    cechDelta A p (fun τ => c τ - c' τ) σ = cechDelta A p c σ - cechDelta A p c' σ :=
  altSum_sub A _ _


lemma part1 (I : Type) (ctx : Principal1BundleCtx I) : Nonempty (Principal1Conn ctx) := by
  by_cases hI : Nonempty I
  · obtain ⟨i0⟩ := hI
    exact ⟨{ A := fun k => ctx.mcForm i0 k, gauge_law := fun j k => ctx.mc_cocycle i0 j k }⟩
  · exact ⟨{ A := fun k => (hI ⟨k⟩).elim, gauge_law := fun j k => (hI ⟨k⟩).elim }⟩

def thetaExt {I : Type} (ctx : CechDeRhamCtx I) (m : Nat) (θ : CechCochain I (ctx.forms 1) (m + 1))
    (q : Nat) : CechCochain I (ctx.forms 1) q :=
  fun σ => if h : q = m + 1 then θ (fun i => σ (Fin.cast (by omega) i)) else 0

lemma thetaExt_eq {I : Type} (ctx : CechDeRhamCtx I) (m : Nat) (θ : CechCochain I (ctx.forms 1) (m + 1)) :
    thetaExt ctx m θ (m + 1) = θ := by
  funext σ; simp [thetaExt]

def om {I : Type} (ctx : CechDeRhamCtx I) (m : Nat) (θ : CechCochain I (ctx.forms 1) (m + 1)) :
    (k : Nat) → (p : Nat) → CechCochain I (ctx.forms k) p
  | 0, _ => fun _ => 0
  | 1, p => Kop (ctx.pou 1) (thetaExt ctx m θ (p + 1))
  | k + 2, p => Kop (ctx.pou (k + 2)) (dCochain ctx (k + 1) (p + 1) (om ctx m θ (k + 1) (p + 1)))

lemma om_top {I : Type} (ctx : CechDeRhamCtx I) (m : Nat) (θ : CechCochain I (ctx.forms 1) (m + 1))
    (hθ : ∀ σ, cechDelta (ctx.forms 1) (m + 1) θ σ = (ctx.forms 1).zero) (σ : Fin (m + 2) → I) :
    cechDelta (ctx.forms 1) m (om ctx m θ 1 m) σ = θ σ := by
  show cechDelta _ m (Kop (ctx.pou 1) (thetaExt ctx m θ (m + 1))) σ = _
  rw [thetaExt_eq]
  exact delta_K_closed _ _ _ _ hθ σ

lemma om_step {I : Type} (ctx : CechDeRhamCtx I) (m : Nat) (θ : CechCochain I (ctx.forms 1) (m + 1))
    (hθ : ∀ σ, cechDelta (ctx.forms 1) (m + 1) θ σ = (ctx.forms 1).zero)
    (hdθ : ∀ σ, dCochain ctx 1 (m + 1) θ σ = (ctx.forms 2).zero) :
    ∀ (k p : Nat), p + 1 + (k + 1) = m + 1 → ∀ σ : Fin (p + 2) → I,
      cechDelta (ctx.forms (k + 2)) p (om ctx m θ (k + 2) p) σ = ctx.d (k + 1) (om ctx m θ (k + 1) (p + 1) σ) := by
  intro k
  induction k with
  | zero =>
    intro p hp σ
    show cechDelta _ p (Kop (ctx.pou 2) (dCochain ctx 1 (p + 1) (om ctx m θ 1 (p + 1)))) σ = _
    obtain rfl : m = p + 1 := by omega
    apply delta_K_closed
    intro τ
    rw [delta_dCochain, om_top ctx _ θ hθ τ]
    exact hdθ τ
  | succ k ih =>
    intro p hp σ
    show cechDelta _ p (Kop (ctx.pou (k + 3)) (dCochain ctx (k + 2) (p + 1) (om ctx m θ (k + 2) (p + 1)))) σ = _
    apply delta_K_closed
    intro τ
    rw [delta_dCochain, ih (p + 1) (by omega) τ]
    exact ctx.dd_zero _ _

def mkConn {I : Type} (ctx : CechDeRhamCtx I) (m : Nat) (θ : CechCochain I (ctx.forms 1) (m + 1))
    (hθ : ∀ σ, cechDelta (ctx.forms 1) (m + 1) θ σ = (ctx.forms 1).zero)
    (hdθ : ∀ σ, dCochain ctx 1 (m + 1) θ σ = (ctx.forms 2).zero) : DeligneNConn ctx m θ where
  omega := fun p k _ _ => om ctx m θ k p
  top_law := om_top ctx m θ hθ
  step_law := by
    intro p k h1 h2 hk σ
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact om_step ctx m θ hθ hdθ k' p (by omega) σ

lemma part2 (I : Type) (ctx : CechDeRhamCtx I) (m : Nat)
    (θ : CechCochain I (ctx.forms 1) (m + 1))
    (hθ : ∀ σ, cechDelta (ctx.forms 1) (m + 1) θ σ = (ctx.forms 1).zero)
    (hdθ : ∀ σ, dCochain ctx 1 (m + 1) θ σ = (ctx.forms 2).zero) :
    ∃ conn : DeligneNConn ctx m θ,
        (∀ σ, cechDelta (ctx.forms (m + 2)) 0 (deligneCurvature conn) σ =
          (ctx.forms (m + 2)).zero) ∧
        (∀ σ, dCochain ctx (m + 2) 0 (deligneCurvature conn) σ =
          (ctx.forms (m + 3)).zero) := by
  refine ⟨mkConn ctx m θ hθ hdθ, ?_, ?_⟩
  · intro σ
    show cechDelta (ctx.forms (m + 2)) 0 (dCochain ctx (m + 1) 0 (om ctx m θ (m + 1) 0)) σ = _
    rw [delta_dCochain]
    cases m with
    | zero =>
      rw [om_top ctx 0 θ hθ σ]
      exact hdθ σ
    | succ m' =>
      rw [om_step ctx _ θ hθ hdθ m' 0 (by omega) σ]
      exact ctx.dd_zero _ _
  · intro σ
    exact ctx.dd_zero _ _

lemma part3 (I : Type) (ctx : StringBundleCtx I) :
    ∃ S : String2Conn ctx,
        (∀ σ, cechDelta (ctx.cdr.forms 3) 0 (stringCurvature S) σ =
          (ctx.cdr.forms 3).zero) ∧
        (∀ σ, dCochain ctx.cdr 3 0 (stringCurvature S) σ =
          ctx.pontryagin S.conn1 σ) := by
  obtain ⟨A⟩ := part1 I ctx.base
  let conn : CechCochain I (ctx.cdr.forms 1) 1 := Kop (ctx.cdr.pou 1) (ctx.gerbeTheta A)
  have hconn : ∀ σ, cechDelta (ctx.cdr.forms 1) 1 conn σ = ctx.gerbeTheta A σ :=
    fun σ => delta_K_closed _ _ _ _ (ctx.delta_theta A) σ
  let c2 : CechCochain I (ctx.cdr.forms 2) 1 := fun σ => ctx.cdr.d 1 (conn σ) - ctx.tr A σ
  have hc2 : ∀ τ, cechDelta (ctx.cdr.forms 2) 1 c2 τ = 0 := by
    intro τ
    refine (cechDelta_sub (ctx.cdr.forms 2) 1 (fun σ => ctx.cdr.d 1 (conn σ)) (ctx.tr A) τ).trans ?_
    have e : cechDelta (ctx.cdr.forms 2) 1 (fun σ => ctx.cdr.d 1 (conn σ)) τ =
        ctx.cdr.d 1 (cechDelta (ctx.cdr.forms 1) 1 conn τ) := delta_dCochain ctx.cdr 1 1 conn τ
    rw [e, hconn τ]
    have := ctx.d_theta A τ
    simp only [dCochain] at this
    rw [this, sub_self]
  let B : CechCochain I (ctx.cdr.forms 2) 0 := Kop (ctx.cdr.pou 2) c2
  have hB : ∀ σ, cechDelta (ctx.cdr.forms 2) 0 B σ = c2 σ := fun σ => delta_K_closed _ _ _ _ hc2 σ
  let S : String2Conn ctx :=
    { conn1 := A, connective := conn, curving := B,
      connective_law := hconn,
      curving_law := by intro σ; rw [hB σ]; exact sub_eq_add_neg _ _ }
  refine ⟨S, ?_, ?_⟩
  · intro σ
    show cechDelta (ctx.cdr.forms 3) 0 (fun τ => ctx.cdr.d 2 (B τ) + ctx.cs A τ) σ = _
    refine (cechDelta_add (ctx.cdr.forms 3) 0 (fun τ => ctx.cdr.d 2 (B τ)) (ctx.cs A) σ).trans ?_
    have e : cechDelta (ctx.cdr.forms 3) 0 (fun τ => ctx.cdr.d 2 (B τ)) σ =
        ctx.cdr.d 2 (cechDelta (ctx.cdr.forms 2) 0 B σ) := delta_dCochain ctx.cdr 2 0 B σ
    rw [e, hB σ]
    have e2 : ctx.cdr.d 2 (c2 σ) = ctx.cdr.d 2 (ctx.cdr.d 1 (conn σ)) - ctx.cdr.d 2 (ctx.tr A σ) :=
      (dHom ctx.cdr 2).map_sub _ _
    rw [e2, ctx.cdr.dd_zero]
    have := ctx.d_tr A σ
    simp only [dCochain] at this
    rw [this]; simp
  · intro σ
    show ctx.cdr.d 3 (ctx.cdr.d 2 (B σ) + ctx.cs A σ) = _
    have e : ctx.cdr.d 3 (ctx.cdr.d 2 (B σ) + ctx.cs A σ) =
        ctx.cdr.d 3 (ctx.cdr.d 2 (B σ)) + ctx.cdr.d 3 (ctx.cs A σ) := ctx.cdr.d_add 3 _ _
    rw [e, ctx.cdr.dd_zero]
    have := ctx.d_cs A σ
    simp only [dCochain] at this
    rw [this]
    exact zero_add _

lemma part4a (ctx : TwoPatch2Bundle) (ht : ∀ i b, ctx.tMap i b = (ctx.form2Patch i).zero)
    (hne : ctx.int1 ctx.theta1 ≠ 0) : ¬ Nonempty (TwoPatchFakeFlat2Conn ctx) := by
  rintro ⟨F⟩
  have hd : ∀ i, ctx.d1 i (F.A i) = (ctx.form2Patch i).zero := by
    intro i
    have := F.fake_flat i
    rw [ht] at this
    rwa [(ctx.form2Patch i).add_zero] at this
  have h0 := ctx.stokes_false (F.A false)
  have h1 := ctx.stokes_true (F.A true)
  rw [hd, ctx.int2_zero] at h0 h1
  apply hne
  rw [← F.gauge_law, ctx.int1_sub]
  omega

def intAb : AbGroup where
  Carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := fun a b c => Int.add_assoc a b c
  zero_add := fun a => Int.zero_add a
  add_zero := fun a => Int.add_zero a
  add_comm := fun a b => Int.add_comm a b
  neg_add_cancel := fun a => by omega

def exCtx : TwoPatch2Bundle where
  form1Patch := fun _ => intAb
  form1Overlap := intAb
  form2Patch := fun _ => intAb
  form2Gerbe := fun _ => intAb
  res1 := fun _ x => x
  d1 := fun _ x => x
  tMap := fun _ _ => (0 : Int)
  theta1 := (1 : Int)
  int2 := fun i x => if i then -x else x
  int1 := fun x => x
  int2_zero := by intro i; cases i <;> rfl
  int1_sub := fun _ _ => rfl
  stokes_false := fun _ => rfl
  stokes_true := fun _ => rfl

lemma part4b : ∃ ctx : TwoPatch2Bundle,
        (∀ i b, ctx.tMap i b = (ctx.form2Patch i).zero) ∧
        ctx.int1 ctx.theta1 ≠ 0 ∧
        Nonempty (TwoPatchGeneral2Conn ctx) ∧
        ¬ Nonempty (TwoPatchFakeFlat2Conn ctx) := by
  have ht : ∀ i b, exCtx.tMap i b = (exCtx.form2Patch i).zero := fun _ _ => rfl
  have hne : exCtx.int1 exCtx.theta1 ≠ 0 := by
    show (1 : Int) ≠ 0; decide
  let G : TwoPatchGeneral2Conn exCtx :=
    { A := fun i => (if i then (1 : Int) else 0)
      B := fun _ => (0 : Int)
      gauge_law := rfl }
  exact ⟨exCtx, ht, hne, ⟨G⟩, part4a exCtx ht hne⟩

end OMA.S_mo_426197

theorem OMA.solution : type_of% @OMA.S_mo_426197.main :=
  ⟨OMA.S_mo_426197.part1, OMA.S_mo_426197.part2, OMA.S_mo_426197.part3,
    OMA.S_mo_426197.part4a, OMA.S_mo_426197.part4b⟩
