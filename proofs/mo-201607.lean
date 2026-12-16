import OMAStatements.S_mo_201607
import Mathlib

-- Problem: mo-201607
-- Upstream: formal-conjectures statements/mo-201607.lean:0 (declaration OMA.S_mo_201607.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_201607
namespace P

universe v v₁ v₂ v₃

-- ## Generic category lemmas

section CatLemmas
variable {C : Cat.{v}}

noncomputable def inv {X Y : C.Obj} {f : C.Hom X Y} (h : IsIso C f) : C.Hom Y X :=
  Classical.choose h

theorem hom_inv {X Y : C.Obj} {f : C.Hom X Y} (h : IsIso C f) : C.comp f (inv h) = C.id X :=
  (Classical.choose_spec h).1

theorem inv_hom {X Y : C.Obj} {f : C.Hom X Y} (h : IsIso C f) : C.comp (inv h) f = C.id Y :=
  (Classical.choose_spec h).2

theorem hom_inv_assoc {X Y Z : C.Obj} {f : C.Hom X Y} (h : IsIso C f) (g : C.Hom X Z) :
    C.comp f (C.comp (inv h) g) = g := by
  rw [← C.assoc, hom_inv, C.id_comp]

theorem inv_hom_assoc {X Y Z : C.Obj} {f : C.Hom X Y} (h : IsIso C f) (g : C.Hom Y Z) :
    C.comp (inv h) (C.comp f g) = g := by
  rw [← C.assoc, inv_hom, C.id_comp]

theorem isIso_id (X : C.Obj) : IsIso C (C.id X) := ⟨C.id X, C.id_comp _, C.id_comp _⟩

theorem isIso_comp {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hf : IsIso C f) (hg : IsIso C g) : IsIso C (C.comp f g) := by
  refine ⟨C.comp (inv hg) (inv hf), ?_, ?_⟩
  · rw [C.assoc, hom_inv_assoc, hom_inv]
  · rw [C.assoc, inv_hom_assoc, inv_hom]

theorem isIso_inv {X Y : C.Obj} {f : C.Hom X Y} (h : IsIso C f) : IsIso C (inv h) :=
  ⟨f, inv_hom h, hom_inv h⟩

theorem cancel_left {X Y Z : C.Obj} {f : C.Hom X Y} (h : IsIso C f) {g g' : C.Hom Y Z}
    (e : C.comp f g = C.comp f g') : g = g' := by
  rw [← inv_hom_assoc h g, e, inv_hom_assoc]

theorem cancel_right {X Y Z : C.Obj} {f : C.Hom Y Z} (h : IsIso C f) {g g' : C.Hom X Y}
    (e : C.comp g f = C.comp g' f) : g = g' := by
  have : C.comp (C.comp g f) (inv h) = C.comp (C.comp g' f) (inv h) := by rw [e]
  rwa [C.assoc, hom_inv, C.comp_id, C.assoc, hom_inv, C.comp_id] at this

/-- if f;g iso and f iso then g iso -/
theorem isIso_of_comp_left {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hf : IsIso C f) (hfg : IsIso C (C.comp f g)) : IsIso C g := by
  have : g = C.comp (inv hf) (C.comp f g) := (inv_hom_assoc hf g).symm
  rw [this]; exact isIso_comp (isIso_inv hf) hfg

theorem isIso_of_comp_right {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hg : IsIso C g) (hfg : IsIso C (C.comp f g)) : IsIso C f := by
  have : f = C.comp (C.comp f g) (inv hg) := by rw [C.assoc, hom_inv, C.comp_id]
  rw [this]; exact isIso_comp hfg (isIso_inv hg)

/-- 2-out-of-6 -/
theorem two_of_six {W X Y Z : C.Obj} {a : C.Hom W X} {b : C.Hom X Y} {c : C.Hom Y Z}
    (hab : IsIso C (C.comp a b)) (hbc : IsIso C (C.comp b c)) : IsIso C a ∧ IsIso C b := by
  -- b has left inverse and right inverse
  let l := C.comp (inv hab) a
  let r := C.comp c (inv hbc)
  have hl : C.comp l b = C.id Y := by
    show C.comp (C.comp (inv hab) a) b = _; rw [C.assoc, inv_hom]
  have hr : C.comp b r = C.id X := by
    show C.comp b (C.comp c (inv hbc)) = _; rw [← C.assoc, hom_inv]
  have hlr : l = r := by
    have : C.comp (C.comp l b) r = C.comp l (C.comp b r) := C.assoc _ _ _
    rw [hl, hr, C.id_comp, C.comp_id] at this; exact this.symm
  have hb : IsIso C b := ⟨r, hr, hlr ▸ hl⟩
  exact ⟨isIso_of_comp_right hb hab, hb⟩

theorem iso_unique_inv {X Y : C.Obj} {f : C.Hom X Y} (h : IsIso C f) (g : C.Hom Y X)
    (e : C.comp f g = C.id X) : g = inv h := by
  have := cancel_left h (e.trans (hom_inv h).symm); exact this

/-- conjugation: if a;y = x;b with a,b iso then inv a ; x = y ; inv b -/
theorem conj {A B A' B' : C.Obj} {a : C.Hom A A'} {b : C.Hom B B'} {x : C.Hom A B}
    {y : C.Hom A' B'} (ha : IsIso C a) (hb : IsIso C b) (e : C.comp a y = C.comp x b) :
    C.comp (inv ha) x = C.comp y (inv hb) := by
  apply cancel_left ha
  apply cancel_right hb
  rw [hom_inv_assoc, C.assoc, C.assoc, inv_hom, C.comp_id]; exact e.symm

theorem cancel_mid {X Y Y' Z : C.Obj} (x : C.Hom X Y) {b : C.Hom Y' Y} (hb : IsIso C b)
    (y : C.Hom Y Z) : C.comp (C.comp x (inv hb)) (C.comp b y) = C.comp x y := by
  rw [C.assoc, inv_hom_assoc]

theorem inv_eq_of {X Y : C.Obj} {f : C.Hom X Y} (h h' : IsIso C f) : inv h = inv h' := rfl

end CatLemmas

theorem ftr_iso {C : Cat.{v₁}} {D : Cat.{v₂}} (F : Ftr C D) {X Y : C.Obj} {f : C.Hom X Y}
    (h : IsIso C f) : IsIso D (F.map f) := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨F.map g, by rw [← F.map_comp, h1, F.map_id], by rw [← F.map_comp, h2, F.map_id]⟩

theorem NatTrans.ext' {C : Cat.{v₁}} {D : Cat.{v₂}} {F G : Ftr C D} (α β : NatTrans F G)
    (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α; cases β; congr; funext X; exact h X

-- ## Ho basics

section HoBasics
variable {M : HomotopicalCat.{v}}

def loc {X Y : M.Obj} (f : M.Hom X Y) : (Ho M).Hom X Y := (locFtr M).map f

theorem loc_comp {X Y Z : M.Obj} (f : M.Hom X Y) (g : M.Hom Y Z) :
    loc (M.comp f g) = (Ho M).comp (loc f) (loc g) := (locFtr M).map_comp f g

theorem loc_id (X : M.Obj) : loc (M.id X) = (Ho M).id X := (locFtr M).map_id X

theorem loc_hoInv {X Y : M.Obj} (w : M.Hom X Y) (hw : M.W w) :
    (Ho M).comp (loc w) (hoInv M w hw) = (Ho M).id X :=
  Quot.sound (HoRel.fwd_bwd w hw (.nil X))

theorem hoInv_loc {X Y : M.Obj} (w : M.Hom X Y) (hw : M.W w) :
    (Ho M).comp (hoInv M w hw) (loc w) = (Ho M).id Y :=
  Quot.sound (HoRel.bwd_fwd w hw (.nil Y))

theorem isIso_loc {X Y : M.Obj} {w : M.Hom X Y} (hw : M.W w) : IsIso (Ho M) (loc w) :=
  ⟨hoInv M w hw, loc_hoInv w hw, hoInv_loc w hw⟩

theorem hoInv_eq {X Y : M.Obj} {w : M.Hom X Y} (hw : M.W w) :
    hoInv M w hw = inv (isIso_loc hw) :=
  iso_unique_inv _ _ (loc_hoInv w hw)

theorem mk_fwd {X Y Z : M.Obj} (f : M.Hom X Y) (p : ZigZag M Y Z) :
    (Quot.mk _ (ZigZag.fwd f p) : (Ho M).Hom X Z) = (Ho M).comp (loc f) (Quot.mk _ p) := rfl

theorem mk_bwd {X Y Z : M.Obj} (w : M.Hom Y X) (hw : M.W w) (p : ZigZag M Y Z) :
    (Quot.mk _ (ZigZag.bwd w hw p) : (Ho M).Hom X Z) = (Ho M).comp (hoInv M w hw) (Quot.mk _ p) :=
  rfl

theorem mk_nil (X : M.Obj) : (Quot.mk _ (ZigZag.nil X) : (Ho M).Hom X X) = (Ho M).id X := rfl

/-- induction principle for Ho morphisms -/
theorem ho_ind (P : ∀ {X Y : (Ho M).Obj}, (Ho M).Hom X Y → Prop)
    (hid : ∀ X : (Ho M).Obj, P ((Ho M).id X))
    (hfwd : ∀ {X Y Z : (Ho M).Obj} (f : M.Hom X Y) (h : (Ho M).Hom Y Z), P h →
      P ((Ho M).comp (loc f) h))
    (hbwd : ∀ {X Y Z : (Ho M).Obj} (w : M.Hom Y X) (hw : M.W w) (h : (Ho M).Hom Y Z), P h →
      P ((Ho M).comp (hoInv M w hw) h))
    {X Y : (Ho M).Obj} (h : (Ho M).Hom X Y) : P h := by
  induction h using Quot.ind with
  | _ p =>
    induction p with
    | nil X => exact hid X
    | fwd f p ih => exact hfwd f _ ih
    | bwd w hw p ih => exact hbwd w hw _ ih

end HoBasics

-- ## Lifting functors to Ho

section Lift
variable {M : HomotopicalCat.{v₁}} {D : Cat.{v₂}} (K : Ftr M.toCat D)
  (hK : ∀ {X Y : M.Obj} (w : M.Hom X Y), M.W w → IsIso D (K.map w))

noncomputable def zzMap : ∀ {X Y : M.Obj}, ZigZag M X Y → D.Hom (K.obj X) (K.obj Y)
  | _, _, .nil X => D.id (K.obj X)
  | _, _, .fwd f p => D.comp (K.map f) (zzMap p)
  | _, _, .bwd w hw p => D.comp (inv (hK w hw)) (zzMap p)

theorem zzMap_rel {X Y : M.Obj} {p q : ZigZag M X Y} (h : HoRel M p q) :
    zzMap K hK p = zzMap K hK q := by
  induction h with
  | id_fwd p => simp only [zzMap]; rw [K.map_id, D.id_comp]
  | comp_fwd f g p => simp only [zzMap]; rw [K.map_comp, D.assoc]
  | bwd_fwd w hw p => simp only [zzMap]; rw [inv_hom_assoc]
  | fwd_bwd w hw p => simp only [zzMap]; rw [hom_inv_assoc]
  | cong_fwd f _ ih => simp only [zzMap]; rw [ih]
  | cong_bwd w hw _ ih => simp only [zzMap]; rw [ih]

theorem zzMap_append {X Y Z : M.Obj} (p : ZigZag M X Y) (q : ZigZag M Y Z) :
    zzMap K hK (p.append q) = D.comp (zzMap K hK p) (zzMap K hK q) := by
  induction p with
  | nil _ => simp only [ZigZag.append, zzMap]; rw [D.id_comp]
  | fwd f p ih => simp only [ZigZag.append, zzMap]; rw [ih, D.assoc]
  | bwd w hw p ih => simp only [ZigZag.append, zzMap]; rw [ih, D.assoc]

noncomputable def liftHo : Ftr (Ho M) D where
  obj X := K.obj X
  map {X Y} h := Quot.lift (zzMap K hK) (fun _ _ r => zzMap_rel K hK r) h
  map_id X := rfl
  map_comp f g := by
    induction f using Quot.ind with
    | _ p =>
      induction g using Quot.ind with
      | _ q => exact zzMap_append K hK p q

theorem liftHo_loc {X Y : M.Obj} (f : M.Hom X Y) : (liftHo K hK).map (loc f) = K.map f := by
  show D.comp (K.map f) (D.id _) = _; rw [D.comp_id]

end Lift

-- ## Naturality on Ho from naturality on loc

theorem G_loc_comp {M : HomotopicalCat.{v₁}} {D : Cat.{v₂}} (G : Ftr (Ho M) D)
    {X Y Z : M.Obj} (f : M.Hom X Y) (g : M.Hom Y Z) :
    G.map (loc (M.comp f g)) = D.comp (G.map (loc f)) (G.map (loc g)) := by
  rw [loc_comp]; exact G.map_comp _ _

theorem G_eq {M : HomotopicalCat.{v₁}} {D : Cat.{v₂}} (G : Ftr (Ho M) D)
    {A B B' C : M.Obj} {g : M.Hom A B} {h : M.Hom B C} {g' : M.Hom A B'}
    {h' : M.Hom B' C} (e : M.comp g h = M.comp g' h') :
    D.comp (G.map (loc g)) (G.map (loc h)) = D.comp (G.map (loc g')) (G.map (loc h')) := by
  rw [← G_loc_comp, ← G_loc_comp, e]

theorem ho_nat {M : HomotopicalCat.{v₁}} {D : Cat.{v₂}} (G H : Ftr (Ho M) D)
    (app : ∀ X : (Ho M).Obj, D.Hom (G.obj X) (H.obj X))
    (hnat : ∀ {X Y : (Ho M).Obj} (f : M.Hom X Y),
      D.comp (G.map (loc f)) (app Y) = D.comp (app X) (H.map (loc f)))
    {X Y : (Ho M).Obj} (h : (Ho M).Hom X Y) :
    D.comp (G.map h) (app Y) = D.comp (app X) (H.map h) := by
  induction h using ho_ind with
  | hid X => rw [G.map_id, H.map_id, D.id_comp, D.comp_id]
  | hfwd f h ih => rw [G.map_comp, H.map_comp, D.assoc, ih, ← D.assoc, hnat, D.assoc]
  | hbwd w hw h ih =>
    rw [G.map_comp, H.map_comp, D.assoc, ih, ← D.assoc, ← D.assoc]
    congr 1
    -- naturality for hoInv w from loc w
    have hG : IsIso D (G.map (loc w)) := ftr_iso G (isIso_loc hw)
    have hH : IsIso D (H.map (loc w)) := ftr_iso H (isIso_loc hw)
    have e1 : G.map (hoInv M w hw) = inv hG := by
      apply iso_unique_inv; rw [← G.map_comp]; exact (congrArg G.map (loc_hoInv w hw)).trans (G.map_id _)
    have e2 : H.map (hoInv M w hw) = inv hH := by
      apply iso_unique_inv; rw [← H.map_comp]; exact (congrArg H.map (loc_hoInv w hw)).trans (H.map_id _)
    rw [e1, e2]
    exact conj hG hH (hnat w)

def hoNatTrans {M : HomotopicalCat.{v₁}} {D : Cat.{v₂}} (G H : Ftr (Ho M) D)
    (app : ∀ X : (Ho M).Obj, D.Hom (G.obj X) (H.obj X))
    (hnat : ∀ {X Y : (Ho M).Obj} (f : M.Hom X Y),
      D.comp (G.map (loc f)) (app Y) = D.comp (app X) (H.map (loc f))) : NatTrans G H where
  app := app
  naturality h := ho_nat G H app hnat h

-- ## NatTrans algebra
section NatAlg
variable {C : Cat.{v₁}} {D : Cat.{v₂}} {E : Cat.{v₃}}

theorem vcomp_assoc {F G H K : Ftr C D} (α : NatTrans F G) (β : NatTrans G H) (γ : NatTrans H K) :
    vcomp (vcomp α β) γ = vcomp α (vcomp β γ) :=
  NatTrans.ext' _ _ (fun X => D.assoc _ _ _)

theorem vcomp_id {F G : Ftr C D} (α : NatTrans F G) : vcomp α (idNat G) = α :=
  NatTrans.ext' _ _ (fun X => D.comp_id _)

theorem id_vcomp {F G : Ftr C D} (α : NatTrans F G) : vcomp (idNat F) α = α :=
  NatTrans.ext' _ _ (fun X => D.id_comp _)

theorem whisker_vcomp (H : Ftr E C) {F G K : Ftr C D} (α : NatTrans F G) (β : NatTrans G K) :
    whiskerLeft H (vcomp α β) = vcomp (whiskerLeft H α) (whiskerLeft H β) :=
  NatTrans.ext' _ _ (fun X => rfl)

theorem whisker_id (H : Ftr E C) (F : Ftr C D) :
    whiskerLeft H (idNat F) = idNat (compFtr H F) :=
  NatTrans.ext' _ _ (fun X => rfl)

end NatAlg

-- ## Abstract uniqueness of total derived functors

theorem left_unique {M : HomotopicalCat.{v₁}} {N : HomotopicalCat.{v₂}}
    {F : Ftr M.toCat N.toCat} {LF LF' : Ftr (Ho M) (Ho N)}
    {ε : NatTrans (compFtr (locFtr M) LF) (compFtr F (locFtr N))}
    {ε' : NatTrans (compFtr (locFtr M) LF') (compFtr F (locFtr N))}
    (h : IsTotalLeftDerived F LF ε) (h' : IsTotalLeftDerived F LF' ε') :
    ∃ (α : NatTrans LF LF'),
      IsNatIso α ∧ vcomp (whiskerLeft (locFtr M) α) ε' = ε ∧
      ∀ (α' : NatTrans LF LF'), vcomp (whiskerLeft (locFtr M) α') ε' = ε → α' = α := by
  obtain ⟨a, ha⟩ := (h' LF ε).1
  obtain ⟨b, hb⟩ := (h LF' ε').1
  have hab : vcomp a b = idNat LF := by
    apply (h LF ε).2
    · rw [whisker_vcomp, vcomp_assoc, hb, ha]
    · rw [whisker_id, id_vcomp]
  have hba : vcomp b a = idNat LF' := by
    apply (h' LF' ε').2
    · rw [whisker_vcomp, vcomp_assoc, ha, hb]
    · rw [whisker_id, id_vcomp]
  refine ⟨a, fun X => ⟨b.app X, ?_, ?_⟩, ha, fun α' hα' => (h' LF ε).2 α' a hα' ha⟩
  · exact congrArg (fun t : NatTrans LF LF => t.app X) hab
  · exact congrArg (fun t : NatTrans LF' LF' => t.app X) hba

theorem right_unique {M : HomotopicalCat.{v₁}} {N : HomotopicalCat.{v₂}}
    {G : Ftr M.toCat N.toCat} {RG RG' : Ftr (Ho M) (Ho N)}
    {η : NatTrans (compFtr G (locFtr N)) (compFtr (locFtr M) RG)}
    {η' : NatTrans (compFtr G (locFtr N)) (compFtr (locFtr M) RG')}
    (h : IsTotalRightDerived G RG η) (h' : IsTotalRightDerived G RG' η') :
    ∃ (β : NatTrans RG RG'),
      IsNatIso β ∧ vcomp η (whiskerLeft (locFtr M) β) = η' ∧
      ∀ (β' : NatTrans RG RG'), vcomp η (whiskerLeft (locFtr M) β') = η' → β' = β := by
  obtain ⟨a, ha⟩ := (h RG' η').1
  obtain ⟨b, hb⟩ := (h' RG η).1
  have hab : vcomp a b = idNat RG := by
    apply (h RG η).2
    · rw [whisker_vcomp, ← vcomp_assoc, ha, hb]
    · rw [whisker_id, vcomp_id]
  have hba : vcomp b a = idNat RG' := by
    apply (h' RG' η').2
    · rw [whisker_vcomp, ← vcomp_assoc, hb, ha]
    · rw [whisker_id, vcomp_id]
  refine ⟨a, fun X => ⟨b.app X, ?_, ?_⟩, ha, fun β' hβ' => (h RG' η').2 β' a hβ' ha⟩
  · exact congrArg (fun t : NatTrans RG RG => t.app X) hab
  · exact congrArg (fun t : NatTrans RG' RG' => t.app X) hba

-- ## Left deformations
section LeftDef
variable {M : HomotopicalCat.{v₁}} {N : HomotopicalCat.{v₂}} {F : Ftr M.toCat N.toCat}
  (dQ : LeftDeformation M N F)

theorem LQ_W {X Y : M.Obj} {w : M.Hom X Y} (hw : M.W w) : M.W (dQ.Q.map w) := by
  have hnat : M.comp (dQ.Q.map w) (dQ.q.app Y) = M.comp (dQ.q.app X) w := dQ.q.naturality w
  have h2 : M.W (M.comp (dQ.q.app X) w) := M.W_comp (dQ.q_weq X) hw
  rw [← hnat] at h2
  exact M.W_right_cancel (dQ.q_weq Y) h2

theorem LFQ_W {X Y : M.Obj} {w : M.Hom X Y} (hw : M.W w) : N.W (F.map (dQ.Q.map w)) :=
  dQ.F_homotopical_on_Sub _ (dQ.Q_mem _) (dQ.Q_mem _) (LQ_W dQ hw)

/-- push an M-equation through loc ∘ F -/
theorem locF_eq {A B B' C : M.Obj} {g : M.Hom A B} {h : M.Hom B C} {g' : M.Hom A B'}
    {h' : M.Hom B' C} (e : M.comp g h = M.comp g' h') :
    (Ho N).comp (loc (F.map g)) (loc (F.map h)) = (Ho N).comp (loc (F.map g')) (loc (F.map h')) := by
  rw [← loc_comp, ← loc_comp, ← F.map_comp, ← F.map_comp, e]

theorem qnat {X Y : M.Obj} (f : M.Hom X Y) :
    M.comp (dQ.Q.map f) (dQ.q.app Y) = M.comp (dQ.q.app X) f := dQ.q.naturality f

/-- key: F(Q q_X) = F(q_{QX}) in Ho N -/
theorem L_key (X : M.Obj) :
    loc (F.map (dQ.Q.map (dQ.q.app X))) = loc (F.map (dQ.q.app (dQ.Q.obj X))) := by
  have ha : IsIso (Ho N) (loc (F.map (dQ.Q.map (dQ.q.app X)))) := isIso_loc (LFQ_W dQ (dQ.q_weq X))
  have hb : IsIso (Ho N) (loc (F.map (dQ.q.app (dQ.Q.obj X)))) :=
    isIso_loc (dQ.F_homotopical_on_Sub _ (dQ.Q_mem _) (dQ.Q_mem _) (dQ.q_weq _))
  have hx : IsIso (Ho N) (loc (F.map (dQ.q.app (dQ.Q.obj (dQ.Q.obj X))))) :=
    isIso_loc (dQ.F_homotopical_on_Sub _ (dQ.Q_mem _) (dQ.Q_mem _) (dQ.q_weq _))
  -- e1 : F QQq_X = F Q q_QX
  have e1 : loc (F.map (dQ.Q.map (dQ.Q.map (dQ.q.app X)))) =
      loc (F.map (dQ.Q.map (dQ.q.app (dQ.Q.obj X)))) := by
    apply cancel_right ha
    apply locF_eq
    exact ((dQ.Q.map_comp _ _).symm.trans (congrArg dQ.Q.map (qnat dQ (dQ.q.app X)))).trans
      (dQ.Q.map_comp _ _)
  have e2 : loc (F.map (dQ.Q.map (dQ.q.app (dQ.Q.obj X)))) =
      loc (F.map (dQ.q.app (dQ.Q.obj (dQ.Q.obj X)))) := by
    apply cancel_right hb
    apply locF_eq
    exact qnat dQ (dQ.q.app (dQ.Q.obj X))
  have e3 := locF_eq (F := F) (qnat dQ (dQ.Q.map (dQ.q.app X)))
  rw [e1, e2] at e3
  exact (cancel_left hx e3).symm

noncomputable def LK : Ftr M.toCat (Ho N) := compFtr (compFtr dQ.Q F) (locFtr N)

theorem LK_iso {X Y : M.Obj} (w : M.Hom X Y) (hw : M.W w) : IsIso (Ho N) ((LK dQ).map w) :=
  isIso_loc (LFQ_W dQ hw)

noncomputable def LF : Ftr (Ho M) (Ho N) := liftHo (LK dQ) (LK_iso dQ)

theorem LF_loc {X Y : M.Obj} (f : M.Hom X Y) :
    (LF dQ).map (loc f) = loc (F.map (dQ.Q.map f)) := liftHo_loc _ _ f

noncomputable def Leps : NatTrans (compFtr (locFtr M) (LF dQ)) (compFtr F (locFtr N)) where
  app X := loc (F.map (dQ.q.app X))
  naturality {X Y} f := by
    show (Ho N).comp ((LF dQ).map (loc f)) _ = (Ho N).comp _ (loc (F.map f))
    rw [LF_loc]
    exact locF_eq (qnat dQ f)

theorem L_total : IsTotalLeftDerived F (LF dQ) (Leps dQ) := by
  intro G α
  have hG : ∀ X : M.Obj, IsIso (Ho N) (G.map (loc (dQ.q.app X))) :=
    fun X => ftr_iso G (isIso_loc (dQ.q_weq X))
  -- alpha naturality in usable form
  have αn : ∀ {X Y : M.Obj} (f : M.Hom X Y), (Ho N).comp (G.map (loc f)) (α.app Y) =
      (Ho N).comp (α.app X) (loc (F.map f)) := fun f => α.naturality f
  have Gq : ∀ {X Y : M.Obj} (f : M.Hom X Y),
      (Ho N).comp (G.map (loc (dQ.q.app X))) (G.map (loc f)) =
      (Ho N).comp (G.map (loc (dQ.Q.map f))) (G.map (loc (dQ.q.app Y))) := by
    intro X Y f
    exact G_eq G (qnat dQ f).symm
  let app : ∀ X : (Ho M).Obj, (Ho N).Hom (G.obj X) ((LF dQ).obj X) :=
    fun X => (Ho N).comp (inv (hG X)) (α.app (dQ.Q.obj X))
  have hnat : ∀ {X Y : M.Obj} (f : M.Hom X Y),
      (Ho N).comp (G.map (loc f)) (app Y) = (Ho N).comp (app X) ((LF dQ).map (loc f)) := by
    intro X Y f
    simp only [app]
    erw [LF_loc, ← (Ho N).assoc, ← conj (hG X) (hG Y) (Gq f), (Ho N).assoc, αn, (Ho N).assoc]; rfl
  have hβ_eq : ∀ β : NatTrans G (LF dQ),
      vcomp (whiskerLeft (locFtr M) β) (Leps dQ) = α → ∀ X : M.Obj, β.app X = app X := by
    intro β hβ X
    have e0 : ∀ Y : M.Obj, (Ho N).comp (β.app Y) (loc (F.map (dQ.q.app Y))) = α.app Y :=
      fun Y => congrArg (fun t : NatTrans _ _ => t.app Y) hβ
    have e1 : (Ho N).comp (G.map (loc (dQ.q.app X))) (β.app X) =
        (Ho N).comp (β.app (dQ.Q.obj X)) (loc (F.map (dQ.Q.map (dQ.q.app X)))) := by
      have := β.naturality (loc (dQ.q.app X))
      erw [LF_loc] at this
      exact this
    erw [L_key, e0] at e1
    simp only [app]
    erw [← e1, inv_hom_assoc]
  refine ⟨⟨hoNatTrans G (LF dQ) app (fun f => hnat f), ?_⟩, ?_⟩
  · apply NatTrans.ext'
    intro X
    show (Ho N).comp ((Ho N).comp (inv (hG X)) (α.app (dQ.Q.obj X))) (loc (F.map (dQ.q.app X))) = _
    erw [(Ho N).assoc, ← αn, inv_hom_assoc]; rfl
  · intro β₁ β₂ h1 h2
    apply NatTrans.ext'
    intro X
    rw [hβ_eq β₁ h1 X, hβ_eq β₂ h2 X]

end LeftDef

-- ## Right deformations
section RightDef
variable {M : HomotopicalCat.{v₁}} {N : HomotopicalCat.{v₂}} {G : Ftr M.toCat N.toCat}
  (dR : RightDeformation M N G)

theorem RR_W {X Y : M.Obj} {w : M.Hom X Y} (hw : M.W w) : M.W (dR.R.map w) := by
  have hnat : M.comp w (dR.r.app Y) = M.comp (dR.r.app X) (dR.R.map w) := dR.r.naturality w
  have h2 : M.W (M.comp w (dR.r.app Y)) := M.W_comp hw (dR.r_weq Y)
  rw [hnat] at h2
  exact M.W_left_cancel (dR.r_weq X) h2

theorem RGR_W {X Y : M.Obj} {w : M.Hom X Y} (hw : M.W w) : N.W (G.map (dR.R.map w)) :=
  dR.G_homotopical_on_Sub _ (dR.R_mem _) (dR.R_mem _) (RR_W dR hw)

theorem rnat {X Y : M.Obj} (f : M.Hom X Y) :
    M.comp f (dR.r.app Y) = M.comp (dR.r.app X) (dR.R.map f) := dR.r.naturality f

theorem R_key (X : M.Obj) :
    loc (G.map (dR.R.map (dR.r.app X))) = loc (G.map (dR.r.app (dR.R.obj X))) := by
  have ha : IsIso (Ho N) (loc (G.map (dR.R.map (dR.r.app X)))) := isIso_loc (RGR_W dR (dR.r_weq X))
  have hb : IsIso (Ho N) (loc (G.map (dR.r.app (dR.R.obj X)))) :=
    isIso_loc (dR.G_homotopical_on_Sub _ (dR.R_mem _) (dR.R_mem _) (dR.r_weq _))
  have hx : IsIso (Ho N) (loc (G.map (dR.r.app (dR.R.obj (dR.R.obj X))))) :=
    isIso_loc (dR.G_homotopical_on_Sub _ (dR.R_mem _) (dR.R_mem _) (dR.r_weq _))
  have e1 : loc (G.map (dR.R.map (dR.r.app (dR.R.obj X)))) =
      loc (G.map (dR.R.map (dR.R.map (dR.r.app X)))) := by
    apply cancel_left ha
    apply locF_eq
    exact ((dR.R.map_comp _ _).symm.trans (congrArg dR.R.map (rnat dR (dR.r.app X)))).trans
      (dR.R.map_comp _ _)
  have e2 : loc (G.map (dR.r.app (dR.R.obj (dR.R.obj X)))) =
      loc (G.map (dR.R.map (dR.r.app (dR.R.obj X)))) := by
    apply cancel_left hb
    apply locF_eq
    exact rnat dR (dR.r.app (dR.R.obj X))
  have e3 := locF_eq (F := G) (rnat dR (dR.R.map (dR.r.app X)))
  rw [← e1, ← e2] at e3
  exact cancel_right hx e3

noncomputable def RK : Ftr M.toCat (Ho N) := compFtr (compFtr dR.R G) (locFtr N)

theorem RK_iso {X Y : M.Obj} (w : M.Hom X Y) (hw : M.W w) : IsIso (Ho N) ((RK dR).map w) :=
  isIso_loc (RGR_W dR hw)

noncomputable def RGF : Ftr (Ho M) (Ho N) := liftHo (RK dR) (RK_iso dR)

theorem RGF_loc {X Y : M.Obj} (f : M.Hom X Y) :
    (RGF dR).map (loc f) = loc (G.map (dR.R.map f)) := liftHo_loc _ _ f

noncomputable def Reta : NatTrans (compFtr G (locFtr N)) (compFtr (locFtr M) (RGF dR)) where
  app X := loc (G.map (dR.r.app X))
  naturality {X Y} f := by
    show (Ho N).comp (loc (G.map f)) _ = (Ho N).comp _ ((RGF dR).map (loc f))
    rw [RGF_loc]
    exact locF_eq (rnat dR f)

theorem R_total : IsTotalRightDerived G (RGF dR) (Reta dR) := by
  intro H α
  have hH : ∀ X : M.Obj, IsIso (Ho N) (H.map (loc (dR.r.app X))) :=
    fun X => ftr_iso H (isIso_loc (dR.r_weq X))
  have αn : ∀ {X Y : M.Obj} (f : M.Hom X Y), (Ho N).comp (loc (G.map f)) (α.app Y) =
      (Ho N).comp (α.app X) (H.map (loc f)) := fun f => α.naturality f
  have Hr : ∀ {X Y : M.Obj} (f : M.Hom X Y),
      (Ho N).comp (H.map (loc (dR.r.app X))) (H.map (loc (dR.R.map f))) =
      (Ho N).comp (H.map (loc f)) (H.map (loc (dR.r.app Y))) := by
    intro X Y f
    exact G_eq H (rnat dR f).symm
  let app : ∀ X : (Ho M).Obj, (Ho N).Hom ((RGF dR).obj X) (H.obj X) :=
    fun X => (Ho N).comp (α.app (dR.R.obj X)) (inv (hH X))
  have hnat : ∀ {X Y : M.Obj} (f : M.Hom X Y),
      (Ho N).comp ((RGF dR).map (loc f)) (app Y) = (Ho N).comp (app X) (H.map (loc f)) := by
    intro X Y f
    simp only [app]
    erw [RGF_loc, ← (Ho N).assoc, αn, (Ho N).assoc, (Ho N).assoc, conj (hH X) (hH Y) (Hr f)]; rfl
  have hβ_eq : ∀ β : NatTrans (RGF dR) H,
      vcomp (Reta dR) (whiskerLeft (locFtr M) β) = α → ∀ X : M.Obj, β.app X = app X := by
    intro β hβ X
    have e0 : ∀ Y : M.Obj, (Ho N).comp (loc (G.map (dR.r.app Y))) (β.app Y) = α.app Y :=
      fun Y => congrArg (fun t : NatTrans _ _ => t.app Y) hβ
    have e1 : (Ho N).comp (loc (G.map (dR.R.map (dR.r.app X)))) (β.app (dR.R.obj X)) =
        (Ho N).comp (β.app X) (H.map (loc (dR.r.app X))) := by
      have := β.naturality (loc (dR.r.app X))
      erw [RGF_loc] at this
      exact this
    erw [R_key, e0] at e1
    simp only [app]
    erw [e1, (Ho N).assoc, hom_inv, (Ho N).comp_id]
  refine ⟨⟨hoNatTrans (RGF dR) H app (fun f => hnat f), ?_⟩, ?_⟩
  · apply NatTrans.ext'
    intro X
    show (Ho N).comp (loc (G.map (dR.r.app X))) ((Ho N).comp (α.app (dR.R.obj X)) (inv (hH X))) = _
    erw [← (Ho N).assoc, αn, (Ho N).assoc, hom_inv, (Ho N).comp_id]; rfl
  · intro β₁ β₂ h1 h2
    apply NatTrans.ext'
    intro X
    rw [hβ_eq β₁ h1 X, hβ_eq β₂ h2 X]

end RightDef

-- ## Mixed comparison maps are Ho-isos (2-out-of-6)

theorem L_mixed {M : HomotopicalCat.{v₁}} {N : HomotopicalCat.{v₂}} {F : Ftr M.toCat N.toCat}
    (d₁ d₂ : LeftDeformation M N F) (X : M.Obj) :
    IsIso (Ho N) (loc (F.map (d₂.q.app (d₁.Q.obj X)))) := by
  let a := d₂.q.app (d₁.Q.obj X)
  let b := d₁.q.app (d₂.Q.obj (d₁.Q.obj X))
  let c := d₂.q.app (d₁.Q.obj (d₂.Q.obj (d₁.Q.obj X)))
  have hba : IsIso (Ho N) ((Ho N).comp (loc (F.map b)) (loc (F.map a))) := by
    rw [locF_eq (qnat d₁ a).symm]
    exact isIso_comp (isIso_loc (LFQ_W d₁ (d₂.q_weq _)))
      (isIso_loc (d₁.F_homotopical_on_Sub _ (d₁.Q_mem _) (d₁.Q_mem _) (d₁.q_weq _)))
  have hcb : IsIso (Ho N) ((Ho N).comp (loc (F.map c)) (loc (F.map b))) := by
    rw [locF_eq (qnat d₂ b).symm]
    exact isIso_comp (isIso_loc (LFQ_W d₂ (d₁.q_weq _)))
      (isIso_loc (d₂.F_homotopical_on_Sub _ (d₂.Q_mem _) (d₂.Q_mem _) (d₂.q_weq _)))
  exact isIso_of_comp_left (two_of_six hcb hba).2 hba

theorem R_mixed {M : HomotopicalCat.{v₁}} {N : HomotopicalCat.{v₂}} {G : Ftr M.toCat N.toCat}
    (d₁ d₂ : RightDeformation M N G) (X : M.Obj) :
    IsIso (Ho N) (loc (G.map (d₂.r.app (d₁.R.obj X)))) := by
  let a := d₂.r.app (d₁.R.obj X)
  let b := d₁.r.app (d₂.R.obj (d₁.R.obj X))
  let c := d₂.r.app (d₁.R.obj (d₂.R.obj (d₁.R.obj X)))
  have hab : IsIso (Ho N) ((Ho N).comp (loc (G.map a)) (loc (G.map b))) := by
    rw [locF_eq (rnat d₁ a)]
    exact isIso_comp
      (isIso_loc (d₁.G_homotopical_on_Sub _ (d₁.R_mem _) (d₁.R_mem _) (d₁.r_weq _)))
      (isIso_loc (RGR_W d₁ (d₂.r_weq _)))
  have hbc : IsIso (Ho N) ((Ho N).comp (loc (G.map b)) (loc (G.map c))) := by
    rw [locF_eq (rnat d₂ b)]
    exact isIso_comp
      (isIso_loc (d₂.G_homotopical_on_Sub _ (d₂.R_mem _) (d₂.R_mem _) (d₂.r_weq _)))
      (isIso_loc (RGR_W d₂ (d₁.r_weq _)))
  exact (two_of_six hab hbc).1

-- ## Postcomposition functors

def wR {I : Cat.{0}} {A : Cat.{v₁}} {B : Cat.{v₂}} {E E' : Ftr I A} (φ : NatTrans E E')
    (K : Ftr A B) : NatTrans (compFtr E K) (compFtr E' K) where
  app i := K.map (φ.app i)
  naturality u := by
    show B.comp (K.map (E.map u)) (K.map (φ.app _)) = B.comp (K.map (φ.app _)) (K.map (E'.map u))
    rw [← K.map_comp, ← K.map_comp, φ.naturality]

def postF (I : Cat.{0}) {A : Cat.{v₁}} {B : Cat.{v₂}} (K : Ftr A B) :
    Ftr (DiagCat I A) (DiagCat I B) where
  obj E := compFtr E K
  map φ := wR φ K
  map_id E := NatTrans.ext' _ _ (fun i => K.map_id _)
  map_comp φ ψ := NatTrans.ext' _ _ (fun i => K.map_comp _ _)

-- ## Generic descent-map algebra over an arbitrary homotopical category
section Gen
variable {A : HomotopicalCat.{v₁}} {N : HomotopicalCat.{v₂}} {F : Ftr A.toCat N.toCat}

def LqA (dQ : LeftDeformation A N F) {X Y : A.Obj} (g : A.Hom X Y) :
    (Ho N).Hom (F.obj (dQ.Q.obj X)) (F.obj (dQ.Q.obj Y)) :=
  loc (F.map (dQ.Q.map g))

theorem LqA_comp (dQ : LeftDeformation A N F) {X Y Z : A.Obj} (g : A.Hom X Y) (h : A.Hom Y Z) :
    LqA dQ (A.comp g h) = (Ho N).comp (LqA dQ g) (LqA dQ h) := by
  unfold LqA; rw [dQ.Q.map_comp, F.map_comp, loc_comp]

theorem LqA_eq (dQ : LeftDeformation A N F) {X B B' Z : A.Obj} {g : A.Hom X B} {h : A.Hom B Z}
    {g' : A.Hom X B'} {h' : A.Hom B' Z} (e : A.comp g h = A.comp g' h') :
    (Ho N).comp (LqA dQ g) (LqA dQ h) = (Ho N).comp (LqA dQ g') (LqA dQ h') := by
  rw [← LqA_comp, ← LqA_comp, e]

theorem LqA_iso (dQ : LeftDeformation A N F) {X Y : A.Obj} {g : A.Hom X Y} (hg : A.W g) :
    IsIso (Ho N) (LqA dQ g) := isIso_loc (LFQ_W dQ hg)

theorem hoInv_LqA (dQ : LeftDeformation A N F) {X Y : A.Obj} {g : A.Hom X Y} (hg : A.W g) :
    hoInv N (F.map (dQ.Q.map g)) (LFQ_W dQ hg) = inv (LqA_iso dQ hg) := hoInv_eq _

noncomputable def gdA (dQ : LeftDeformation A N F) {P R C : A.Obj} (π : A.Hom P R)
    (ρ : A.Hom C R) (hρ : A.W ρ) {Y : N.Obj} (t : N.Hom (F.obj C) Y) :
    (Ho N).Hom (F.obj (dQ.Q.obj P)) Y :=
  (Ho N).comp ((Ho N).comp (LqA dQ π) (hoInv N (F.map (dQ.Q.map ρ)) (LFQ_W dQ hρ)))
    (loc (N.comp (F.map (dQ.q.app C)) t))

theorem gdA_change (dQ : LeftDeformation A N F) {P R P' R' C : A.Obj} {π : A.Hom P R}
    {ρ : A.Hom C R} (hρ : A.W ρ) {π' : A.Hom P' R'} {ρ' : A.Hom C R'} (hρ' : A.W ρ')
    {Y : N.Obj} (t : N.Hom (F.obj C) Y) (φP : A.Hom P P') (φR : A.Hom R R')
    (hπ : A.comp π φR = A.comp φP π') (hc : A.comp ρ φR = ρ') :
    gdA dQ π ρ hρ t = (Ho N).comp (LqA dQ φP) (gdA dQ π' ρ' hρ' t) := by
  unfold gdA
  have e1 := LqA_eq dQ hπ
  have h2 : inv (LqA_iso dQ hρ) = (Ho N).comp (LqA dQ φR) (inv (LqA_iso dQ hρ')) := by
    symm
    apply iso_unique_inv
    erw [← (Ho N).assoc, ← LqA_comp, hc, hom_inv]
  erw [hoInv_LqA dQ hρ, hoInv_LqA dQ hρ', h2]
  erw [← (Ho N).assoc (LqA dQ π) (LqA dQ φR), e1, (Ho N).assoc (LqA dQ φP),
    (Ho N).assoc (LqA dQ φP)]

section QChange
variable (d₁ d₂ : LeftDeformation A N F)

noncomputable def βQ (X : A.Obj) : (Ho N).Hom (F.obj (d₁.Q.obj X)) (F.obj (d₂.Q.obj X)) :=
  (Ho N).comp (inv (L_mixed d₁ d₂ X)) (LqA d₂ (d₁.q.app X))

theorem βQ_iso (X : A.Obj) : IsIso (Ho N) (βQ d₁ d₂ X) :=
  isIso_comp (isIso_inv _) (LqA_iso d₂ (d₁.q_weq X))

theorem βQ_nat {X Y : A.Obj} (g : A.Hom X Y) :
    (Ho N).comp (LqA d₁ g) (βQ d₁ d₂ Y) = (Ho N).comp (βQ d₁ d₂ X) (LqA d₂ g) := by
  have m_nat : (Ho N).comp (loc (F.map (d₂.q.app (d₁.Q.obj X)))) (LqA d₁ g) =
      (Ho N).comp (LqA d₂ (d₁.Q.map g)) (loc (F.map (d₂.q.app (d₁.Q.obj Y)))) :=
    (locF_eq (F := F) (qnat d₂ (d₁.Q.map g))).symm
  have n_nat : (Ho N).comp (LqA d₂ (d₁.q.app X)) (LqA d₂ g) =
      (Ho N).comp (LqA d₂ (d₁.Q.map g)) (LqA d₂ (d₁.q.app Y)) :=
    LqA_eq d₂ (qnat d₁ g).symm
  have k := conj (L_mixed d₁ d₂ X) (L_mixed d₁ d₂ Y) m_nat
  unfold βQ
  erw [← (Ho N).assoc (LqA d₁ g), ← k, (Ho N).assoc (inv (L_mixed d₁ d₂ X)), ← n_nat,
    (Ho N).assoc (inv (L_mixed d₁ d₂ X)) (LqA d₂ (d₁.q.app X))]; rfl

theorem βQ_c (C : A.Obj) {Y : N.Obj} (t : N.Hom (F.obj C) Y) :
    (Ho N).comp (βQ d₁ d₂ C) (loc (N.comp (F.map (d₂.q.app C)) t)) =
      loc (N.comp (F.map (d₁.q.app C)) t) := by
  apply cancel_left (L_mixed d₁ d₂ C)
  unfold βQ
  erw [(Ho N).assoc (inv (L_mixed d₁ d₂ C)), hom_inv_assoc]
  erw [loc_comp, loc_comp, ← (Ho N).assoc (LqA d₂ (d₁.q.app C)),
    ← (Ho N).assoc (loc (F.map (d₂.q.app (d₁.Q.obj C))))]
  congr 1
  exact locF_eq (F := F) (qnat d₂ (d₁.q.app C))

theorem gdA_Q {P R C : A.Obj} (π : A.Hom P R) (ρ : A.Hom C R) (hρ : A.W ρ) {Y : N.Obj}
    (t : N.Hom (F.obj C) Y) :
    gdA d₁ π ρ hρ t = (Ho N).comp (βQ d₁ d₂ P) (gdA d₂ π ρ hρ t) := by
  unfold gdA
  have k1 : ∀ {Z : N.Obj} (x : (Ho N).Hom (F.obj (d₂.Q.obj R)) Z),
      (Ho N).comp (LqA d₁ π) ((Ho N).comp (βQ d₁ d₂ R) x) =
      (Ho N).comp (βQ d₁ d₂ P) ((Ho N).comp (LqA d₂ π) x) := by
    intro Z x
    erw [← (Ho N).assoc (LqA d₁ π), βQ_nat, (Ho N).assoc (βQ d₁ d₂ P)]
  have k2 : ∀ {Z : N.Obj} (x : (Ho N).Hom (F.obj (d₂.Q.obj C)) Z),
      (Ho N).comp (inv (LqA_iso d₁ hρ)) ((Ho N).comp (βQ d₁ d₂ C) x) =
      (Ho N).comp (βQ d₁ d₂ R) ((Ho N).comp (inv (LqA_iso d₂ hρ)) x) := by
    intro Z x
    erw [← (Ho N).assoc (inv (LqA_iso d₁ hρ)), conj (LqA_iso d₁ hρ) (LqA_iso d₂ hρ) (βQ_nat d₁ d₂ ρ),
      (Ho N).assoc (βQ d₁ d₂ R)]
  erw [hoInv_LqA d₁ hρ, hoInv_LqA d₂ hρ, ← βQ_c d₁ d₂ C t]
  erw [(Ho N).assoc (LqA d₁ π), k2, k1, (Ho N).assoc (LqA d₂ π)]

end QChange
end Gen

section Descent
variable {M : HomotopicalCat.{v}} {I : Cat.{0}} (hColim : HasColimits M.toCat I)
  (hPB : HasPullbacks M.toCat)

abbrev DI (I : Cat.{0}) (M : HomotopicalCat.{v}) := HomotopicalDiagCat I M
abbrev DC (I : Cat.{0}) (M : HomotopicalCat.{v}) :=
  HomotopicalDiagCat I (HomotopicalDiagCat CospanShape M)

/-- Phi(E) = colim Q (pb ∘ E) -/
def Phi (dQ : LeftDeformation (DI I M) M hColim.colim) : Ftr (DC I M).toCat M.toCat :=
  compFtr (compFtr (postF I hPB.pb) dQ.Q) hColim.colim

def liftR (dQ : LeftDeformation (DI I M) M hColim.colim)
    (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb) :
    RightDeformation (DC I M) M (Phi hColim hPB dQ) where
  R := postF I dR.R
  r := {
    app := fun E => {
      app := fun i => dR.r.app (E.obj i)
      naturality := fun u => dR.r.naturality (E.map u) }
    naturality := fun φ => NatTrans.ext' _ _ (fun i => dR.r.naturality (φ.app i)) }
  r_weq E i := dR.r_weq (E.obj i)
  Sub E := ∀ i, dR.Sub (E.obj i)
  R_mem E i := dR.R_mem (E.obj i)
  G_homotopical_on_Sub {E E'} φ hE hE' hφ :=
    LFQ_W dQ (fun i => dR.G_homotopical_on_Sub (φ.app i) (hE i) (hE' i) (hφ i))


def piE (E : Ftr I (DiagCat CospanShape M.toCat)) :
    NatTrans (compFtr E hPB.pb) (compFtr E (evalRight M.toCat)) where
  app i := hPB.snd (E.obj i)
  naturality u := hPB.pb_map_snd (E.map u)

theorem descentMapSplit_eq (dQ_in dQ_out : LeftDeformation (DI I M) M hColim.colim)
    (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
    (X : Ftr I M.toCat) (Ybar : M.Obj)
    (f : M.Hom Ybar (hColim.colim.obj (dQ_in.Q.obj X))) :
    descentMapSplit hColim hPB dQ_in dQ_out dR X Ybar f =
      gdA (A := DI I M) dQ_out (piE hPB (compFtr (descentCospanDiagram hColim dQ_in X Ybar f) dR.R))
        (descentRightWeq hColim hPB dQ_in dR X Ybar f)
        (fun i => dR.r_weq ((descentCospanDiagram hColim dQ_in X Ybar f).obj i) .right)
        (colimFold hColim Ybar) := rfl

end Descent

theorem iso_package {C : Cat.{v}} {X X₁ Y : C.Obj} {x : C.Hom X Y} {y : C.Hom X₁ Y}
    {b : C.Hom X X₁} (hb : IsIso C b) (e : x = C.comp b y) :
    ∃ b : C.Hom X X₁, IsIso C b ∧ C.comp b y = x ∧ (IsIso C x ↔ IsIso C y) := by
  refine ⟨b, hb, e.symm, ?_, ?_⟩
  · intro hx; rw [e] at hx; exact isIso_of_comp_left hb hx
  · intro hy; rw [e]; exact isIso_comp hb hy

theorem part2b : ∀ (M : HomotopicalCat.{v}) (I : Cat.{0})
      (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
      (dQ_in dQ₁ dQ₂ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
      (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
      (X : Ftr I M.toCat) (Ybar : M.Obj)
      (f : M.Hom Ybar (hColim.colim.obj (dQ_in.Q.obj X))),
      ∃ (β : (Ho M).Hom
          (hColim.colim.obj (dQ₁.Q.obj (descentPullbackDiagram hColim hPB dQ_in dR X Ybar f)))
          (hColim.colim.obj (dQ₂.Q.obj (descentPullbackDiagram hColim hPB dQ_in dR X Ybar f)))),
        IsIso (Ho M) β ∧
        (Ho M).comp β (descentMapSplit hColim hPB dQ_in dQ₂ dR X Ybar f) =
          descentMapSplit hColim hPB dQ_in dQ₁ dR X Ybar f ∧
        (IsIso (Ho M) (descentMapSplit hColim hPB dQ_in dQ₁ dR X Ybar f) ↔
          IsIso (Ho M) (descentMapSplit hColim hPB dQ_in dQ₂ dR X Ybar f)) := by
  intro M I hColim hPB dQ_in dQ₁ dQ₂ dR X Ybar f
  refine iso_package (βQ_iso dQ₁ dQ₂ _) ?_
  rw [descentMapSplit_eq, descentMapSplit_eq]
  exact gdA_Q dQ₁ dQ₂ _ _ _ _

theorem part2a : ∀ (M : HomotopicalCat.{v}) (I : Cat.{0})
      (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
      (dQ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
      (dR₁ dR₂ : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
      (X : Ftr I M.toCat) (Ybar : M.Obj)
      (f : M.Hom Ybar (hColim.colim.obj (dQ.Q.obj X))),
      ∃ (α : (Ho M).Hom
          (hColim.colim.obj (dQ.Q.obj (descentPullbackDiagram hColim hPB dQ dR₁ X Ybar f)))
          (hColim.colim.obj (dQ.Q.obj (descentPullbackDiagram hColim hPB dQ dR₂ X Ybar f)))),
        IsIso (Ho M) α ∧
        (Ho M).comp α (descentMap hColim hPB dQ dR₂ X Ybar f) =
          descentMap hColim hPB dQ dR₁ X Ybar f ∧
        (SatisfiesDescentP1At hColim hPB dQ dR₁ X Ybar f ↔
          SatisfiesDescentP1At hColim hPB dQ dR₂ X Ybar f) := by
  intro M I hColim hPB dQ dR₁ dR₂ X Ybar f
  let D := descentCospanDiagram hColim dQ X Ybar f
  let L1 := liftR hColim hPB dQ dR₁
  let L2 := liftR hColim hPB dQ dR₂
  let a : NatTrans (compFtr D dR₁.R) (compFtr (compFtr D dR₁.R) dR₂.R) := L2.r.app (L1.R.obj D)
  let b : NatTrans (compFtr D dR₂.R) (compFtr (compFtr D dR₁.R) dR₂.R) := L2.R.map (L1.r.app D)
  let E3 := compFtr (compFtr D dR₁.R) dR₂.R
  let ρ₁ := descentRightWeq hColim hPB dQ dR₁ X Ybar f
  have hρ₁ : (DI I M).W ρ₁ := fun i => dR₁.r_weq (D.obj i) .right
  let ρ₂ := descentRightWeq hColim hPB dQ dR₂ X Ybar f
  have hρ₂ : (DI I M).W ρ₂ := fun i => dR₂.r_weq (D.obj i) .right
  let ρ₃ : NatTrans (constDiag I Ybar) (compFtr E3 (evalRight M.toCat)) :=
    vcomp ρ₁ (wR a (evalRight M.toCat))
  have hρ₃ : (DI I M).W ρ₃ := (DI I M).W_comp hρ₁ (fun i => dR₂.r_weq _ .right)
  have e1 : descentMap hColim hPB dQ dR₁ X Ybar f =
      (Ho M).comp (LqA dQ (wR a hPB.pb))
        (gdA (A := DI I M) dQ (piE hPB E3) ρ₃ hρ₃ (colimFold hColim Ybar)) :=
    (descentMapSplit_eq hColim hPB dQ dQ dR₁ X Ybar f).trans
      (gdA_change dQ hρ₁ hρ₃ (colimFold hColim Ybar) (wR a hPB.pb) (wR a (evalRight M.toCat))
        (NatTrans.ext' _ _ (fun i => (hPB.pb_map_snd (a.app i)).symm)) rfl)
  have hc : vcomp ρ₂ (wR b (evalRight M.toCat)) = ρ₃ :=
    NatTrans.ext' _ _ (fun i => (congrArg (fun t : NatTrans _ _ => t.app CospanObj.right)
      (dR₂.r.naturality (dR₁.r.app (D.obj i)))).symm)
  have e2 : descentMap hColim hPB dQ dR₂ X Ybar f =
      (Ho M).comp (LqA dQ (wR b hPB.pb))
        (gdA (A := DI I M) dQ (piE hPB E3) ρ₃ hρ₃ (colimFold hColim Ybar)) :=
    (descentMapSplit_eq hColim hPB dQ dQ dR₂ X Ybar f).trans
      (gdA_change dQ hρ₂ hρ₃ (colimFold hColim Ybar) (wR b hPB.pb) (wR b (evalRight M.toCat))
        (NatTrans.ext' _ _ (fun i => (hPB.pb_map_snd (b.app i)).symm)) hc)
  have ha : IsIso (Ho M) (LqA dQ (wR a hPB.pb)) := R_mixed L1 L2 D
  have hb : IsIso (Ho M) (LqA dQ (wR b hPB.pb)) := isIso_loc (RGR_W L2 (L1.r_weq D))
  refine iso_package (isIso_comp ha (isIso_inv hb)) ?_
  rw [e1, e2]
  exact (cancel_mid _ hb _).symm

theorem assoc_package {C : Cat.{v}} {A B D E Y Z : C.Obj} (x : C.Hom A B) (y : C.Hom B D)
    (z : C.Hom D E) {b : C.Hom Y E} (hb : IsIso C b) (w : C.Hom E Z) :
    C.comp x (C.comp y (C.comp z w)) =
      C.comp (C.comp (C.comp (C.comp x y) z) (inv hb)) (C.comp b w) := by
  rw [cancel_mid, C.assoc, C.assoc]

theorem part3 : ∀ (M : HomotopicalCat.{v}) (I : Cat.{0})
      (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
      (dQ₁ dQ₂ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
      (dR₁ dR₂ : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
      (X : Ftr I M.toCat) (Ybar : M.Obj)
      (u : NatTrans (dQ₁.Q.obj X) (dQ₂.Q.obj X)),
      (HomotopicalDiagCat I M).W u →
      IsIso (Ho M) ((locFtr M).map (hColim.colim.map u)) ∧
      (M.W (hColim.colim.map u) →
        ∀ (f₁ : M.Hom Ybar (hColim.colim.obj (dQ₁.Q.obj X))),
          let f₂ : M.Hom Ybar (hColim.colim.obj (dQ₂.Q.obj X)) := M.comp f₁ (hColim.colim.map u)
          ∃ (Θ : (Ho M).Hom
              (hColim.colim.obj (dQ₁.Q.obj (descentPullbackDiagram hColim hPB dQ₁ dR₁ X Ybar f₁)))
              (hColim.colim.obj (dQ₂.Q.obj (descentPullbackDiagram hColim hPB dQ₂ dR₂ X Ybar f₂)))),
            IsIso (Ho M) Θ ∧
            (Ho M).comp Θ (descentMap hColim hPB dQ₂ dR₂ X Ybar f₂) =
              descentMap hColim hPB dQ₁ dR₁ X Ybar f₁ ∧
            (SatisfiesDescentP1At hColim hPB dQ₁ dR₁ X Ybar f₁ ↔
              SatisfiesDescentP1At hColim hPB dQ₂ dR₂ X Ybar f₂)) := by
  intro M I hColim hPB dQ₁ dQ₂ dR₁ dR₂ X Ybar u hu
  refine ⟨?_, ?_⟩
  · have e := locF_eq (F := hColim.colim) (qnat dQ₂ u)
    have h : IsIso (Ho M) ((Ho M).comp (loc (hColim.colim.map (dQ₂.Q.map u)))
        (loc (hColim.colim.map (dQ₂.q.app (dQ₂.Q.obj X))))) :=
      isIso_comp (isIso_loc (LFQ_W dQ₂ hu))
        (isIso_loc (dQ₂.F_homotopical_on_Sub _ (dQ₂.Q_mem _) (dQ₂.Q_mem _) (dQ₂.q_weq _)))
    rw [e] at h
    exact isIso_of_comp_left (L_mixed dQ₁ dQ₂ X) h
  intro hW f₁ f₂
  let D1 := descentCospanDiagram hColim dQ₁ X Ybar f₁
  let D2 := descentCospanDiagram hColim dQ₂ X Ybar f₂
  let κ : NatTrans D1 D2 := {
    app := fun i => mkCospanHom (u.app i) (hColim.colim.map u) (M.id Ybar)
      (hColim.colim_map_ι u i) (M.id_comp _).symm
    naturality := fun {i j} v => NatTrans.ext' _ _ (fun c => by
      cases c
      · exact u.naturality v
      · exact (M.id_comp _).trans (M.comp_id _).symm
      · exact (M.id_comp _).trans (M.comp_id _).symm) }
  have hκ : (DC I M).W κ := fun i c => by
    cases c
    · exact hu i
    · exact hW
    · exact M.W_id _
  let L11 := liftR hColim hPB dQ₁ dR₁
  let L21 := liftR hColim hPB dQ₁ dR₂
  let L12 := liftR hColim hPB dQ₂ dR₁
  let L22 := liftR hColim hPB dQ₂ dR₂
  let φ : NatTrans (compFtr D1 dR₁.R) (compFtr D2 dR₁.R) := L11.R.map κ
  let a : NatTrans (compFtr D2 dR₁.R) (compFtr (compFtr D2 dR₁.R) dR₂.R) := L21.r.app (L11.R.obj D2)
  let b : NatTrans (compFtr D2 dR₂.R) (compFtr (compFtr D2 dR₁.R) dR₂.R) := L22.R.map (L12.r.app D2)
  let E3 := compFtr (compFtr D2 dR₁.R) dR₂.R
  let ρ₁ := descentRightWeq hColim hPB dQ₁ dR₁ X Ybar f₁
  have hρ₁ : (DI I M).W ρ₁ := fun i => dR₁.r_weq (D1.obj i) .right
  let ρ' := descentRightWeq hColim hPB dQ₂ dR₁ X Ybar f₂
  have hρ' : (DI I M).W ρ' := fun i => dR₁.r_weq (D2.obj i) .right
  let ρ₂ := descentRightWeq hColim hPB dQ₂ dR₂ X Ybar f₂
  have hρ₂ : (DI I M).W ρ₂ := fun i => dR₂.r_weq (D2.obj i) .right
  let ρ₃ : NatTrans (constDiag I Ybar) (compFtr E3 (evalRight M.toCat)) :=
    vcomp ρ' (wR a (evalRight M.toCat))
  have hρ₃ : (DI I M).W ρ₃ := (DI I M).W_comp hρ' (fun i => dR₂.r_weq _ .right)
  have hcA : vcomp ρ₁ (wR φ (evalRight M.toCat)) = ρ' :=
    NatTrans.ext' _ _ (fun i => (congrArg (fun t : NatTrans _ _ => t.app CospanObj.right)
      (dR₁.r.naturality (κ.app i))).symm.trans (M.id_comp _))
  have eA : descentMap hColim hPB dQ₁ dR₁ X Ybar f₁ =
      (Ho M).comp (LqA dQ₁ (wR φ hPB.pb))
        (gdA (A := DI I M) dQ₁ (piE hPB (compFtr D2 dR₁.R)) ρ' hρ' (colimFold hColim Ybar)) :=
    (descentMapSplit_eq hColim hPB dQ₁ dQ₁ dR₁ X Ybar f₁).trans
      (gdA_change dQ₁ hρ₁ hρ' (colimFold hColim Ybar) (wR φ hPB.pb) (wR φ (evalRight M.toCat))
        (NatTrans.ext' _ _ (fun i => (hPB.pb_map_snd (φ.app i)).symm)) hcA)
  have eB : gdA (A := DI I M) dQ₁ (piE hPB (compFtr D2 dR₁.R)) ρ' hρ' (colimFold hColim Ybar) =
      (Ho M).comp (LqA dQ₁ (wR a hPB.pb))
        (gdA (A := DI I M) dQ₁ (piE hPB E3) ρ₃ hρ₃ (colimFold hColim Ybar)) :=
    gdA_change dQ₁ hρ' hρ₃ (colimFold hColim Ybar) (wR a hPB.pb) (wR a (evalRight M.toCat))
        (NatTrans.ext' _ _ (fun i => (hPB.pb_map_snd (a.app i)).symm)) rfl
  have eC := gdA_Q dQ₁ dQ₂ (piE hPB E3) ρ₃ hρ₃ (colimFold hColim Ybar)
  have hcD : vcomp ρ₂ (wR b (evalRight M.toCat)) = ρ₃ :=
    NatTrans.ext' _ _ (fun i => (congrArg (fun t : NatTrans _ _ => t.app CospanObj.right)
      (dR₂.r.naturality (dR₁.r.app (D2.obj i)))).symm)
  have eD : descentMap hColim hPB dQ₂ dR₂ X Ybar f₂ =
      (Ho M).comp (LqA dQ₂ (wR b hPB.pb))
        (gdA (A := DI I M) dQ₂ (piE hPB E3) ρ₃ hρ₃ (colimFold hColim Ybar)) :=
    (descentMapSplit_eq hColim hPB dQ₂ dQ₂ dR₂ X Ybar f₂).trans
      (gdA_change dQ₂ hρ₂ hρ₃ (colimFold hColim Ybar) (wR b hPB.pb) (wR b (evalRight M.toCat))
        (NatTrans.ext' _ _ (fun i => (hPB.pb_map_snd (b.app i)).symm)) hcD)
  have hφ : IsIso (Ho M) (LqA dQ₁ (wR φ hPB.pb)) := isIso_loc (RGR_W L11 hκ)
  have ha : IsIso (Ho M) (LqA dQ₁ (wR a hPB.pb)) := R_mixed L11 L21 D2
  have hβ := βQ_iso dQ₁ dQ₂ (compFtr E3 hPB.pb)
  have hb : IsIso (Ho M) (LqA dQ₂ (wR b hPB.pb)) := isIso_loc (RGR_W L22 (L12.r_weq D2))
  refine iso_package (isIso_comp (isIso_comp (isIso_comp hφ ha) hβ) (isIso_inv hb)) ?_
  rw [eA, eB, eC, eD]
  exact assoc_package _ _ _ hb _

-- ## Part 4: types with bijections

theorem uext {A B : Type} {f g : ULift.{1} (A → B)} (h : ∀ a, f.down a = g.down a) : f = g := by
  cases f; cases g; simp only [ULift.up.injEq]; funext a; exact h a

theorem natIso {I : Cat.{0}} {C : Cat.{v}} {F G : Ftr I C} (α : NatTrans F G)
    (h : ∀ i, IsIso C (α.app i)) : IsIso (DiagCat I C) α := by
  refine ⟨⟨fun i => inv (h i), fun {i j} u => ?_⟩, ?_, ?_⟩
  · exact (conj (h i) (h j) (α.naturality u).symm).symm
  · exact NatTrans.ext' _ _ (fun i => hom_inv (h i))
  · exact NatTrans.ext' _ _ (fun i => inv_hom (h i))

theorem setW_iso {A B : Type} (f : SetHomotopicalCat.Hom A B) (h : SetHomotopicalCat.W f) :
    IsIso SetHomotopicalCat.toCat f := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨⟨g⟩, uext h1, uext h2⟩

theorem setIso_W {A B : Type} (f : SetHomotopicalCat.Hom A B) (h : IsIso SetHomotopicalCat.toCat f) :
    SetHomotopicalCat.W f := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g.down, fun a => congrFun (congrArg ULift.down h1) a,
    fun b => congrFun (congrArg ULift.down h2) b⟩

abbrev SC := SetHomotopicalCat.toCat

def cRel {I : Cat.{0}} (X : Ftr I SC) (a b : Σ i, (X.obj i : Type)) : Prop :=
  ∃ u : I.Hom a.1 b.1, (X.map u).down a.2 = b.2

def setColimF (I : Cat.{0}) : Ftr (DiagCat I SC) SC where
  obj X := Quot (cRel X)
  map {X Y} α := ⟨Quot.lift (fun p => Quot.mk (cRel Y) ⟨p.1, (α.app p.1).down p.2⟩) (by
    rintro ⟨i, x⟩ ⟨j, x'⟩ ⟨u, hu⟩
    apply Quot.sound
    refine ⟨u, ?_⟩
    have := congrFun (congrArg ULift.down (α.naturality u)) x
    simp only at hu this ⊢
    rw [← hu]
    exact this.symm)⟩
  map_id X := uext (fun a => by induction a using Quot.ind; rfl)
  map_comp f g := uext (fun a => by induction a using Quot.ind; rfl)

def setColim (I : Cat.{0}) : HasColimits SC I where
  colim := setColimF I
  ι X i := ⟨fun x => Quot.mk _ ⟨i, x⟩⟩
  ι_natural X {i j} u := uext (fun x => (Quot.sound ⟨u, rfl⟩).symm)
  colim_map_ι α i := rfl
  desc X Z c hc := ⟨Quot.lift (fun p => (c p.1).down p.2) (by
    rintro ⟨i, x⟩ ⟨j, x'⟩ ⟨u, hu⟩
    have := congrFun (congrArg ULift.down (hc u)) x
    simp only at hu this ⊢
    rw [← hu]; exact this.symm)⟩
  desc_ι X Z c hc i := rfl
  desc_uniq X Z c hc h hh := uext (fun a => by
    induction a using Quot.ind with
    | _ p => exact congrFun (congrArg ULift.down (hh p.1)) p.2)

def setPbF : Ftr (DiagCat CospanShape SC) SC where
  obj C := {p : (C.obj .left : Type) × (C.obj .right : Type) //
    (C.map CospanHom.toMidL).down p.1 = (C.map CospanHom.toMidR).down p.2}
  map {C₁ C₂} α := ⟨fun p => ⟨((α.app .left).down p.1.1, (α.app .right).down p.1.2), by
    have h1 := congrFun (congrArg ULift.down (α.naturality CospanHom.toMidL)) p.1.1
    have h2 := congrFun (congrArg ULift.down (α.naturality CospanHom.toMidR)) p.1.2
    exact h1.symm.trans ((congrArg (α.app CospanObj.mid).down p.2).trans h2)⟩⟩
  map_id C := uext (fun p => rfl)
  map_comp f g := uext (fun p => rfl)

def setPb : HasPullbacks SC where
  pb := setPbF
  fst C := ⟨fun p => p.1.1⟩
  snd C := ⟨fun p => p.1.2⟩
  pb_comm C := uext (fun p => p.2)
  pb_map_fst α := rfl
  pb_map_snd α := rfl
  lift C Z a b hab := ⟨fun z => ⟨(a.down z, b.down z), congrFun (congrArg ULift.down hab) z⟩⟩
  lift_fst C Z a b hab := rfl
  lift_snd C Z a b hab := rfl
  lift_uniq C Z a b hab h h1 h2 := uext (fun z => by
    apply Subtype.ext
    have e1 := congrFun (congrArg ULift.down h1) z
    have e2 := congrFun (congrArg ULift.down h2) z
    exact Prod.ext e1 e2)

def setQ (I : Cat.{0}) :
    LeftDeformation (HomotopicalDiagCat I SetHomotopicalCat) SetHomotopicalCat (setColim I).colim where
  Q := idFtr _
  q := idNat _
  q_weq X i := SetHomotopicalCat.W_id _
  Sub _ := True
  Q_mem _ := trivial
  F_homotopical_on_Sub {X Y} α _ _ hα :=
    setIso_W _ (ftr_iso (setColim I).colim (natIso α (fun i => setW_iso _ (hα i))))

def setR : RightDeformation (HomotopicalDiagCat CospanShape SetHomotopicalCat) SetHomotopicalCat
    setPb.pb where
  R := idFtr _
  r := idNat _
  r_weq X i := SetHomotopicalCat.W_id _
  Sub _ := True
  R_mem _ := trivial
  G_homotopical_on_Sub {X Y} α _ _ hα :=
    setIso_W _ (ftr_iso setPb.pb (natIso α (fun i => setW_iso _ (hα i))))

theorem ho_iso_of {M : HomotopicalCat.{v}} {P R C Y : M.Obj} (a : M.Hom P R) (b : M.Hom C R)
    (hb : M.W b) (c : M.Hom C Y) (b₁ : M.Hom R C) (hbb : M.comp b b₁ = M.id C)
    (hW : M.W (M.comp (M.comp a b₁) c)) :
    IsIso (Ho M) ((Ho M).comp ((Ho M).comp (loc a) (hoInv M b hb)) (loc c)) := by
  have e : hoInv M b hb = loc b₁ := by
    rw [hoInv_eq]; symm; apply iso_unique_inv
    rw [← loc_comp, hbb, loc_id]
  rw [e, ← loc_comp, ← loc_comp]
  exact isIso_loc hW

theorem part4 : ∀ I : Cat.{0},
      ∃ (hColim : HasColimits SetHomotopicalCat.toCat I)
        (hPB : HasPullbacks SetHomotopicalCat.toCat)
        (dQ : LeftDeformation (HomotopicalDiagCat I SetHomotopicalCat) SetHomotopicalCat hColim.colim)
        (dR : RightDeformation (HomotopicalDiagCat CospanShape SetHomotopicalCat) SetHomotopicalCat hPB.pb),
        ∀ (X : Ftr I SetHomotopicalCat.toCat) (Ybar : SetHomotopicalCat.Obj)
          (f : SetHomotopicalCat.Hom Ybar (hColim.colim.obj (dQ.Q.obj X))),
          SatisfiesDescentP1At hColim hPB dQ dR X Ybar f := by
  intro I
  refine ⟨setColim I, setPb, setQ I, setR, ?_⟩
  intro X Ybar f
  let PB := descentPullbackDiagram (setColim I) setPb (setQ I) setR X Ybar f
  let a := (setColim I).colim.map ((setQ I).Q.map (descentProj (setColim I) setPb (setQ I) setR X Ybar f))
  let ρ := descentRightWeq (setColim I) setPb (setQ I) setR X Ybar f
  have hρ : (HomotopicalDiagCat I SetHomotopicalCat).W ρ := fun i => SetHomotopicalCat.W_id _
  let b := (setColim I).colim.map ((setQ I).Q.map ρ)
  have hb : SetHomotopicalCat.W b := LFQ_W (setQ I) hρ
  obtain ⟨g, hg1, hg2⟩ := hb
  let c := SetHomotopicalCat.comp ((setColim I).colim.map ((setQ I).q.app (constDiag I Ybar)))
    (colimFold (setColim I) Ybar)
  show IsIso (Ho SetHomotopicalCat) ((Ho SetHomotopicalCat).comp
    ((Ho SetHomotopicalCat).comp (loc a) (hoInv SetHomotopicalCat b _)) (loc c))
  refine ho_iso_of a b _ c ⟨g⟩ (uext hg1) ?_
  let h : Quot (cRel PB) → Ybar := (SetHomotopicalCat.comp (SetHomotopicalCat.comp a ⟨g⟩) c).down
  have hval : ∀ i p, h (Quot.mk _ ⟨i, p⟩) = p.1.2 := by
    intro i p
    show c.down (g (b.down (Quot.mk _ ⟨i, p.1.2⟩))) = _
    exact (congrArg c.down (hg1 _)).trans rfl
  have claim : ∀ (s t : Σ i, (X.obj i : Type)), Relation.EqvGen (cRel X) s t →
      ∀ (y : Ybar) (hs : Quot.mk (cRel X) s = f.down y) (ht : Quot.mk (cRel X) t = f.down y),
      (Quot.mk (cRel PB) ⟨s.1, ⟨(s.2, y), hs⟩⟩ : Quot (cRel PB)) =
        Quot.mk (cRel PB) ⟨t.1, ⟨(t.2, y), ht⟩⟩ := by
    intro s t hst
    induction hst with
    | rel s t hr =>
      intro y hs ht
      obtain ⟨u, hu⟩ := hr
      exact Quot.sound ⟨u, Subtype.ext (Prod.ext hu rfl)⟩
    | refl s => intro y hs ht; rfl
    | symm s t _ ih => intro y hs ht; exact (ih y ht hs).symm
    | trans s t w h1 _ ih1 ih2 =>
      intro y hs hw
      have ht : Quot.mk (cRel X) t = f.down y := (Quot.eqvGen_sound h1).symm.trans hs
      exact (ih1 y hs ht).trans (ih2 y ht hw)
  have hbij : Function.Bijective h := by
    constructor
    · intro z₁ z₂ heq
      induction z₁ using Quot.ind with
      | _ s₁ =>
      induction z₂ using Quot.ind with
      | _ s₂ =>
      obtain ⟨i, ⟨⟨x, y⟩, hp⟩⟩ := s₁
      obtain ⟨j, ⟨⟨x', y'⟩, hp'⟩⟩ := s₂
      have hy : y = y' := (hval i ⟨(x, y), hp⟩).symm.trans (heq.trans (hval j ⟨(x', y'), hp'⟩))
      subst hy
      exact claim ⟨i, x⟩ ⟨j, x'⟩ (Quot.eqvGen_exact (hp.trans hp'.symm)) y hp hp'
    · intro y
      obtain ⟨⟨i, x⟩, hx⟩ := Quot.exists_rep (f.down y)
      exact ⟨Quot.mk _ ⟨i, ⟨(x, y), hx⟩⟩, hval _ _⟩
  let e := Equiv.ofBijective h hbij
  exact ⟨fun y => e.invFun y, fun z => e.left_inv z, fun y => e.right_inv y⟩

end P
end OMA.S_mo_201607

open OMA.S_mo_201607 OMA.S_mo_201607.P in
theorem OMA.solution : type_of% @OMA.S_mo_201607.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M N F dQ
    exact ⟨LF dQ, Leps dQ, L_total dQ, fun _ _ h => left_unique (L_total dQ) h⟩
  · intro M N G dR
    exact ⟨RGF dR, Reta dR, R_total dR, fun _ _ h => right_unique (R_total dR) h⟩
  · exact part2a
  · exact part2b
  · exact part3
  · exact part4
