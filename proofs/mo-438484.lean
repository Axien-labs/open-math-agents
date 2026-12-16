import OMAStatements.S_mo_438484
import Mathlib

-- Problem: # Rectifying Diagrams of (∞,1)-Categories via 2-Categorical Strictification (MathOverflow 438484)
-- Upstream: formal-conjectures statements/mo-438484.lean:0 (declaration OMA.S_mo_438484.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open OMA.S_mo_438484

namespace OMAx

section basic
variable {S : SimpCat}

def eqH (S : SimpCat) {a b : S.Obj} (h : a = b) : S.Hom 0 a b := h ▸ S.id 0 a

@[simp] lemma eqH_rfl (a : S.Obj) : eqH S (rfl : a = a) = S.id 0 a := rfl

lemma eqHom0R_eq {a b c : S.Obj} (h : b = c) (f : S.Hom 0 a b) :
    eqHom0R h f = S.comp 0 (eqH S h) f := by
  subst h; exact (S.id_comp 0 f).symm

lemma eqHom0L_eq {a b c : S.Obj} (h : a = b) (f : S.Hom 0 a c) :
    eqHom0L h f = S.comp 0 f (eqH S h.symm) := by
  subst h; exact (S.comp_id 0 f).symm

lemma eqH_comp {a b c : S.Obj} (h : b = c) (h' : a = b) :
    S.comp 0 (eqH S h) (eqH S h') = eqH S (h'.trans h) := by
  subst h; subst h'; exact S.id_comp 0 _

lemma eqH_comp_assoc {a b c d : S.Obj} (h : b = c) (h' : a = b) (t : S.Hom 0 d a) :
    S.comp 0 (eqH S h) (S.comp 0 (eqH S h') t) = S.comp 0 (eqH S (h'.trans h)) t := by
  rw [← S.comp_assoc, eqH_comp]

lemma eqH_self {a : S.Obj} (h : a = a) : eqH S h = S.id 0 a := rfl

lemma functor_eqH {A B : SimpCat} (F : SimpFunctor A B) {a b : A.Obj} (h : a = b) :
    F.onHom 0 (eqH A h) = eqH B (congrArg F.onObj h) := by
  subst h; exact F.map_id 0 a

lemma constDeg_zero : SimplexMap.constDeg 0 = SimplexMap.id 0 := by
  cases h : SimplexMap.id 0 with
  | mk fn mono =>
    have : fn = fun i => i := by
      have := congrArg SimplexMap.fn h; simpa [SimplexMap.id] using this.symm
    subst this
    unfold SimplexMap.constDeg
    congr 1
    funext i; apply Fin.ext; have := i.isLt; simp

@[simp] lemma deg0_zero {a b : S.Obj} (t : S.Hom 0 a b) : S.deg0 0 t = t := by
  unfold SimpCat.deg0; rw [constDeg_zero, S.sMap_id]

lemma deg0_comp (n : Nat) {a b c : S.Obj} (t : S.Hom 0 b c) (s : S.Hom 0 a b) :
    S.deg0 n (S.comp 0 t s) = S.comp n (S.deg0 n t) (S.deg0 n s) := S.sMap_comp_hom _ _ _

@[simp] lemma deg0_id (n : Nat) (a : S.Obj) : S.deg0 n (S.id 0 a) = S.id n a := S.sMap_id_hom _ _

lemma sMap_deg0 {m n : Nat} (θ : SimplexMap m n) {a b : S.Obj} (t : S.Hom 0 a b) :
    S.sMap θ (S.deg0 n t) = S.deg0 m t := by
  unfold SimpCat.deg0; rw [← S.sMap_comp]; rfl

lemma functor_deg0 {A B : SimpCat} (F : SimpFunctor A B) (n : Nat) {a b : A.Obj}
    (t : A.Hom 0 a b) : F.onHom n (A.deg0 n t) = B.deg0 n (F.onHom 0 t) := F.map_sMap _ _

/-- conjugation -/
def conj (S : SimpCat) (n : Nat) {x y x' y' : S.Obj} (f : S.Hom 0 y y') (σ : S.Hom n x y)
    (g : S.Hom 0 x' x) : S.Hom n x' y' :=
  S.comp n (S.deg0 n f) (S.comp n σ (S.deg0 n g))

lemma conj_sMap {m n : Nat} (θ : SimplexMap m n) {x y x' y' : S.Obj} (f : S.Hom 0 y y')
    (σ : S.Hom n x y) (g : S.Hom 0 x' x) :
    S.sMap θ (conj S n f σ g) = conj S m f (S.sMap θ σ) g := by
  unfold conj; rw [S.sMap_comp_hom, S.sMap_comp_hom, sMap_deg0, sMap_deg0]

lemma conj_id (n : Nat) {x x' : S.Obj} (f : S.Hom 0 x x') (g : S.Hom 0 x' x)
    (h : S.comp 0 f g = S.id 0 x') : conj S n f (S.id n x) g = S.id n x' := by
  unfold conj; rw [S.id_comp, ← deg0_comp, h, deg0_id]

lemma conj_comp (n : Nat) {x y z x' y' z' : S.Obj} (f : S.Hom 0 z z') (τ : S.Hom n y z)
    (k : S.Hom 0 y y') (k' : S.Hom 0 y' y) (σ : S.Hom n x y) (g : S.Hom 0 x' x)
    (h : S.comp 0 k' k = S.id 0 y) :
    conj S n f (S.comp n τ σ) g = S.comp n (conj S n f τ k') (conj S n k σ g) := by
  unfold conj
  simp only [S.comp_assoc]
  congr 1; congr 1
  rw [← S.comp_assoc n (S.deg0 n k'), ← deg0_comp, h, deg0_id, S.id_comp]

lemma heq_iff {n : Nat} {a a' b b' : S.Obj} (ha : a = a') (hb : b = b')
    (σ : S.Hom n a b) (τ : S.Hom n a' b') :
    HEq σ τ ↔ S.comp n (S.deg0 n (eqH S hb)) σ = S.comp n τ (S.deg0 n (eqH S ha)) := by
  subst ha; subst hb
  simp only [eqH_rfl, deg0_id, S.id_comp, S.comp_id, heq_iff_eq]

lemma iso_cancel_left {a b c : S.Obj} (f : S.Hom 0 b c) (g : S.Hom 0 c b)
    (h : S.comp 0 g f = S.id 0 b) (n : Nat) (σ : S.Hom n a b) :
    S.comp n (S.deg0 n g) (S.comp n (S.deg0 n f) σ) = σ := by
  rw [← S.comp_assoc, ← deg0_comp, h, deg0_id, S.id_comp]

lemma iso_cancel_right {a b c : S.Obj} (f : S.Hom 0 b c) (g : S.Hom 0 c b)
    (h : S.comp 0 g f = S.id 0 b) (n : Nat) (σ : S.Hom n b a) :
    S.comp n (S.comp n σ (S.deg0 n g)) (S.deg0 n f) = σ := by
  rw [S.comp_assoc, ← deg0_comp, h, deg0_id, S.comp_id]

end basic

theorem SimpFunctor_ext' {A B : SimpCat} {F G : SimpFunctor A B}
    (h1 : ∀ a, F.onObj a = G.onObj a)
    (h2 : ∀ (n : Nat) (a b : A.Obj) (σ : A.Hom n a b), HEq (F.onHom n σ) (G.onHom n σ)) :
    F = G := by
  obtain ⟨fo, fh, _, _, _⟩ := F
  obtain ⟨go, gh, _, _, _⟩ := G
  obtain rfl : fo = go := funext h1
  have : @fh = @gh := by
    funext n a b σ; exact eq_of_heq (h2 n a b σ)
  subst this; rfl



section constr
variable {C : Strict2Cat} (F : PseudoFunctorSCat C)

structure SObj (x : C.Obj) where
  c : C.Obj
  u : C.Hom1 c x
  a : (F.obj c).Obj

variable {F}
abbrev val {x : C.Obj} (p : SObj F x) : (F.obj x).Obj := (F.on1 p.u).onObj p.a
variable (F)

abbrev GObj (x : C.Obj) : SimpCat where
  Obj := SObj F x
  Hom n p q := (F.obj x).Hom n (val p) (val q)
  sMap := fun θ σ => (F.obj x).sMap θ σ
  sMap_id := fun σ => (F.obj x).sMap_id σ
  sMap_comp := fun g f σ => (F.obj x).sMap_comp g f σ
  id n p := (F.obj x).id n (val p)
  comp := fun n {_ _ _} τ σ => (F.obj x).comp n τ σ
  sMap_id_hom θ p := (F.obj x).sMap_id_hom θ (val p)
  sMap_comp_hom := fun θ τ σ => (F.obj x).sMap_comp_hom θ τ σ
  id_comp := fun n {_ _} σ => (F.obj x).id_comp n σ
  comp_id := fun n {_ _} σ => (F.obj x).comp_id n σ
  comp_assoc := fun n {_ _ _ _} υ τ σ => (F.obj x).comp_assoc n υ τ σ

lemma GObj_deg0 (x : C.Obj) (n : Nat) {p q : SObj F x} (t : (GObj F x).Hom 0 p q) :
    (GObj F x).deg0 n t = (F.obj x).deg0 n t := rfl

lemma GObj_eqH (x : C.Obj) {p q : SObj F x} (h : p = q) :
    eqH (GObj F x) h = eqH (F.obj x) (congrArg val h) := by
  subst h; rfl

def Efun (x : C.Obj) : SimpFunctor (GObj F x) (F.obj x) where
  onObj := val
  onHom := fun _ {_ _} σ => σ
  map_sMap := fun _ _ => rfl
  map_id := fun _ _ => rfl
  map_comp := fun _ {_ _ _} _ _ => rfl

def Ifun (x : C.Obj) : SimpFunctor (F.obj x) (GObj F x) where
  onObj a := ⟨x, C.id1 x, a⟩
  onHom := fun n {a b} σ => conj (F.obj x) n ((F.unitor x).fwd.comp0 b) σ ((F.unitor x).bwd.comp0 a)
  map_sMap := fun θ σ => (conj_sMap θ _ σ _).symm
  map_id := fun n a => conj_id n _ _ ((F.unitor x).fwd_bwd a)
  map_comp := fun n {a b c} τ σ => conj_comp n _ τ _ _ σ _ ((F.unitor x).bwd_fwd b)

def EIiso (x : C.Obj) :
    SimpNatIso (SimpFunctor.comp (Efun F x) (Ifun F x)) (SimpFunctor.id (F.obj x)) where
  fwd :=
    { comp0 := fun a => (F.unitor x).bwd.comp0 a
      naturality := fun n {a b} σ => by
        show (F.obj x).comp n _ (conj (F.obj x) n _ σ _) = _
        exact iso_cancel_left _ _ ((F.unitor x).bwd_fwd b) n _ }
  bwd :=
    { comp0 := fun a => (F.unitor x).fwd.comp0 a
      naturality := fun n {a b} σ => by
        show _ = (F.obj x).comp n (conj (F.obj x) n _ σ _) _
        exact (((F.obj x).comp_assoc n _ _ _).trans
          (congrArg _ (iso_cancel_right _ _ ((F.unitor x).bwd_fwd a) n σ))).symm }
  bwd_fwd a := (F.unitor x).fwd_bwd a
  fwd_bwd a := (F.unitor x).bwd_fwd a

def IEiso (x : C.Obj) :
    SimpNatIso (SimpFunctor.comp (Ifun F x) (Efun F x)) (SimpFunctor.id (GObj F x)) where
  fwd :=
    { comp0 := fun p => (F.unitor x).bwd.comp0 (val p)
      naturality := fun n {a b} σ => by
        show (F.obj x).comp n _ (conj (F.obj x) n _ σ _) = _
        exact iso_cancel_left _ _ ((F.unitor x).bwd_fwd _) n _ }
  bwd :=
    { comp0 := fun p => (F.unitor x).fwd.comp0 (val p)
      naturality := fun n {a b} σ => by
        show _ = (F.obj x).comp n (conj (F.obj x) n _ σ _) _
        exact (((F.obj x).comp_assoc n _ _ _).trans
          (congrArg _ (iso_cancel_right _ _ ((F.unitor x).bwd_fwd _) n σ))).symm }
  bwd_fwd p := (F.unitor x).fwd_bwd (val p)
  fwd_bwd p := (F.unitor x).bwd_fwd (val p)

def Eequiv (x : C.Obj) : SimpEquiv (GObj F x) (F.obj x) where
  toFun := Efun F x
  invFun := Ifun F x
  rightIso := EIiso F x
  leftIso := IEiso F x
  fullyFaithful n a b := ⟨fun _ _ h => h, fun τ => ⟨τ, rfl⟩⟩

abbrev Gon1 {x y : C.Obj} (g : C.Hom1 x y) : SimpFunctor (GObj F x) (GObj F y) where
  onObj p := ⟨p.c, C.comp1 g p.u, p.a⟩
  onHom := fun n {p q} σ => conj (F.obj y) n ((F.compositor g q.u).fwd.comp0 q.a)
    ((F.on1 g).onHom n σ) ((F.compositor g p.u).bwd.comp0 p.a)
  map_sMap := fun θ σ => by
    exact (congrArg (fun t => conj (F.obj y) _ _ t _) ((F.on1 g).map_sMap θ σ)).trans
      (conj_sMap θ _ _ _).symm
  map_id := fun n p => by
    exact (congrArg (fun t => conj (F.obj y) _ _ t _) ((F.on1 g).map_id n _)).trans
      (conj_id n _ _ ((F.compositor g p.u).fwd_bwd p.a))
  map_comp := fun n {p q r} τ σ => by
    exact (congrArg (fun t => conj (F.obj y) _ _ t _) ((F.on1 g).map_comp n τ σ)).trans
      (conj_comp n _ _ _ _ _ _ ((F.compositor g q.u).bwd_fwd q.a))

end constr



section more
variable {S : SimpCat}

lemma deg0_reassoc (n : Nat) {a b c d z : S.Obj} {t : S.Hom 0 b d} {s : S.Hom 0 a b}
    {t' : S.Hom 0 c d} {s' : S.Hom 0 a c} (h : S.comp 0 t s = S.comp 0 t' s')
    (X : S.Hom n z a) :
    S.comp n (S.deg0 n t) (S.comp n (S.deg0 n s) X) =
      S.comp n (S.deg0 n t') (S.comp n (S.deg0 n s') X) := by
  rw [← S.comp_assoc, ← deg0_comp, h, deg0_comp, S.comp_assoc]

lemma nt_reassoc {A B : SimpCat} {F G : SimpFunctor A B} (η : SimpNatTrans F G) (n : Nat)
    {a b : A.Obj} (σ : A.Hom n a b) {z : B.Obj} (X : B.Hom n z (F.onObj a)) :
    B.comp n (B.deg0 n (η.comp0 b)) (B.comp n (F.onHom n σ) X) =
      B.comp n (G.onHom n σ) (B.comp n (B.deg0 n (η.comp0 a)) X) := by
  rw [← B.comp_assoc, η.naturality, B.comp_assoc]

lemma iso_swap {a b c d : S.Obj} (A : S.Hom 0 b d) (f : S.Hom 0 a b) (fb : S.Hom 0 b a)
    (f' : S.Hom 0 c d) (f'b : S.Hom 0 d c) (B : S.Hom 0 a c)
    (hf : S.comp 0 f fb = S.id 0 b) (hf' : S.comp 0 f'b f' = S.id 0 c)
    (h : S.comp 0 A f = S.comp 0 f' B) : S.comp 0 B fb = S.comp 0 f'b A := by
  have : S.comp 0 f'b (S.comp 0 (S.comp 0 A f) fb) = S.comp 0 f'b A := by
    rw [S.comp_assoc, hf, S.comp_id]
  rw [← this, h, S.comp_assoc, ← S.comp_assoc 0 f'b, hf', S.id_comp]

end more

section constr2
variable {C : Strict2Cat} (F : PseudoFunctorSCat C)

@[simp] lemma GObj_comp (x : C.Obj) (n : Nat) {p q r : SObj F x}
    (τ : (GObj F x).Hom n q r) (σ : (GObj F x).Hom n p q) :
    (GObj F x).comp n τ σ = (F.obj x).comp n τ σ := rfl

@[simp] lemma GObj_id (x : C.Obj) (n : Nat) (p : SObj F x) :
    (GObj F x).id n p = (F.obj x).id n (val p) := rfl

lemma nat2 {c x y : C.Obj} {g g' : C.Hom1 x y} (α : C.Hom2 g g') (u : C.Hom1 c x)
    (a : (F.obj c).Obj) :
    (F.obj y).comp 0 ((F.on2 (C.hComp α (C.id2 u))).comp0 a) ((F.compositor g u).fwd.comp0 a) =
      (F.obj y).comp 0 ((F.compositor g' u).fwd.comp0 a) ((F.on2 α).comp0 ((F.on1 u).onObj a)) := by
  rw [F.compositor_nat α (C.id2 u) a]
  congr 1
  show (F.obj y).comp 0 _ ((F.on1 g).onHom 0 ((F.on2 (C.id2 u)).comp0 a)) = _
  rw [F.on2_id, (F.on1 g).map_id, (F.obj y).comp_id]

def Gon2 {x y : C.Obj} {g g' : C.Hom1 x y} (α : C.Hom2 g g') :
    SimpNatTrans (Gon1 F g) (Gon1 F g') where
  comp0 p := (F.on2 (C.hComp α (C.id2 p.u))).comp0 p.a
  naturality := fun n {p q} σ => by
    show (F.obj y).comp n ((F.obj y).deg0 n _) (conj (F.obj y) n _ ((F.on1 g).onHom n σ) _) =
      (F.obj y).comp n (conj (F.obj y) n _ ((F.on1 g').onHom n σ) _) ((F.obj y).deg0 n _)
    unfold conj
    simp only [(F.obj y).comp_assoc]
    rw [deg0_reassoc n (nat2 F α q.u q.a), nt_reassoc (F.on2 α)]
    congr 2
    rw [← deg0_comp, ← deg0_comp]
    congr 1
    exact iso_swap _ _ _ _ _ _ ((F.compositor g p.u).fwd_bwd p.a)
      ((F.compositor g' p.u).bwd_fwd p.a) (nat2 F α p.u p.a)

lemma Gon2_vId {x y : C.Obj} (f : C.Hom1 x y) (p : SObj F x) :
    (Gon2 F (C.id2 f)).comp0 p = (GObj F y).id 0 ((Gon1 F f).onObj p) := by
  show (F.on2 (C.hComp (C.id2 f) (C.id2 p.u))).comp0 p.a = _
  rw [C.hComp_id2, F.on2_id]

lemma Gon2_vComp {x y : C.Obj} {f g h : C.Hom1 x y} (β : C.Hom2 g h) (α : C.Hom2 f g)
    (p : SObj F x) :
    (Gon2 F (C.vComp β α)).comp0 p =
      (GObj F y).comp 0 ((Gon2 F β).comp0 p) ((Gon2 F α).comp0 p) := by
  show (F.on2 (C.hComp (C.vComp β α) (C.id2 p.u))).comp0 p.a = _
  have : C.hComp (C.vComp β α) (C.id2 p.u) =
      C.vComp (C.hComp β (C.id2 p.u)) (C.hComp α (C.id2 p.u)) := by
    rw [C.interchange, C.id2_vComp]
  rw [this, F.on2_vComp]; rfl

end constr2



section more2
variable {S : SimpCat}

lemma solve_right {a b c : S.Obj} (E : S.Hom 0 b c) (f : S.Hom 0 a b) (fb : S.Hom 0 b a)
    (B : S.Hom 0 a c) (h : S.comp 0 E f = B) (hf : S.comp 0 f fb = S.id 0 b) :
    E = S.comp 0 B fb := by
  rw [← h, S.comp_assoc, hf, S.comp_id]

lemma inv_eq {a b c : S.Obj} (W : S.Hom 0 a b) (K : S.Hom 0 c a) (N : S.Hom 0 c b)
    (L : S.Hom 0 a c) (M : S.Hom 0 b c)
    (h1 : S.comp 0 W K = N) (h2 : S.comp 0 K L = S.id 0 a) (h3 : S.comp 0 M N = S.id 0 c) :
    S.comp 0 M W = L := by
  have : L = S.comp 0 (S.comp 0 M N) L := by rw [h3, S.id_comp]
  rw [this, ← h1, S.comp_assoc, S.comp_assoc, h2, S.comp_id]

end more2

section constr3
variable {C : Strict2Cat} (F : PseudoFunctorSCat C)

theorem Gstrict_id (x : C.Obj) : Gon1 F (C.id1 x) = SimpFunctor.id (GObj F x) := by
  apply SimpFunctor_ext'
  · intro p
    show SObj.mk p.c (C.comp1 (C.id1 x) p.u) p.a = p
    rw [C.id1_comp1]
  · intro n p q σ
    have hp : val ((Gon1 F (C.id1 x)).onObj p) = val p :=
      congrArg (fun k => (F.on1 k).onObj p.a) (C.id1_comp1 p.u)
    have hq : val ((Gon1 F (C.id1 x)).onObj q) = val q :=
      congrArg (fun k => (F.on1 k).onObj q.a) (C.id1_comp1 q.u)
    apply (heq_iff (S := F.obj x) hp hq _ _).2
    have lq := F.left_unit q.u q.a
    rw [eqHom0R_eq] at lq
    have lp := F.left_unit p.u p.a
    rw [eqHom0R_eq] at lp
    have ep : eqH (F.obj x) hp = (F.obj x).comp 0 ((F.unitor x).bwd.comp0 (val p))
        ((F.compositor (C.id1 x) p.u).bwd.comp0 p.a) :=
      solve_right _ _ _ _ lp ((F.compositor (C.id1 x) p.u).fwd_bwd p.a)
    show (F.obj x).comp n ((F.obj x).deg0 n (eqH (F.obj x) hq))
      (conj (F.obj x) n _ ((F.on1 (C.id1 x)).onHom n σ) _) = _
    unfold conj
    rw [← (F.obj x).comp_assoc, ← deg0_comp, lq, nt_reassoc (F.unitor x).bwd, ep, deg0_comp]

theorem Gstrict_comp {x y z : C.Obj} (g : C.Hom1 y z) (f : C.Hom1 x y) :
    Gon1 F (C.comp1 g f) = (Gon1 F g).comp (Gon1 F f) := by
  apply SimpFunctor_ext'
  · intro p
    show SObj.mk p.c (C.comp1 (C.comp1 g f) p.u) p.a = SObj.mk p.c (C.comp1 g (C.comp1 f p.u)) p.a
    rw [C.comp1_assoc]
  · intro n p q σ
    have hp : val ((Gon1 F (C.comp1 g f)).onObj p) = val ((Gon1 F g).onObj ((Gon1 F f).onObj p)) :=
      congrArg (fun k => (F.on1 k).onObj p.a) (C.comp1_assoc g f p.u)
    have hq : val ((Gon1 F (C.comp1 g f)).onObj q) = val ((Gon1 F g).onObj ((Gon1 F f).onObj q)) :=
      congrArg (fun k => (F.on1 k).onObj q.a) (C.comp1_assoc g f q.u)
    apply (heq_iff (S := F.obj z) hp hq _ _).2
    have pq := F.pentagon g f q.u q.a
    rw [eqHom0R_eq, ← (F.obj z).comp_assoc] at pq
    have pp := F.pentagon g f p.u p.a
    rw [eqHom0R_eq] at pp
    -- P_v
    have eq1 := solve_right _ _ _ _ pq ((F.compositor g f).fwd_bwd ((F.on1 q.u).onObj q.a))
    -- inverse pentagon at p
    have eq2 : (F.obj z).comp 0
        ((F.obj z).comp 0 ((F.on1 g).onHom 0 ((F.compositor f p.u).bwd.comp0 p.a))
          ((F.compositor g (C.comp1 f p.u)).bwd.comp0 p.a)) (eqH (F.obj z) hp) =
        (F.obj z).comp 0 ((F.compositor g f).bwd.comp0 ((F.on1 p.u).onObj p.a))
          ((F.compositor (C.comp1 g f) p.u).bwd.comp0 p.a) := by
      refine inv_eq _ _ _ _ _ pp ?_ ?_
      · rw [(F.obj z).comp_assoc, ← (F.obj z).comp_assoc 0 ((F.compositor g f).fwd.comp0 _),
          (F.compositor g f).fwd_bwd, (F.obj z).id_comp, (F.compositor (C.comp1 g f) p.u).fwd_bwd]
      · rw [(F.obj z).comp_assoc, ← (F.obj z).comp_assoc 0 ((F.compositor g (C.comp1 f p.u)).bwd.comp0 p.a),
          (F.compositor g (C.comp1 f p.u)).bwd_fwd, (F.obj z).id_comp, ← (F.on1 g).map_comp,
          (F.compositor f p.u).bwd_fwd, (F.on1 g).map_id]
    show (F.obj z).comp n ((F.obj z).deg0 n (eqH (F.obj z) hq))
      (conj (F.obj z) n _ ((F.on1 (C.comp1 g f)).onHom n σ) _) =
      (F.obj z).comp n (conj (F.obj z) n _ ((F.on1 g).onHom n
        (conj (F.obj y) n _ ((F.on1 f).onHom n σ) _)) _) ((F.obj z).deg0 n (eqH (F.obj z) hp))
    unfold conj
    rw [← (F.obj z).comp_assoc, ← deg0_comp, eq1]
    simp only [deg0_comp, (F.obj z).comp_assoc, (F.on1 g).map_comp, functor_deg0]
    rw [nt_reassoc (F.compositor g f).bwd]
    congr 3
    simp only [← deg0_comp, ← (F.obj z).comp_assoc]
    rw [eq2]

end constr3



section constr4
variable {C : Strict2Cat} (F : PseudoFunctorSCat C)

lemma on2_eqHom2 {x y : C.Obj} {k1 k1' k2 k2' : C.Hom1 x y} (e1 : k1 = k1') (e2 : k2 = k2')
    (θ : C.Hom2 k1 k2) (a : (F.obj x).Obj) :
    (F.on2 (eqHom2 e1 e2 θ)).comp0 a =
      (F.obj y).comp 0 (eqH (F.obj y) (congrArg (fun k => (F.on1 k).onObj a) e2))
        ((F.obj y).comp 0 ((F.on2 θ).comp0 a)
          (eqH (F.obj y) (congrArg (fun k => (F.on1 k).onObj a) e1.symm))) := by
  subst e1; subst e2
  show _ = (F.obj y).comp 0 ((F.obj y).id 0 _) ((F.obj y).comp 0 _ ((F.obj y).id 0 _))
  rw [(F.obj y).id_comp, (F.obj y).comp_id]
  rfl

theorem Gstrict_hComp {x y z : C.Obj} {f f' : C.Hom1 x y} {g g' : C.Hom1 y z}
    (β : C.Hom2 g g') (α : C.Hom2 f f') (p : SObj F x) :
    eqHom0L (congrArg (fun K => K.onObj p) (Gstrict_comp F g f))
      (eqHom0R (congrArg (fun K => K.onObj p) (Gstrict_comp F g' f'))
        ((Gon2 F (C.hComp β α)).comp0 p)) =
      ((Gon2 F β).hComp (Gon2 F α)).comp0 p := by
  rw [eqHom0L_eq, eqHom0R_eq, GObj_eqH, GObj_eqH]
  show (F.obj z).comp 0 ((F.obj z).comp 0 (eqH _ _)
      ((F.on2 (C.hComp (C.hComp β α) (C.id2 p.u))).comp0 p.a)) (eqH _ _) =
    (F.obj z).comp 0 ((F.on2 (C.hComp β (C.id2 (C.comp1 f' p.u)))).comp0 p.a)
      (conj (F.obj z) 0 ((F.compositor g (C.comp1 f' p.u)).fwd.comp0 p.a)
        ((F.on1 g).onHom 0 ((F.on2 (C.hComp α (C.id2 p.u))).comp0 p.a))
        ((F.compositor g (C.comp1 f p.u)).bwd.comp0 p.a))
  have key := on2_eqHom2 F (C.comp1_assoc g f p.u) (C.comp1_assoc g' f' p.u)
    (C.hComp (C.hComp β α) (C.id2 p.u)) p.a
  rw [C.hComp_assoc] at key
  rw [(F.obj z).comp_assoc, ← key]
  unfold conj
  simp only [deg0_zero]
  have cn := F.compositor_nat β (C.hComp α (C.id2 p.u)) p.a
  have s := solve_right _ _ _ _ cn ((F.compositor g (C.comp1 f p.u)).fwd_bwd p.a)
  rw [s]
  rw [← (F.obj z).comp_assoc 0 ((F.on2 (C.hComp β (C.id2 (C.comp1 f' p.u)))).comp0 p.a),
    nat2 F β (C.comp1 f' p.u) p.a]
  simp only [(F.obj z).comp_assoc]
  exact congrArg _ ((F.obj z).comp_assoc 0 _ _ _)

def Gstrict : Strict2FunctorSCat C where
  obj := GObj F
  on1 := fun g => Gon1 F g
  on2 := fun α => Gon2 F α
  strict_id := Gstrict_id F
  strict_comp := Gstrict_comp F
  strict_vId := Gon2_vId F
  strict_vComp := Gon2_vComp F
  strict_hComp := Gstrict_hComp F

def NatI {x y : C.Obj} (f : C.Hom1 x y) :
    SimpNatIso ((F.on1 f).comp (Efun F x)) ((Efun F y).comp (Gon1 F f)) where
  fwd :=
    { comp0 := fun p => (F.compositor f p.u).fwd.comp0 p.a
      naturality := fun n {p q} σ => by
        show _ = (F.obj y).comp n (conj (F.obj y) n _ ((F.on1 f).onHom n σ) _) _
        unfold conj
        exact (((F.obj y).comp_assoc n _ _ _).trans
          (congrArg _ (iso_cancel_right _ _ ((F.compositor f p.u).bwd_fwd p.a) n _))).symm }
  bwd :=
    { comp0 := fun p => (F.compositor f p.u).bwd.comp0 p.a
      naturality := fun n {p q} σ => by
        show (F.obj y).comp n _ (conj (F.obj y) n _ ((F.on1 f).onHom n σ) _) = _
        exact iso_cancel_left _ _ ((F.compositor f q.u).bwd_fwd q.a) n _ }
  bwd_fwd p := (F.compositor f p.u).bwd_fwd p.a
  fwd_bwd p := (F.compositor f p.u).fwd_bwd p.a

lemma nat_unit_aux (x : C.Obj) (p : SObj F x) :
    (F.obj x).comp 0 ((F.compositor (C.id1 x) p.u).fwd.comp0 p.a) ((F.unitor x).fwd.comp0 (val p)) =
      eqH (F.obj x) (congrArg (fun k => (F.on1 k).onObj p.a) (C.id1_comp1 p.u)).symm := by
  have l := F.left_unit p.u p.a
  rw [eqHom0R_eq] at l
  have h : (F.compositor (C.id1 x) p.u).fwd.comp0 p.a = (F.obj x).comp 0
      (eqH (F.obj x) (congrArg (fun k => (F.on1 k).onObj p.a) (C.id1_comp1 p.u)).symm)
      ((F.unitor x).bwd.comp0 (val p)) := by
    rw [← l, ← (F.obj x).comp_assoc, eqH_comp, eqH_self, (F.obj x).id_comp]
  rw [h, (F.obj x).comp_assoc, (F.unitor x).bwd_fwd, (F.obj x).comp_id]

lemma nat_comp_aux {x y z : C.Obj} (g : C.Hom1 y z) (f : C.Hom1 x y) (p : SObj F x) :
    (F.obj z).comp 0 ((F.compositor (C.comp1 g f) p.u).fwd.comp0 p.a)
      ((F.compositor g f).fwd.comp0 (val p)) =
    (F.obj z).comp 0
      (eqH (F.obj z) (congrArg (fun k => (F.on1 k).onObj p.a) (C.comp1_assoc g f p.u)).symm)
      ((F.obj z).comp 0 ((F.compositor g (C.comp1 f p.u)).fwd.comp0 p.a)
        ((F.on1 g).onHom 0 ((F.compositor f p.u).fwd.comp0 p.a))) := by
  have pe := F.pentagon g f p.u p.a
  rw [eqHom0R_eq] at pe
  rw [← pe, ← (F.obj z).comp_assoc, eqH_comp, eqH_self, (F.obj z).id_comp]

def PNE : PseudoNatEquiv (Gstrict F).toPseudo F where
  comp x := Eequiv F x
  natIso f := NatI F f
  nat_unit x p := (nat_unit_aux F x p).trans
    (GObj_eqH F x (congrArg (fun K => SimpFunctor.onObj K p) (Gstrict_id F x).symm)).symm
  nat_comp g f p := (nat_comp_aux F g f p).trans
    (congrArg (fun t => (F.obj _).comp 0 t _)
      (GObj_eqH F _ (congrArg (fun K => SimpFunctor.onObj K p) (Gstrict_comp F g f).symm)).symm)
  nat_hom2 α p := nat2 F α p.u p.a

end constr4

theorem pillar1 (C : Strict2Cat) (F : PseudoFunctorSCat C) :
    ∃ G : Strict2FunctorSCat C, Nonempty (PseudoNatEquiv G.toPseudo F) :=
  ⟨Gstrict F, ⟨PNE F⟩⟩

end OMAx

theorem OMA.solution : type_of% @OMA.S_mo_438484.main := by
  refine ⟨OMAx.pillar1, ?_, ?_, ?_⟩
  · intro C P Φ
    obtain ⟨G, h⟩ := OMAx.pillar1 C (P.toPseudo Φ)
    exact ⟨G, P.represents_of_equiv G Φ h⟩
  · first
      | exact Bool.false_ne_true
      | (show (false : Bool) ≠ true; decide)
      | simp [OMA.S_mo_438484.nonStrictZ2Pseudo, OMA.S_mo_438484.z2Strict2Cat]
  · exact OMAx.pillar1 _ _
