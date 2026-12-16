import OMAStatements.S_mo_435823
import Mathlib

open scoped unitInterval Topology
open OMA.S_mo_435823 GenLoop

namespace MyH

variable {X Y Z : PointedSpace}

lemma piMap_mk (f : PointedMap X Y) (k : ℕ) (p : GenLoop (Fin k) X.carrier X.pt) :
    f.piMap k ⟦p⟧ = ⟦f.genLoopMap k p⟧ := rfl

lemma piMap_comp (g : PointedMap Y Z) (f : PointedMap X Y) (k : ℕ) (a) :
    (g.comp f).piMap k a = g.piMap k (f.piMap k a) := by
  induction a using Quotient.inductionOn
  rfl

lemma genLoopMap_const (f : PointedMap X Y) (k : ℕ) :
    f.genLoopMap k GenLoop.const = GenLoop.const := by
  ext y; exact f.map_pt

lemma transAt_apply {N : Type} [DecidableEq N] {T : Type} [TopologicalSpace T] {x : T}
    (i : N) (p q : GenLoop N T x) (y : I^N) :
    transAt i p q y = if (y i : ℝ) ≤ 1 / 2
      then p (Function.update y i <| Set.projIcc 0 1 zero_le_one (2 * y i))
      else q (Function.update y i <| Set.projIcc 0 1 zero_le_one (2 * y i - 1)) := rfl

lemma mul_mk {N : Type} [DecidableEq N] [Nonempty N] {T : Type} [TopologicalSpace T] {x : T}
    (i : N) (p q : GenLoop N T x) :
    (@HMul.hMul (HomotopyGroup N T x) (HomotopyGroup N T x) (HomotopyGroup N T x) _
      ⟦p⟧ ⟦q⟧) = ⟦transAt i q p⟧ := HomotopyGroup.mul_spec

lemma genLoopMap_transAt (f : PointedMap X Y) (k : ℕ) (i : Fin k) (p q) :
    f.genLoopMap k (transAt i p q) = transAt i (f.genLoopMap k p) (f.genLoopMap k q) := by
  ext y
  show f.toFun (transAt i p q y) = _
  rw [transAt_apply, transAt_apply]
  split_ifs <;> rfl

lemma piMap_one (f : PointedMap X Y) (k : ℕ) : f.piMap (k + 1) 1 = 1 := by
  rw [HomotopyGroup.one_def, HomotopyGroup.one_def, piMap_mk, genLoopMap_const]

lemma piMap_mul (f : PointedMap X Y) (k : ℕ) (a b) :
    f.piMap (k + 1) (a * b) = f.piMap (k + 1) a * f.piMap (k + 1) b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rename_i p q
  rw [mul_mk 0, piMap_mk, piMap_mk, piMap_mk, mul_mk 0, genLoopMap_transAt]

lemma loopShiftGen_const (K : PointedSpace) (k : ℕ) :
    loopShiftGen K k GenLoop.const = GenLoop.const := by
  ext y; apply Path.ext; funext t; rfl

lemma loopShift_mk (K : PointedSpace) (k : ℕ) (p) : loopShift K k ⟦p⟧ = ⟦loopShiftGen K k p⟧ := rfl

lemma loopShiftGen_transAt (K : PointedSpace) (k : ℕ) (p q) :
    loopShiftGen K (k + 1) (transAt (1 : Fin (k+2)) p q) =
      transAt (0 : Fin (k+1)) (loopShiftGen K (k + 1) p) (loopShiftGen K (k + 1) q) := by
  ext y; apply Path.ext; funext t
  show transAt (1 : Fin (k+2)) p q (Fin.cons t y) = (show Path K.pt K.pt from (transAt (0 : Fin (k+1)) (loopShiftGen K (k + 1) p) (loopShiftGen K (k + 1) q) y)) t
  rw [transAt_apply, transAt_apply]
  have h1 : (1 : Fin (k+2)) = Fin.succ 0 := rfl
  rw [h1]
  simp only [Fin.cons_succ]
  split_ifs
  · show p _ = p _
    rw [Fin.cons_update]
  · show q _ = q _
    rw [Fin.cons_update]

lemma loopShift_one (K : PointedSpace) (k : ℕ) : loopShift K (k + 1) 1 = 1 := by
  rw [HomotopyGroup.one_def, HomotopyGroup.one_def, loopShift_mk, loopShiftGen_const]

lemma loopShift_mul (K : PointedSpace) (k : ℕ) (a b) :
    loopShift K (k + 1) (a * b) = loopShift K (k + 1) a * loopShift K (k + 1) b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rw [mul_mk (1 : Fin (k+2)), loopShift_mk, loopShift_mk, loopShift_mk,
    mul_mk 0, loopShiftGen_transAt]


lemma cont_uncurry_loop {K : PointedSpace} {T : Type*} [TopologicalSpace T]
    (g : T → (LoopSpacePt K).carrier) (hg : Continuous g) :
    Continuous (fun q : T × I => (show Path K.pt K.pt from g q.1) q.2) :=
  Path.continuous_uncurry_iff (g := (g : T → Path K.pt K.pt)).2 hg

def unshiftGen (K : PointedSpace) (k : ℕ)
    (w : GenLoop (Fin k) (LoopSpacePt K).carrier (LoopSpacePt K).pt) :
    GenLoop (Fin (k + 1)) K.carrier K.pt :=
  ⟨⟨fun z => (show Path K.pt K.pt from w (Fin.tail z)) (z 0),
    (cont_uncurry_loop (K := K) (fun y => w y) w.1.continuous).comp
      (((continuous_pi fun i => continuous_apply i.succ)).prodMk (continuous_apply 0))⟩,
   fun z hz => by
    rcases hz with ⟨j, hj⟩
    induction j using Fin.cases with
    | zero =>
      rcases hj with hj | hj
      · show (show Path K.pt K.pt from w (Fin.tail z)) (z 0) = K.pt
        rw [hj]; exact Path.source _
      · show (show Path K.pt K.pt from w (Fin.tail z)) (z 0) = K.pt
        rw [hj]; exact Path.target _
    | succ j =>
      have : w (Fin.tail z) = (LoopSpacePt K).pt := w.2 _ ⟨j, hj⟩
      show (show Path K.pt K.pt from w (Fin.tail z)) (z 0) = K.pt
      rw [this]; rfl⟩

lemma unshiftGen_apply (K : PointedSpace) (k : ℕ) (w) (z : I^(Fin (k+1))) :
    unshiftGen K k w z = (show Path K.pt K.pt from w (Fin.tail z)) (z 0) := rfl

lemma shift_unshift (K : PointedSpace) (k : ℕ) (w) :
    loopShiftGen K k (unshiftGen K k w) = w := by
  ext y; apply Path.ext; funext t
  show unshiftGen K k w (Fin.cons t y) = _
  rw [unshiftGen_apply]
  simp only [Fin.tail_cons, Fin.cons_zero]

lemma unshift_shift (K : PointedSpace) (k : ℕ) (p) :
    unshiftGen K k (loopShiftGen K k p) = p := by
  ext z
  rw [unshiftGen_apply]
  show p (Fin.cons (z 0) (Fin.tail z)) = p z
  rw [Fin.cons_self_tail]

def unshift (K : PointedSpace) (k : ℕ) :
    π_ k (LoopSpacePt K).carrier (LoopSpacePt K).pt → π_ (k + 1) K.carrier K.pt :=
  Quotient.lift (fun w => ⟦unshiftGen K k w⟧) fun p q h => by
    rcases h with ⟨H⟩
    apply Quotient.sound
    refine ⟨{
      toFun := fun sz => (show Path K.pt K.pt from H (sz.1, Fin.tail sz.2)) (sz.2 0)
      continuous_toFun := (cont_uncurry_loop (K := K) (fun q => H q) H.continuous).comp
        ((continuous_fst.prodMk ((continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd))).prodMk
          ((continuous_apply 0).comp continuous_snd))
      map_zero_left := fun z => by
        show (show Path K.pt K.pt from H (0, Fin.tail z)) (z 0) = _
        rw [H.apply_zero]; rfl
      map_one_left := fun z => by
        show (show Path K.pt K.pt from H (1, Fin.tail z)) (z 0) = _
        rw [H.apply_one]; rfl
      prop' := fun s z hz => by
        rcases hz with ⟨j, hj⟩
        induction j using Fin.cases with
        | zero =>
          show (show Path K.pt K.pt from H (s, Fin.tail z)) (z 0) = unshiftGen K k p z
          rw [unshiftGen_apply]
          rcases hj with hj | hj
          · rw [hj, Path.source, Path.source]
          · rw [hj, Path.target, Path.target]
        | succ j =>
          have hh : H (s, Fin.tail z) = p (Fin.tail z) := H.prop' s (Fin.tail z) ⟨j, hj⟩
          show (show Path K.pt K.pt from H (s, Fin.tail z)) (z 0) =
            (show Path K.pt K.pt from p (Fin.tail z)) (z 0)
          rw [hh] }⟩

lemma loopShift_bij (K : PointedSpace) (k : ℕ) : Function.Bijective (loopShift K k) := by
  refine Function.bijective_iff_has_inverse.2 ⟨unshift K k, ?_, ?_⟩
  · intro a; induction a using Quotient.inductionOn
    show (⟦unshiftGen K k (loopShiftGen K k _)⟧ : π_ (k+1) K.carrier K.pt) = _
    rw [unshift_shift]
  · intro a; induction a using Quotient.inductionOn
    show (⟦loopShiftGen K k (unshiftGen K k _)⟧ : π_ k _ _) = _
    rw [shift_unshift]


section Fib
variable {X K : PointedSpace} (φ : PointedMap X K)

/-- build a continuous map into the homotopy fiber -/
def mkEMap {T : Type} [TopologicalSpace T] (x : C(T, X.carrier)) (G : C(T × I, K.carrier))
    (h0 : ∀ t, G (t, 0) = K.pt) (h1 : ∀ t, G (t, 1) = φ.toFun (x t)) :
    C(T, (HomotopyFiber φ).carrier) :=
  ⟨fun t => ⟨(x t, ⟨G.curry t, h0 t⟩), h1 t⟩,
    (x.continuous.prodMk (G.curry.continuous.subtype_mk _)).subtype_mk _⟩

lemma mkEMap_fst {T : Type} [TopologicalSpace T] (x : C(T, X.carrier)) (G : C(T × I, K.carrier))
    (h0) (h1) (t : T) : (mkEMap φ x G h0 h1 t).1.1 = x t := rfl

lemma mkEMap_path {T : Type} [TopologicalSpace T] (x : C(T, X.carrier)) (G : C(T × I, K.carrier))
    (h0) (h1) (t : T) (s : I) : (mkEMap φ x G h0 h1 t).1.2.1 s = G (t, s) := rfl

lemma E_ext {a b : (HomotopyFiber φ).carrier} (h1 : a.1.1 = b.1.1)
    (h2 : ∀ s, a.1.2.1 s = b.1.2.1 s) : a = b := by
  apply Subtype.ext; apply Prod.ext h1; apply Subtype.ext; ext s; exact h2 s

lemma E_pt_fst : (HomotopyFiber φ).pt.1.1 = X.pt := rfl
lemma E_pt_path (s : I) : (HomotopyFiber φ).pt.1.2.1 s = K.pt := rfl

lemma E_path_cont : Continuous (X := (HomotopyFiber φ).carrier × I) (fun q => q.1.1.2.1 q.2) :=
  have hContPath : Continuous (fun p : (HomotopyFiber φ).carrier => p.1.2.1) :=
    (continuous_subtype_val : Continuous fun γ : (PathSpace K).carrier => γ.1).comp
      (continuous_snd.comp
        (continuous_subtype_val : Continuous fun p : (HomotopyFiber φ).carrier => p.1))
  continuous_eval.comp ((hContPath.comp continuous_fst).prodMk continuous_snd)

lemma E_fst_cont : Continuous (X := (HomotopyFiber φ).carrier) (fun q => q.1.1) :=
  continuous_fst.comp
      (continuous_subtype_val : Continuous fun p : (HomotopyFiber φ).carrier => p.1)

/-- φ ∘ p ∘ e is null. -/
lemma null_comp (m : ℕ) (e : GenLoop (Fin m) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt) :
    (⟦φ.genLoopMap m ((fiberProj φ).genLoopMap m e)⟧ : π_ m K.carrier K.pt) = ⟦GenLoop.const⟧ := by
  symm
  apply Quotient.sound
  refine ⟨{
    toFun := fun sz => (e sz.2).1.2.1 sz.1
    continuous_toFun := (E_path_cont φ).comp ((e.1.continuous.comp continuous_snd).prodMk continuous_fst)
    map_zero_left := fun z => (e z).1.2.2
    map_one_left := fun z => (e z).2
    prop' := fun s z hz => by
      have := e.2 z hz
      exact (congrArg (fun q : (HomotopyFiber φ).carrier => q.1.2.1 s) this).trans rfl }⟩

lemma connectingMap_mk (k : ℕ) (a) :
    connectingMap φ k ⟦a⟧ = ⟦loopShiftGen K k (φ.genLoopMap (k+1) a)⟧ := rfl

lemma exact1 (k : ℕ) (a : π_ (k + 1) X.carrier X.pt) :
    a ∈ Set.range ((fiberProj φ).piMap (k + 1)) ↔ connectingMap φ k a = ⟦GenLoop.const⟧ := by
  constructor
  · rintro ⟨e, rfl⟩
    induction e using Quotient.inductionOn
    rename_i e
    show loopShift K k (φ.piMap (k+1) ⟦(fiberProj φ).genLoopMap (k+1) e⟧) = _
    rw [piMap_mk, null_comp, loopShift_mk, loopShiftGen_const]
  · intro h
    induction a using Quotient.inductionOn
    rename_i a
    have h2 : φ.piMap (k+1) ⟦a⟧ = ⟦GenLoop.const⟧ := by
      apply (loopShift_bij K k).1
      rw [loopShift_mk, loopShiftGen_const]; exact h
    rw [piMap_mk] at h2
    obtain ⟨H⟩ := Quotient.exact h2
    refine ⟨⟦⟨mkEMap φ a.1
      ⟨fun zs => H (unitInterval.symm zs.2, zs.1),
        H.continuous.comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst)⟩
      (fun z => by simp) (fun z => by simp; rfl), fun z hz => ?_⟩⟧, ?_⟩
    · have hz' := a.2 z hz
      apply E_ext
      · exact hz'
      · intro s
        exact (H.prop' _ z hz).trans ((congrArg φ.toFun hz').trans φ.map_pt)
    · rfl

lemma eb_fst {m : ℕ} (e : GenLoop (Fin m) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt)
    (z) (hz : z ∈ Cube.boundary (Fin m)) : (e z).1.1 = X.pt :=
  (congrArg (fun q : (HomotopyFiber φ).carrier => q.1.1) (e.2 z hz)).trans rfl

lemma eb_path {m : ℕ} (e : GenLoop (Fin m) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt)
    (z) (hz : z ∈ Cube.boundary (Fin m)) (t : I) : (e z).1.2.1 t = K.pt :=
  (congrArg (fun q : (HomotopyFiber φ).carrier => q.1.2.1 t) (e.2 z hz)).trans rfl

lemma pI_val (s : I) : Set.projIcc (0:ℝ) 1 zero_le_one (s : ℝ) = s := Set.projIcc_val _ _

lemma pI_one : Set.projIcc (0:ℝ) 1 zero_le_one 1 = 1 := Set.projIcc_right _
lemma pI_zero : Set.projIcc (0:ℝ) 1 zero_le_one 0 = 0 := Set.projIcc_left _

/-- concatenation-with-stretch function -/
noncomputable def catF (γ f : I → K.carrier) (s t : I) : K.carrier :=
  if (t : ℝ) * (1 + s) ≤ 1 then γ (Set.projIcc 0 1 zero_le_one ((t : ℝ) * (1 + s)))
  else f (Set.projIcc 0 1 zero_le_one ((t : ℝ) * (1 + s) - 1))

lemma catF_cont {T : Type} [TopologicalSpace T] (γ f : T → I → K.carrier)
    (hγ : Continuous (fun q : T × I => γ q.1 q.2)) (hf : Continuous (fun q : T × I => f q.1 q.2))
    (s : T → I) (hs : Continuous s) (t : T → I) (ht : Continuous t)
    (hj : ∀ q, γ q 1 = f q 0) :
    Continuous (fun q : T => catF (K := K) (γ q) (f q) (s q) (t q)) := by
  unfold catF
  have hu : Continuous (fun q : T => (t q : ℝ) * (1 + s q)) :=
    (continuous_subtype_val.comp ht).mul (continuous_const.add (continuous_subtype_val.comp hs))
  refine Continuous.if_le ?_ ?_ hu continuous_const ?_
  · exact hγ.comp (f := fun q => (q, Set.projIcc (0:ℝ) 1 zero_le_one ((t q : ℝ) * (1 + s q))))
      (continuous_id.prodMk (continuous_projIcc.comp hu))
  · exact hf.comp (f := fun q => (q, Set.projIcc (0:ℝ) 1 zero_le_one ((t q : ℝ) * (1 + s q) - 1)))
      (continuous_id.prodMk (continuous_projIcc.comp (hu.sub continuous_const)))
  · intro q hq
    simp only [hq, sub_self, pI_one, pI_zero]
    exact hj q

lemma catF_zero_t (γ f : I → K.carrier) (s : I) : catF (K := K) γ f s 0 = γ 0 := by
  unfold catF; simp

lemma catF_one_t (γ f : I → K.carrier) (s : I) (hj : γ 1 = f 0) : catF (K := K) γ f s 1 = f s := by
  unfold catF
  simp only [Set.Icc.coe_one, one_mul]
  split_ifs with h
  · have : (s : ℝ) = 0 := by linarith [s.2.1]
    have hs : s = 0 := Subtype.ext this
    subst hs
    simp only [Set.Icc.coe_zero, add_zero, pI_one]; exact hj
  · congr 1; rw [add_sub_cancel_left, pI_val]

lemma catF_zero_s (γ f : I → K.carrier) (t : I) : catF (K := K) γ f 0 t = γ t := by
  unfold catF
  simp only [Set.Icc.coe_zero, add_zero, mul_one]
  rw [if_pos t.2.2, pI_val]

lemma exact2_gen (m : ℕ) (e : GenLoop (Fin m) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt)
    (h : (⟦(fiberProj φ).genLoopMap m e⟧ : π_ m X.carrier X.pt) = ⟦GenLoop.const⟧) :
    ∃ w, (fiberIncl φ).piMap m ⟦w⟧ = ⟦e⟧ := by
  obtain ⟨F⟩ := Quotient.exact h
  have hF0 : ∀ z, F (0, z) = (e z).1.1 := fun z => F.apply_zero z
  have hF1 : ∀ z, F (1, z) = X.pt := fun z => F.apply_one z
  have hFb : ∀ s z, z ∈ Cube.boundary (Fin m) → F (s, z) = X.pt := fun s z hz =>
    (F.prop' s z hz).trans (eb_fst φ e z hz)
  have hj : ∀ z, (e z).1.2.1 1 = φ.toFun (F (0, z)) := fun z => by rw [hF0]; exact (e z).2
  -- the big map
  have hcont : Continuous (fun q : ((I × (Fin m → I)) × I) =>
      catF (K := K) (fun t => (e q.1.2).1.2.1 t) (fun r => φ.toFun (F (r, q.1.2))) q.1.1 q.2) := by
    apply catF_cont
    · exact (E_path_cont φ).comp (((e.1.continuous.comp (continuous_snd.comp
        (continuous_fst.comp continuous_fst)))).prodMk continuous_snd)
    · exact φ.toFun.continuous.comp (F.continuous.comp (continuous_snd.prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_fst))))
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd
    · intro q; exact hj _
  obtain ⟨G, hG⟩ : ∃ G : C((I × (Fin m → I)) × I, K.carrier), ∀ q, G q =
      catF (K := K) (fun t => (e q.1.2).1.2.1 t) (fun r => φ.toFun (F (r, q.1.2))) q.1.1 q.2 :=
    ⟨⟨_, hcont⟩, fun q => rfl⟩
  have hG0 : ∀ q, G (q, 0) = K.pt := fun q => by
    rw [hG, catF_zero_t]; exact (e q.2).1.2.2
  have hG1 : ∀ q, G (q, 1) = φ.toFun (F q) := fun q => by
    rw [hG, catF_one_t _ _ _ (hj q.2)]
  let w0 : (Fin m → I) → Path K.pt K.pt := fun z =>
    ⟨⟨fun t => G ((1, z), t), G.continuous.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)⟩,
      hG0 (1, z), (hG1 (1, z)).trans (by rw [hF1]; exact φ.map_pt)⟩
  have hw0 : Continuous w0 := by
    apply Path.continuous_uncurry_iff.1
    exact G.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  let w : GenLoop (Fin m) (LoopSpacePt K).carrier (LoopSpacePt K).pt :=
    ⟨⟨w0, hw0⟩, fun z hz => by
      apply Path.ext; funext t
      show G ((1, z), t) = K.pt
      rw [hG]
      unfold catF
      split_ifs
      · exact eb_path φ e z hz _
      · show φ.toFun (F _) = K.pt
        rw [hFb _ z hz]; exact φ.map_pt⟩
  refine ⟨w, ?_⟩
  symm
  apply Quotient.sound
  refine ⟨{
    toFun := mkEMap φ F.toContinuousMap G hG0 hG1
    continuous_toFun := (mkEMap φ F.toContinuousMap G hG0 hG1).continuous
    map_zero_left := fun z => by
      apply E_ext
      · exact hF0 z
      · intro t
        show G ((0, z), t) = _
        rw [hG, catF_zero_s]; rfl
    map_one_left := fun z => by
      apply E_ext
      · exact hF1 z
      · intro t; rfl
    prop' := fun s z hz => by
      apply E_ext
      · exact (hFb s z hz).trans (eb_fst φ e z hz).symm
      · intro t
        show G ((s, z), t) = (e z).1.2.1 t
        rw [eb_path φ e z hz, hG]
        unfold catF
        split_ifs
        · exact eb_path φ e z hz _
        · show φ.toFun (F _) = K.pt
          rw [hFb _ z hz]; exact φ.map_pt }⟩

lemma exact2 (k : ℕ) (e : π_ (k + 1) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt) :
    (fiberProj φ).piMap (k + 1) e = 1 ↔ e ∈ Set.range ((fiberIncl φ).piMap (k + 1)) := by
  constructor
  · intro h
    induction e using Quotient.inductionOn
    rename_i e
    obtain ⟨w, hw⟩ := exact2_gen φ (k+1) e h
    exact ⟨⟦w⟧, hw⟩
  · rintro ⟨w, rfl⟩
    induction w using Quotient.inductionOn
    rw [HomotopyGroup.one_def]
    rfl

lemma incl_shift_null (k : ℕ) (a : GenLoop (Fin (k + 1)) X.carrier X.pt) :
    (fiberIncl φ).piMap k ⟦loopShiftGen K k (φ.genLoopMap (k + 1) a)⟧ = ⟦GenLoop.const⟧ := by
  have hb : ∀ s z, z ∈ Cube.boundary (Fin k) → a (Fin.cons s z) = X.pt := fun s z hz => by
    rcases hz with ⟨j, hj⟩
    exact a.2 _ ⟨j.succ, hj⟩
  have h0 : ∀ z, a (Fin.cons 0 z) = X.pt := fun z => a.2 _ ⟨0, Or.inl rfl⟩
  have h1 : ∀ z, a (Fin.cons 1 z) = X.pt := fun z => a.2 _ ⟨0, Or.inr rfl⟩
  have hc : Continuous (fun q : (I × (Fin k → I)) => (Fin.cons q.1 q.2 : Fin (k+1) → I)) :=
    continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
  let x : C(I × (Fin k → I), X.carrier) := ⟨fun q => a (Fin.cons q.1 q.2), a.1.continuous.comp hc⟩
  obtain ⟨G, hG⟩ : ∃ G : C((I × (Fin k → I)) × I, K.carrier), ∀ q, G q =
      φ.toFun (a (Fin.cons (q.1.1 * q.2) q.1.2)) :=
    ⟨⟨fun q => φ.toFun (a (Fin.cons (q.1.1 * q.2) q.1.2)), φ.toFun.continuous.comp
      (a.1.continuous.comp (hc.comp ((continuous_fst.comp continuous_fst).mul continuous_snd |>.prodMk
        (continuous_snd.comp continuous_fst))))⟩, fun q => rfl⟩
  have hG0 : ∀ q, G (q, 0) = K.pt := fun q => by rw [hG, mul_zero, h0, φ.map_pt]
  have hG1 : ∀ q, G (q, 1) = φ.toFun (x q) := fun q => by rw [hG, mul_one]; rfl
  symm
  apply Quotient.sound
  refine ⟨{
    toFun := mkEMap φ x G hG0 hG1
    continuous_toFun := (mkEMap φ x G hG0 hG1).continuous
    map_zero_left := fun z => by
      apply E_ext
      · exact h0 z
      · intro t
        show G ((0, z), t) = K.pt
        rw [hG, zero_mul, h0, φ.map_pt]
    map_one_left := fun z => by
      apply E_ext
      · exact h1 z
      · intro t
        show G ((1, z), t) = _
        rw [hG, one_mul]; rfl
    prop' := fun s z hz => by
      apply E_ext
      · exact hb s z hz
      · intro t
        show G ((s, z), t) = K.pt
        rw [hG, hb _ z hz, φ.map_pt] }⟩

noncomputable def rho (u t : I) : I := Set.projIcc (0:ℝ) 1 zero_le_one (min 1 (2 * (u:ℝ)) * (1 - t))
noncomputable def tau (u t : I) : I := Set.projIcc (0:ℝ) 1 zero_le_one (max (t:ℝ) (2 * u - 1))

lemma rho_cont : Continuous (fun q : I × I => rho q.1 q.2) :=
  continuous_projIcc.comp ((continuous_const.min (continuous_const.mul
    (continuous_subtype_val.comp continuous_fst))).mul
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))
lemma tau_cont : Continuous (fun q : I × I => tau q.1 q.2) :=
  continuous_projIcc.comp ((continuous_subtype_val.comp continuous_snd).max
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const))

lemma rho_u0 (t : I) : rho 0 t = 0 := by
  unfold rho; simp
lemma tau_u0 (t : I) : tau 0 t = t := by
  unfold tau
  have : max (t:ℝ) (2 * ((0:I):ℝ) - 1) = t := by
    simp only [Set.Icc.coe_zero, mul_zero, zero_sub]; exact max_eq_left (by linarith [t.2.1])
  rw [this, pI_val]
lemma rho_u1 (t : I) : rho 1 t = unitInterval.symm t := by
  unfold rho
  have : min 1 (2 * ((1:I):ℝ)) * (1 - t) = ((unitInterval.symm t : I) : ℝ) := by
    simp only [Set.Icc.coe_one, unitInterval.coe_symm_eq]; rw [min_eq_left (by norm_num)]; ring
  rw [this, pI_val]
lemma tau_u1 (t : I) : tau 1 t = 1 := by
  unfold tau
  have : max (t:ℝ) (2 * ((1:I):ℝ) - 1) = 1 := by
    simp only [Set.Icc.coe_one]; rw [max_eq_right (by linarith [t.2.2])]; norm_num
  rw [this, pI_one]
lemma rho_t1 (u : I) : rho u 1 = 0 := by
  unfold rho; simp
lemma tau_t1 (u : I) : tau u 1 = 1 := by
  unfold tau
  have : max ((1:I):ℝ) (2 * (u:ℝ) - 1) = 1 := by
    simp only [Set.Icc.coe_one]; rw [max_eq_left (by linarith [u.2.2])]
  rw [this, pI_one]
lemma tau_t0 (u : I) (hu : (u:ℝ) ≤ 1/2) : tau u 0 = 0 := by
  unfold tau
  have : max ((0:I):ℝ) (2 * (u:ℝ) - 1) = 0 := by
    simp only [Set.Icc.coe_zero]; rw [max_eq_left (by linarith)]
  rw [this, pI_zero]
lemma rho_t0 (u : I) (hu : ¬ (u:ℝ) ≤ 1/2) : rho u 0 = 1 := by
  unfold rho
  have : min 1 (2 * (u:ℝ)) * (1 - ((0:I):ℝ)) = 1 := by
    simp only [Set.Icc.coe_zero, sub_zero, mul_one]; rw [min_eq_left (by linarith)]
  rw [this, pI_one]

lemma exact3_rev (k : ℕ) (b : GenLoop (Fin (k + 1)) K.carrier K.pt)
    (h : (fiberIncl φ).piMap k ⟦loopShiftGen K k b⟧ = ⟦GenLoop.const⟧) :
    ∃ a, φ.piMap (k + 1) ⟦a⟧ = ⟦b⟧ := by
  obtain ⟨G⟩ := Quotient.exact h
  have G0 : ∀ z, G (0, z) = (fiberIncl φ).toFun (loopShiftGen K k b z) := fun z => G.apply_zero z
  have G1 : ∀ z, G (1, z) = (HomotopyFiber φ).pt := fun z => G.apply_one z
  have Gb : ∀ r z, z ∈ Cube.boundary (Fin k) →
      G (r, z) = (fiberIncl φ).toFun (loopShiftGen K k b z) := fun r z hz => G.prop' r z hz
  have G0x : ∀ z, (G (0, z)).1.1 = X.pt := fun z => by rw [G0]; rfl
  have G0p : ∀ z t, (G (0, z)).1.2.1 t = b (Fin.cons t z) := fun z t => by rw [G0]; rfl
  have G1x : ∀ z, (G (1, z)).1.1 = X.pt := fun z => by rw [G1]; rfl
  have G1p : ∀ z t, (G (1, z)).1.2.1 t = K.pt := fun z t => by rw [G1]; rfl
  have bb : ∀ t z, z ∈ Cube.boundary (Fin k) → b (Fin.cons t z) = K.pt := fun t z hz => by
    rcases hz with ⟨j, hj⟩
    exact b.2 _ ⟨j.succ, hj⟩
  have Gbx : ∀ r z, z ∈ Cube.boundary (Fin k) → (G (r, z)).1.1 = X.pt := fun r z hz => by
    rw [Gb r z hz]; rfl
  have Gbp : ∀ r z, z ∈ Cube.boundary (Fin k) → ∀ t, (G (r, z)).1.2.1 t = K.pt :=
    fun r z hz t => by rw [Gb r z hz]; exact bb t z hz
  have Gend : ∀ r z, (G (r, z)).1.2.1 1 = φ.toFun (G (r, z)).1.1 := fun r z => (G (r, z)).2
  have hcont_tail : Continuous (fun y : Fin (k+1) → I => Fin.tail y) :=
    continuous_pi fun i => continuous_apply i.succ
  let a : GenLoop (Fin (k + 1)) X.carrier X.pt :=
    ⟨⟨fun y => (G (unitInterval.symm (y 0), Fin.tail y)).1.1,
      (E_fst_cont φ).comp (G.continuous.comp
        ((unitInterval.continuous_symm.comp (continuous_apply 0)).prodMk hcont_tail))⟩,
      fun y hy => by
        rcases hy with ⟨j, hj⟩
        induction j using Fin.cases with
        | zero =>
          rcases hj with hj | hj
          · show (G (unitInterval.symm (y 0), Fin.tail y)).1.1 = X.pt
            rw [hj, unitInterval.symm_zero]; exact G1x _
          · show (G (unitInterval.symm (y 0), Fin.tail y)).1.1 = X.pt
            rw [hj, unitInterval.symm_one]; exact G0x _
        | succ j =>
          exact Gbx _ _ ⟨j, hj⟩⟩
  refine ⟨a, ?_⟩
  symm
  apply Quotient.sound
  refine ⟨{
    toFun := fun uy => (G (rho uy.1 (uy.2 0), Fin.tail uy.2)).1.2.1 (tau uy.1 (uy.2 0))
    continuous_toFun := (E_path_cont φ).comp ((G.continuous.comp
        ((rho_cont.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))).prodMk
          (hcont_tail.comp continuous_snd))).prodMk
        (tau_cont.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))))
    map_zero_left := fun y => by
      simp only
      rw [rho_u0, tau_u0, G0p, Fin.cons_self_tail]; rfl
    map_one_left := fun y => by
      simp only
      rw [rho_u1, tau_u1, Gend]; rfl
    prop' := fun u y hy => by
      show (G (rho u (y 0), Fin.tail y)).1.2.1 (tau u (y 0)) = b y
      rcases hy with ⟨j, hj⟩
      induction j using Fin.cases with
      | zero =>
        rcases hj with hj | hj
        · rw [hj]
          have hb0 : b y = K.pt := b.2 y ⟨0, Or.inl hj⟩
          rw [hb0]
          by_cases hu : (u:ℝ) ≤ 1/2
          · rw [tau_t0 u hu, (G _).1.2.2]
          · rw [rho_t0 u hu, G1p]
        · rw [hj, rho_t1, tau_t1, G0p, ← hj, Fin.cons_self_tail]
      | succ j =>
        have hz : Fin.tail y ∈ Cube.boundary (Fin k) := ⟨j, hj⟩
        rw [Gbp _ _ hz]
        exact (b.2 y ⟨j.succ, hj⟩).symm }⟩

lemma exact3 (k : ℕ) (w : π_ k (LoopSpacePt K).carrier (LoopSpacePt K).pt) :
    (fiberIncl φ).piMap k w = ⟦GenLoop.const⟧ ↔ w ∈ Set.range (connectingMap φ k) := by
  obtain ⟨b, rfl⟩ := (loopShift_bij K k).2 w
  induction b using Quotient.inductionOn
  rename_i b
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exact3_rev φ k b h
    refine ⟨⟦a⟧, ?_⟩
    show loopShift K k (φ.piMap (k+1) ⟦a⟧) = _
    rw [ha]
  · rintro ⟨a, ha⟩
    induction a using Quotient.inductionOn
    rw [← ha, connectingMap_mk]
    exact incl_shift_null φ k _

lemma incl_const (k : ℕ) : (fiberIncl φ).piMap k ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ := by
  rw [piMap_mk, genLoopMap_const]

lemma conn_const (k : ℕ) : connectingMap φ k ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ := by
  rw [connectingMap_mk, genLoopMap_const, loopShiftGen_const]

lemma eq_const_of (k : ℕ) (e : π_ k (HomotopyFiber φ).carrier (HomotopyFiber φ).pt)
    (h1 : (fiberProj φ).piMap k e = ⟦GenLoop.const⟧)
    (h2 : ∀ w, (fiberIncl φ).piMap k w = ⟦GenLoop.const⟧) : e = ⟦GenLoop.const⟧ := by
  induction e using Quotient.inductionOn
  rename_i e
  obtain ⟨w, hw⟩ := exact2_gen φ k e h1
  rw [← hw]; exact h2 _

end Fib

lemma PointedMap_ext {X Y : PointedSpace} {f g : PointedMap X Y} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

lemma subsingleton_loop (K : PointedSpace) (k : ℕ) (h : Subsingleton (π_ (k + 1) K.carrier K.pt)) :
    Subsingleton (π_ k (LoopSpacePt K).carrier (LoopSpacePt K).pt) :=
  (loopShift_bij K k).2.subsingleton

lemma part2 (n : ℕ) (hn : 2 ≤ n) (X K : PointedSpace) (φ : PointedMap X K)
    (hX : IsConnectedUpTo X (n - 1)) (hK : IsEilenbergMacLane K n)
    (hφ : Function.Bijective (connectingMap φ (n - 1))) :
    IsConnectedUpTo (HomotopyFiber φ) n ∧
      (∀ k, n < k → Function.Bijective ((fiberProj φ).piMap k)) ∧
      IsEilenbergMacLane (LoopSpacePt K) (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hn1 : m + 2 - 1 = m + 1 := by omega
  rw [hn1] at hX hφ
  have hEM : IsEilenbergMacLane (LoopSpacePt K) (m + 1) := fun k hk =>
    subsingleton_loop K k (hK (k + 1) (by omega))
  refine ⟨?_, ?_, by rw [hn1]; exact hEM⟩
  · intro k hk
    have key : ∀ e : π_ k (HomotopyFiber φ).carrier (HomotopyFiber φ).pt, e = ⟦GenLoop.const⟧ := by
      intro e
      rcases Nat.lt_or_ge k (m + 2) with hk2 | hk2
      · -- k ≤ m + 1
        have hXk := hX k (by omega)
        apply eq_const_of φ k e (Subsingleton.elim _ _)
        intro w
        by_cases hkm : k = m + 1
        · subst hkm
          apply (exact3 φ (m + 1) w).2
          exact hφ.2 w
        · have := hEM k hkm
          rw [Subsingleton.elim w ⟦GenLoop.const⟧, incl_const]
      · have hkeq : k = m + 2 := by omega
        subst hkeq
        apply eq_const_of φ (m + 2) e
        · have h1 := (exact1 φ (m + 1) ((fiberProj φ).piMap (m + 2) e)).1 ⟨e, rfl⟩
          rw [← conn_const φ (m + 1)] at h1
          exact hφ.1 h1
        · intro w
          have := hEM (m + 2) (by omega)
          rw [Subsingleton.elim w ⟦GenLoop.const⟧, incl_const]
    exact ⟨fun a b => (key a).trans (key b).symm⟩
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    constructor
    · intro e1 e2 he
      let P : π_ (j + 1) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt →* π_ (j + 1) X.carrier X.pt :=
        MonoidHom.mk' ((fiberProj φ).piMap (j + 1)) (piMap_mul (fiberProj φ) j)
      have h1 : (fiberProj φ).piMap (j + 1) (e1 * e2⁻¹) = 1 := by
        have : P (e1 * e2⁻¹) = 1 := by
          rw [map_mul, map_inv]; exact mul_inv_eq_one.2 he
        exact this
      obtain ⟨w, hw⟩ := (exact2 φ j _).1 h1
      have := hEM (j + 1) (by omega)
      rw [Subsingleton.elim w ⟦GenLoop.const⟧, incl_const, ← HomotopyGroup.one_def] at hw
      exact (mul_inv_eq_one.1 hw.symm)
    · intro a
      have := hEM j (by omega)
      exact (exact1 φ j a).2 (Subsingleton.elim _ _)

end MyH

open MyH in
theorem OMA.solution : type_of% @OMA.S_mo_435823.main := by
  refine ⟨fun X Y f k => ⟨piMap_one f k, piMap_mul f k⟩,
    fun K k => ⟨loopShift_bij K k, loopShift_one K k, loopShift_mul K k⟩,
    fun X K φ k => ⟨exact1 φ k, exact2 φ k, exact3 φ k⟩, part2, ?_⟩
  intro n hn X Y K_X K_Y φ_X φ_Y f g H hX hKX hφX hY hKY hφY
  intro fE
  have hcomm : (fiberProj φ_Y).comp fE = f.comp (fiberProj φ_X) :=
    PointedMap_ext (ContinuousMap.ext fun p => by rfl)
  refine ⟨hcomm, fun HD => ?_⟩
  obtain ⟨cX, bijX, -⟩ := part2 n hn X K_X φ_X hX hKX hφX
  obtain ⟨cY, bijY, -⟩ := part2 n hn Y K_Y φ_Y hY hKY hφY
  let b_X := Equiv.ofBijective _ (bijX (n + 1) (Nat.lt_succ_self n))
  let b_Y := Equiv.ofBijective _ (bijY (n + 1) (Nat.lt_succ_self n))
  let h_X := Equiv.ofBijective _ (HD.hurewicz_bijective _ cX)
  let h_Y := Equiv.ofBijective _ (HD.hurewicz_bijective _ cY)
  refine ⟨b_X, b_Y, h_X, h_Y, fun e => rfl, fun e => rfl, fun e => rfl, fun e => rfl, fun a => ?_⟩
  obtain ⟨e, rfl⟩ := b_X.surjective a
  rw [Equiv.symm_apply_apply]
  have h1 : h_X e = HD.hurewicz _ e := rfl
  rw [h1, HD.hurewicz_natural]
  have h2 : HD.hurewicz (HomotopyFiber φ_Y) (fE.piMap (n + 1) e) = h_Y (fE.piMap (n + 1) e) := rfl
  rw [h2, Equiv.symm_apply_apply]
  have h3 : b_Y (fE.piMap (n + 1) e) = (fiberProj φ_Y).piMap (n + 1) (fE.piMap (n + 1) e) := rfl
  have h4 : b_X e = (fiberProj φ_X).piMap (n + 1) e := rfl
  rw [h3, h4, ← piMap_comp, ← piMap_comp, hcomm]
