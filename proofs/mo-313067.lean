import OMAStatements.S_mo_313067
import Mathlib
open OMA.S_mo_313067

namespace MO313067


lemma sSup_add_one_le {S : Set ℕ∞} {B : ℕ∞} (h : ∀ r : ℕ, (r : ℕ∞) ∈ S → (r : ℕ∞) + 1 ≤ B)
    (hS : ∀ n ∈ S, ∃ r : ℕ, n = r) (h1 : 1 ≤ B) : sSup S + 1 ≤ B := by
  induction B using ENat.recTopCoe with
  | top => simp
  | coe m =>
    have hm : 1 ≤ m := by exact_mod_cast h1
    have : sSup S ≤ ((m - 1 : ℕ) : ℕ∞) := by
      apply sSup_le
      intro n hn
      obtain ⟨r, rfl⟩ := hS n hn
      have := h r hn
      have : r + 1 ≤ m := by exact_mod_cast this
      exact_mod_cast (by omega : r ≤ m - 1)
    calc sSup S + 1 ≤ ((m - 1 : ℕ) : ℕ∞) + 1 := by gcongr
      _ = m := by rw [← ENat.natCast_one, ← ENat.natCast_add]; congr 1; omega

lemma part1_list {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (N : ℕ)
    (hmul : ∀ i j : ℕ, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, a * b ∈ 𝒜 (i + j))
    (htop : ∀ d : ℕ, N < d → 𝒜 d = ⊥) :
    ∀ L : List (ℕ × A), (∀ p ∈ L, 0 < p.1 ∧ p.2 ∈ 𝒜 p.1) → ∀ e x, x ∈ 𝒜 e →
      x * (L.map Prod.snd).prod ≠ 0 →
      L.length + 1 ≤ ((Finset.Icc e N).filter (fun d => 𝒜 d ≠ ⊥)).card := by
  intro L
  induction L with
  | nil =>
    intro _ e x hx hne
    simp only [List.map_nil, List.prod_nil, mul_one] at hne
    have hne' : 𝒜 e ≠ ⊥ := by
      intro h; rw [h] at hx; exact hne (by simpa using hx)
    have he : e ≤ N := by
      by_contra h; exact hne' (htop e (by omega))
    simp only [List.length_nil, zero_add, Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero]
    intro h
    have : e ∈ (Finset.Icc e N).filter (fun d => 𝒜 d ≠ ⊥) := by
      simp [he, hne']
    rw [h] at this; simp at this
  | cons p L ih =>
    intro hL e x hx hne
    have hp := hL p (by simp)
    have hL' : ∀ q ∈ L, 0 < q.1 ∧ q.2 ∈ 𝒜 q.1 := fun q hq => hL q (by simp [hq])
    simp only [List.map_cons, List.prod_cons] at hne
    rw [← mul_assoc] at hne
    have h1 := ih hL' (e + p.1) (x * p.2) (hmul _ _ _ hx _ hp.2) hne
    have hxne : x ≠ 0 := by rintro rfl; simp at hne
    have hne' : 𝒜 e ≠ ⊥ := by
      intro h; rw [h] at hx; exact hxne (by simpa using hx)
    have he : e ≤ N := by
      by_contra h; exact hne' (htop e (by omega))
    have hsub : insert e ((Finset.Icc (e + p.1) N).filter (fun d => 𝒜 d ≠ ⊥)) ⊆
        (Finset.Icc e N).filter (fun d => 𝒜 d ≠ ⊥) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
      rcases hy with rfl | ⟨⟨h1, h2⟩, h3⟩
      · exact ⟨⟨le_rfl, he⟩, hne'⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
    have hnot : e ∉ (Finset.Icc (e + p.1) N).filter (fun d => 𝒜 d ≠ ⊥) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    simp only [List.length_cons]; omega

lemma part1 : ∀ (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]
      (𝒜 : ℕ → Submodule k A) (N : ℕ),
      (1 : A) ∈ 𝒜 0 →
      (∀ i j : ℕ, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, a * b ∈ 𝒜 (i + j)) →
      (∀ d : ℕ, N < d → 𝒜 d = ⊥) →
      (∀ d : ℕ, d ≤ N → Module.Finite k (𝒜 d)) →
      (1 : A) ≠ 0 →
      cupLength k 𝒜 + 1 ≤ (bettiSum k 𝒜 N : ℕ∞) := by
  intro k _ A _ _ 𝒜 N h1 hmul htop hfin hne
  have key : ∀ r : ℕ, ∀ (d : Fin r → ℕ) (a : Fin r → A),
      (∀ i, 0 < d i) → (∀ i, a i ∈ 𝒜 (d i)) → (List.ofFn a).prod ≠ 0 →
      r + 1 ≤ bettiSum k 𝒜 N := by
    intro r d a hd ha hprod
    have := part1_list 𝒜 N hmul htop (List.ofFn fun i => (d i, a i))
      (by intro p hp; simp only [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp; exact ⟨hd i, ha i⟩)
      0 1 h1 (by
        rw [one_mul]
        have : (List.ofFn fun i => (d i, a i)).map Prod.snd = List.ofFn a := by
          simp [List.map_ofFn, Function.comp_def]
        rw [this]; exact hprod)
    simp only [List.length_ofFn] at this
    refine le_trans this ?_
    unfold bettiSum
    calc ((Finset.Icc 0 N).filter (fun d => 𝒜 d ≠ ⊥)).card
        = ∑ d ∈ (Finset.range (N+1)).filter (fun d => 𝒜 d ≠ ⊥), 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          congr 2
          ext x; simp [Nat.lt_succ_iff]
      _ ≤ ∑ d ∈ (Finset.range (N+1)).filter (fun d => 𝒜 d ≠ ⊥), Module.finrank k (𝒜 d) := by
          apply Finset.sum_le_sum
          intro d hd
          simp only [Finset.mem_filter, Finset.mem_range] at hd
          haveI := hfin d (by omega)
          rw [Nat.one_le_iff_ne_zero]
          intro h0
          exact hd.2 (Submodule.finrank_eq_zero.mp h0)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  apply sSup_add_one_le
  · intro r hr
    obtain ⟨r', hr', d, a, hd, ha, hp⟩ := hr
    have : r = r' := by exact_mod_cast hr'
    subst this
    exact_mod_cast key r d a hd ha hp
  · intro n hn; obtain ⟨r, rfl, _⟩ := hn; exact ⟨r, rfl⟩
  · have := key 0 Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (by simpa using hne)
    exact_mod_cast (by omega : 1 ≤ bettiSum k 𝒜 N)



lemma part2_list {X : Type*} {A : Type*} [Ring A] (vanish : Set X → Set A)
    (good : Set X → Prop)
    (hmulv : ∀ U V : Set X, ∀ a ∈ vanish U, ∀ b ∈ vanish V, a * b ∈ vanish (U ∪ V)) :
    ∀ l : List (Set X), l ≠ [] → (∀ u ∈ l, good u) → ∀ L : List A, l.length ≤ L.length →
      (∀ a ∈ L, ∀ u, good u → a ∈ vanish u) →
      ∃ b c, L.prod = b * c ∧ b ∈ vanish {x | ∃ u ∈ l, x ∈ u} := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons u l ih =>
    intro _ hgood L hlen hL
    match L, hlen with
    | a :: L', hlen =>
      have ha : a ∈ vanish u := hL a (by simp) u (hgood u (by simp))
      by_cases hl : l = []
      · subst hl
        refine ⟨a, L'.prod, by simp, ?_⟩
        have : {x | ∃ u' ∈ [u], x ∈ u'} = u := by ext; simp
        rw [this]; exact ha
      · obtain ⟨b, c, hbc, hb⟩ := ih hl (fun v hv => hgood v (by simp [hv])) L'
          (by simp at hlen; omega) (fun x hx => hL x (by simp [hx]))
        refine ⟨a * b, c, by simp [hbc, mul_assoc], ?_⟩
        have : {x | ∃ u' ∈ u :: l, x ∈ u'} = u ∪ {x | ∃ u' ∈ l, x ∈ u'} := by
          ext; simp
        rw [this]; exact hmulv _ _ _ ha _ hb

lemma part2 : ∀ (X : Type*) [TopologicalSpace X] [Nonempty X]
      (R : Type*) [CommRing R] (A : Type*) [Ring A] [Algebra R A]
      (𝒜 : ℕ → Submodule R A) (vanish : Set X → Submodule R A),
      (∀ U : Set X, IsOpen U →
        (∃ x₀ : X, ContinuousMap.Homotopic
          ⟨(Subtype.val : U → X), continuous_subtype_val⟩
          (ContinuousMap.const U x₀)) →
        ∀ d : ℕ, 0 < d → 𝒜 d ≤ vanish U) →
      (∀ U V : Set X, ∀ a ∈ vanish U, ∀ b ∈ vanish V, a * b ∈ vanish (U ∪ V)) →
      vanish Set.univ = ⊥ →
      cupLength R 𝒜 + 1 ≤ lsCat X := by
  intro X _ hX R _ A _ _ 𝒜 vanish hvan hmulv huniv
  unfold lsCat
  apply le_sInf
  rintro _ ⟨U, hcov, hopen, hnull, rfl⟩
  have hUne : U.toList ≠ [] := by
    intro h
    have : U = ∅ := by simpa using h
    subst this
    obtain ⟨x⟩ := hX
    have : x ∈ (⋃ u ∈ (∅ : Finset (Set X)), u) := by rw [hcov]; trivial
    simp at this
  apply sSup_add_one_le
  · intro r hr
    obtain ⟨r', hr', d, a, hd, ha, hp⟩ := hr
    have : r = r' := by exact_mod_cast hr'
    subst this
    have : r < U.card := by
      by_contra hcon
      apply hp
      obtain ⟨b, c, hbc, hb⟩ := part2_list (fun s => (vanish s : Set A))
        (fun u => IsOpen u ∧ ∃ x₀ : X, ContinuousMap.Homotopic
          ⟨(Subtype.val : u → X), continuous_subtype_val⟩ (ContinuousMap.const u x₀))
        (fun U V a ha b hb => hmulv U V a ha b hb) U.toList hUne
        (fun u hu => ⟨hopen u (by simpa using hu), hnull u (by simpa using hu)⟩)
        (List.ofFn a) (by simp; omega)
        (by
          intro x hx u hu
          simp only [List.mem_ofFn] at hx
          obtain ⟨i, rfl⟩ := hx
          exact hvan u hu.1 hu.2 (d i) (hd i) (ha i))
      have : {x | ∃ u ∈ U.toList, x ∈ u} = Set.univ := by
        rw [← hcov]; ext; simp
      rw [this, huniv] at hb
      simp only [SetLike.mem_coe, Submodule.mem_bot] at hb
      rw [hbc, hb, zero_mul]
    exact_mod_cast (by omega : r + 1 ≤ U.card)
  · intro n hn; obtain ⟨r, rfl, _⟩ := hn; exact ⟨r, rfl⟩
  · have : 0 < U.card := by
      rw [Finset.card_pos]; by_contra h; simp [Finset.not_nonempty_iff_eq_empty.mp h] at hUne
    exact_mod_cast this



lemma sphere_vec_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q x : E) (hq : ‖q‖ = 1) (hx : ‖x‖ = 1) (hxq : x ≠ -q) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • q ≠ 0 := by
  intro h
  have h1 : (1 - t) • x = -(t • q) := eq_neg_of_add_eq_zero_left h
  have h2 : ‖(1 - t) • x‖ = ‖-(t • q)‖ := by rw [h1]
  rw [norm_neg, norm_smul, norm_smul, hx, hq, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht0, abs_of_nonneg (by linarith)] at h2
  have ht : t = 1 / 2 := by linarith
  subst ht
  apply hxq
  have : (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • (-q) := by
    rw [smul_neg]; norm_num at h1 ⊢; exact h1
  exact smul_right_injective E (by norm_num : (1/2 : ℝ) ≠ 0) this

lemma sphere_contract {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : E) (hq : ‖q‖ = 1) :
    ∃ x₀ : Metric.sphere (0 : E) 1, ContinuousMap.Homotopic
      ⟨(Subtype.val : ({x | x.1 ≠ -q} : Set (Metric.sphere (0 : E) 1)) → Metric.sphere (0 : E) 1),
        continuous_subtype_val⟩
      (ContinuousMap.const ({x | x.1 ≠ -q} : Set (Metric.sphere (0 : E) 1)) x₀) := by
  have hqs : q ∈ Metric.sphere (0 : E) 1 := by simpa using hq
  refine ⟨⟨q, hqs⟩, ⟨?_⟩⟩
  let v : unitInterval × ({x | x.1 ≠ -q} : Set (Metric.sphere (0 : E) 1)) → E :=
    fun p => (1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • q
  have hv : ∀ p, v p ≠ 0 := by
    intro p
    exact sphere_vec_ne_zero q p.2.1.1 hq (by simpa using p.2.1.2) p.2.2 _ p.1.2.1 p.1.2.2
  have hvc : Continuous v := by
    apply Continuous.add
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    · exact (continuous_subtype_val.comp continuous_fst).smul continuous_const
  refine
    { toFun := fun p => ⟨‖v p‖⁻¹ • v p, by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv p))]⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }
  · apply Continuous.subtype_mk
    exact ((hvc.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hv p))).smul hvc
  · intro x
    apply Subtype.ext
    have hx : ‖x.1.1‖ = 1 := by simpa using x.1.2
    simp [v, hx]
  · intro x
    apply Subtype.ext
    simp [v, hq]
    rfl

lemma part3 : ∀ n : ℕ,
      lsCat (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≤ 2 := by
  intro n
  set E := EuclideanSpace ℝ (Fin (n + 1))
  let p : E := EuclideanSpace.single 0 1
  have hp : ‖p‖ = 1 := by simp only [p]; rw [EuclideanSpace.norm_single]; simp
  have hnp : ‖-p‖ = 1 := by rw [norm_neg, hp]
  let U1 : Set (Metric.sphere (0 : E) 1) := {x | x.1 ≠ -p}
  let U2 : Set (Metric.sphere (0 : E) 1) := {x | x.1 ≠ -(-p)}
  unfold lsCat
  apply sInf_le_of_le (b := (({U1, U2} : Finset _).card : ℕ∞))
  · refine ⟨{U1, U2}, ?_, ?_, ?_, rfl⟩
    · ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.iUnion_iUnion_eq_or_left,
        Set.iUnion_iUnion_eq_left, Set.mem_union, Set.mem_univ, iff_true]
      by_contra h
      simp only [not_or, U1, U2, Set.mem_setOf_eq, ne_eq, not_not, neg_neg] at h
      have : p = 0 := by
        have h2 : p = -p := by rw [← neg_neg p]; rw [neg_neg]; have := h.2.symm.trans h.1; rwa [neg_neg] at this
        have : (2 : ℝ) • p = 0 := by rw [two_smul]; nth_rewrite 1 [h2]; exact neg_add_cancel p
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      rw [this, norm_zero] at hp; norm_num at hp
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact (isClosed_singleton (x := -p)).preimage continuous_subtype_val |>.isOpen_compl
      · exact (isClosed_singleton (x := -(-p))).preimage continuous_subtype_val |>.isOpen_compl
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact sphere_contract p hp
      · exact sphere_contract (-p) hnp
  · exact_mod_cast Finset.card_le_two



lemma shift_pow_apply (R : Type*) [CommRing R] (m d : ℕ) (i j : Fin m) :
    (shiftMat R m ^ d) i j = if i.1 + d = j.1 then 1 else 0 := by
  induction d generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Fin.val_inj]
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    simp only [shiftMat, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul]
    by_cases h : i.1 + d < m
    · rw [Finset.sum_eq_single ⟨i.1 + d, h⟩]
      · simp only [true_and, if_true, add_assoc]
      · intro b _ hb
        have : ¬ (i.1 + d = b.1) := fun h' => hb (Fin.ext h'.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · have : ¬ (i.1 + (d + 1) = j.1) := by omega
        simp [this]
      · intro b _
        have : ¬ (i.1 + d = b.1) := by omega
        simp [this]

lemma shift_pow_eq_zero (R : Type*) [CommRing R] (m d : ℕ) (h : m ≤ d) :
    shiftMat R m ^ d = 0 := by
  ext i j
  rw [shift_pow_apply]
  have : ¬ (i.1 + d = j.1) := by omega
  simp [this]

lemma shift_pow_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (m d : ℕ) (h : d < m) :
    shiftMat R m ^ d ≠ 0 := by
  intro h0
  have := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨d, h⟩
  rw [shift_pow_apply] at this
  simp at this

lemma prod_smul_pow (R : Type*) [CommRing R] (m : ℕ) :
    ∀ (r : ℕ) (d : Fin r → ℕ) (a : Fin r → Matrix (Fin m) (Fin m) R) (c : Fin r → R),
      (∀ i, a i = c i • shiftMat R m ^ d i) →
      (List.ofFn a).prod = (∏ i, c i) • shiftMat R m ^ (∑ i, d i) := by
  intro r
  induction r with
  | zero => intro d a c _; simp
  | succ r ih =>
    intro d a c h
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => d i.succ) (fun i => a i.succ)
      (fun i => c i.succ) (fun i => h i.succ), h 0, Fin.prod_univ_succ, Fin.sum_univ_succ,
      smul_mul_smul_comm, pow_add, mul_comm (c 0)]

lemma mem_trunc_pos (R : Type*) [CommRing R] (m d : ℕ) (a : Matrix (Fin m) (Fin m) R)
    (ha : a ∈ truncPolyPiece R m d) : ∃ c : R, a = c • shiftMat R m ^ d := by
  unfold truncPolyPiece at ha
  split_ifs at ha with h
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    exact ⟨c, rfl⟩
  · rw [Submodule.mem_bot] at ha
    exact ⟨0, by simp [ha]⟩

lemma cup_trunc (k : ℕ) :
    cupLength (ZMod 2) (truncPolyPiece (ZMod 2) (2 * k + 2)) = (2 * k + 1 : ℕ) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨r, rfl, d, a, hd, ha, hp⟩
    have hc := fun i => mem_trunc_pos _ _ _ _ (ha i)
    choose c hc using hc
    rw [prod_smul_pow _ _ r d a c hc] at hp
    have : ∑ i, d i < 2 * k + 2 := by
      by_contra hh
      apply hp
      rw [shift_pow_eq_zero _ _ _ (by omega), smul_zero]
    have h2 : r ≤ ∑ i, d i := by
      calc r = ∑ _i : Fin r, 1 := by simp
        _ ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => hd i
    exact_mod_cast (by omega : r ≤ 2 * k + 1)
  · apply le_sSup
    refine ⟨2 * k + 1, rfl, fun _ => 1, fun _ => shiftMat (ZMod 2) (2 * k + 2), fun _ => one_pos,
      fun _ => ?_, ?_⟩
    · unfold truncPolyPiece
      rw [if_pos (by show 1 < 2 * k + 2; omega), pow_one]
      exact Submodule.mem_span_singleton_self _
    · rw [prod_smul_pow _ _ _ (fun _ => 1) _ (fun _ => 1) (fun _ => by simp)]
      simp only [Finset.prod_const_one, one_smul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
      exact shift_pow_ne_zero _ _ _ (by omega)



lemma surf_one (g : ℕ) : surfMat g 1 0 0 = 1 := by
  ext i j
  simp only [surfMat, Matrix.of_apply, Matrix.one_apply, Pi.zero_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega) | simp [sympVec]

lemma surf_zero (g : ℕ) : surfMat g 0 0 0 = 0 := by
  ext i j
  simp only [surfMat, Matrix.of_apply, Pi.zero_apply, Matrix.zero_apply]
  split_ifs <;> simp [sympVec]

lemma surf_mul (g : ℕ) (v w : Fin (2 * g) → ℚ) (z z' : ℚ) :
    surfMat g 0 v z * surfMat g 0 w z' = surfMat g 0 0 (∑ i, v i * sympVec g w i) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i.1 = 0 ∧ j.1 = 2 * g + 1
  · obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    simp only at hij
    obtain ⟨rfl, rfl⟩ := hij
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h1 : surfMat g 0 0 (∑ i, v i * sympVec g w i) ⟨0, hi⟩ ⟨2 * g + 1, hj⟩ =
        ∑ i, v i * sympVec g w i := by
      simp [surfMat]
    rw [h1]
    have h2 : surfMat g 0 v z ⟨0, hi⟩ 0 = 0 := by simp [surfMat]
    have h3 : surfMat g 0 w z' (Fin.last (2 * g)).succ ⟨2 * g + 1, hj⟩ = 0 := by
      simp [surfMat]
    rw [h2, h3, zero_mul, mul_zero, zero_add, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    have hk : k.1 + 1 ≤ 2 * g := k.2
    have hk' : k.1 ≠ 2 * g := by omega
    simp [surfMat, hk, hk']
  · rw [Finset.sum_eq_zero]
    · simp only [surfMat, Matrix.of_apply, Pi.zero_apply]
      split_ifs <;> first | (exfalso; omega) | rfl | simp [sympVec]
    · intro k _
      simp only [surfMat, Matrix.of_apply]
      split_ifs <;> first | (exfalso; omega) | simp

lemma sympVec_zero (g : ℕ) : sympVec g 0 = 0 := by
  funext i; simp only [sympVec]; split_ifs <;> simp

lemma surf_add (g : ℕ) (v w : Fin (2 * g) → ℚ) :
    surfMat g 0 (v + w) 0 = surfMat g 0 v 0 + surfMat g 0 w 0 := by
  ext i j
  simp only [surfMat, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp [sympVec] <;> split_ifs <;> ring

lemma surf_smul (g : ℕ) (c : ℚ) (v : Fin (2 * g) → ℚ) :
    surfMat g 0 (c • v) 0 = c • surfMat g 0 v 0 := by
  ext i j
  simp only [surfMat, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [sympVec] <;> split_ifs <;> ring

lemma surf_smul_z (g : ℕ) (c : ℚ) : c • surfMat g 0 0 1 = surfMat g 0 0 c := by
  ext i j
  simp only [surfMat, Matrix.of_apply, Matrix.smul_apply, Pi.zero_apply, smul_eq_mul]
  split_ifs <;> simp [sympVec]

def surfLin (g : ℕ) : (Fin (2 * g) → ℚ) →ₗ[ℚ] Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ where
  toFun v := surfMat g 0 v 0
  map_add' := surf_add g
  map_smul' := surf_smul g

lemma surfPiece_one (g : ℕ) : surfPiece g 1 = LinearMap.range (surfLin g) := by
  show Submodule.span ℚ (Set.range ⇑(surfLin g)) = _
  rw [← LinearMap.coe_range, Submodule.span_eq]

lemma surfLin_inj (g : ℕ) : Function.Injective (surfLin g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  funext i
  have := congrFun (congrFun hv ⟨0, by omega⟩) ⟨i.1 + 1, by omega⟩
  have hi : i.1 + 1 ≤ 2 * g := i.2
  have hi' : i.1 + 1 ≠ 2 * g + 1 := by omega
  have hi'' : i.1 ≠ 2 * g := by omega
  simpa [surfLin, surfMat, hi, hi', hi''] using this

lemma mem_surf_zero (g : ℕ) (a) (ha : a ∈ surfPiece g 0) : ∃ c : ℚ, a = c • 1 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  exact ⟨c, by rw [surf_one]⟩

lemma mem_surf_ge2 (g d : ℕ) (hd : 2 ≤ d) (a) (ha : a ∈ surfPiece g d) :
    ∃ z, a = surfMat g 0 0 z := by
  match d, hd with
  | 2, _ =>
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    exact ⟨c, surf_smul_z g c⟩
  | n + 3, _ =>
    have : a = 0 := by simpa [surfPiece] using ha
    exact ⟨0, by rw [this, surf_zero]⟩

lemma mem_surf_pos (g d : ℕ) (hd : 0 < d) (a) (ha : a ∈ surfPiece g d) :
    ∃ v z, a = surfMat g 0 v z := by
  rcases Nat.lt_or_ge d 2 with h | h
  · obtain rfl : d = 1 := by omega
    rw [surfPiece_one] at ha
    obtain ⟨v, rfl⟩ := ha
    exact ⟨v, 0, rfl⟩
  · obtain ⟨z, rfl⟩ := mem_surf_ge2 g d h a ha
    exact ⟨0, z, rfl⟩

lemma surf_mult (g : ℕ) :
    ∀ i j : ℕ, ∀ a ∈ surfPiece g i, ∀ b ∈ surfPiece g j, a * b ∈ surfPiece g (i + j) := by
  intro i j a ha b hb
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain ⟨c, rfl⟩ := mem_surf_zero g a ha
    rw [smul_mul_assoc, one_mul, zero_add]; exact Submodule.smul_mem _ _ hb
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain ⟨c, rfl⟩ := mem_surf_zero g b hb
    rw [mul_smul_comm, mul_one, add_zero]; exact Submodule.smul_mem _ _ ha
  by_cases h11 : i = 1 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h11
    obtain ⟨v, z, rfl⟩ := mem_surf_pos g 1 hi a ha
    obtain ⟨w, z', rfl⟩ := mem_surf_pos g 1 hj b hb
    rw [surf_mul, ← surf_smul_z]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · have : a * b = 0 := by
      rcases Nat.lt_or_ge i 2 with hi2 | hi2
      · have hj2 : 2 ≤ j := by omega
        obtain ⟨v, z, rfl⟩ := mem_surf_pos g i hi a ha
        obtain ⟨z', rfl⟩ := mem_surf_ge2 g j hj2 b hb
        rw [surf_mul, sympVec_zero]; simp [surf_zero]
      · obtain ⟨z, rfl⟩ := mem_surf_ge2 g i hi2 a ha
        obtain ⟨w, z', rfl⟩ := mem_surf_pos g j hj b hb
        rw [surf_mul]; simp [surf_zero]
    rw [this]; exact Submodule.zero_mem _

lemma surf_z_ne (g : ℕ) (c : ℚ) (hc : c ≠ 0) : surfMat g 0 0 c ≠ 0 := by
  intro h
  have := congrFun (congrFun h ⟨0, by omega⟩) ⟨2 * g + 1, by omega⟩
  simp [surfMat] at this
  exact hc this

lemma surf_betti (g : ℕ) : bettiSum ℚ (surfPiece g) 2 = 2 + 2 * g := by
  unfold bettiSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have e0 : Module.finrank ℚ (surfPiece g 0) = 1 := by
    show Module.finrank ℚ (Submodule.span ℚ {surfMat g 1 0 0}) = 1
    rw [finrank_span_singleton]; rw [surf_one]; exact one_ne_zero
  have e2 : Module.finrank ℚ (surfPiece g 2) = 1 := by
    show Module.finrank ℚ (Submodule.span ℚ {surfMat g 0 0 1}) = 1
    rw [finrank_span_singleton]; exact surf_z_ne g 1 one_ne_zero
  have e1 : Module.finrank ℚ (surfPiece g 1) = 2 * g := by
    rw [surfPiece_one, LinearMap.finrank_range_of_inj (surfLin_inj g)]
    simp
  rw [e0, e1, e2]; ring

lemma surf_cup (g : ℕ) (hg : 1 ≤ g) : cupLength ℚ (surfPiece g) = 2 := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨r, rfl, d, a, hd, ha, hp⟩
    by_contra hr
    have hr' : 3 ≤ r := by
      by_contra h; apply hr; exact_mod_cast (by omega : r ≤ 2)
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
    apply hp
    have hc := fun i => mem_surf_pos g (d i) (hd i) (a i) (ha i)
    choose v z hc using hc
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    simp only [List.prod_cons]
    rw [← mul_assoc, ← mul_assoc, hc 0, hc (Fin.succ 0), hc (Fin.succ (Fin.succ 0)), surf_mul,
      surf_mul]
    simp [surf_zero]
  · apply le_sSup
    let e0 : Fin (2 * g) → ℚ := Pi.single ⟨0, by omega⟩ 1
    let e1 : Fin (2 * g) → ℚ := Pi.single ⟨1, by omega⟩ 1
    refine ⟨2, rfl, ![1, 1], ![surfMat g 0 e0 0, surfMat g 0 e1 0], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> rw [surfPiece_one] <;>
        exact ⟨_, rfl⟩
    · simp only [List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero,
        List.prod_cons, List.prod_nil, mul_one]
      rw [surf_mul]
      apply surf_z_ne
      have : ∑ i, e0 i * sympVec g e1 i = sympVec g e1 ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [e0]
        · intro b _ hb; simp [e0, Pi.single_apply, hb]
        · simp
      rw [this]
      simp [sympVec, e1, Pi.single_apply]

lemma mem_rp_zero (k : ℕ) (a) (ha : a ∈ rpOddRatPiece k 0) : ∃ c : ℚ, a = c • 1 := by
  simp only [rpOddRatPiece, if_true, pow_zero] at ha
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  exact ⟨c, rfl⟩

lemma mem_rp_pos (k d : ℕ) (hd : 0 < d) (a) (ha : a ∈ rpOddRatPiece k d) :
    ∃ c : ℚ, a = c • shiftMat ℚ 2 ^ 1 := by
  unfold rpOddRatPiece at ha
  rw [if_neg (by omega)] at ha
  split_ifs at ha
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    exact ⟨c, rfl⟩
  · rw [Submodule.mem_bot] at ha
    exact ⟨0, by simp [ha]⟩

lemma rp_mult (k : ℕ) : ∀ i j : ℕ, ∀ a ∈ rpOddRatPiece k i, ∀ b ∈ rpOddRatPiece k j,
    a * b ∈ rpOddRatPiece k (i + j) := by
  intro i j a ha b hb
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain ⟨c, rfl⟩ := mem_rp_zero k a ha
    rw [smul_mul_assoc, one_mul, zero_add]; exact Submodule.smul_mem _ _ hb
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain ⟨c, rfl⟩ := mem_rp_zero k b hb
    rw [mul_smul_comm, mul_one, add_zero]; exact Submodule.smul_mem _ _ ha
  obtain ⟨c, rfl⟩ := mem_rp_pos k i hi a ha
  obtain ⟨c', rfl⟩ := mem_rp_pos k j hj b hb
  rw [smul_mul_smul_comm, ← pow_add, shift_pow_eq_zero _ _ _ (by norm_num), smul_zero]
  exact Submodule.zero_mem _

lemma rp_betti (k : ℕ) : bettiSum ℚ (rpOddRatPiece k) (2 * k + 1) = 2 := by
  unfold bettiSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero]
  · have e0 : Module.finrank ℚ (rpOddRatPiece k 0) = 1 := by
      show Module.finrank ℚ (Submodule.span ℚ {shiftMat ℚ 2 ^ 0}) = 1
      rw [finrank_span_singleton]; exact one_ne_zero
    have e1 : Module.finrank ℚ (rpOddRatPiece k (2 * k + 1)) = 1 := by
      unfold rpOddRatPiece
      rw [if_neg (by omega), if_pos rfl]
      rw [finrank_span_singleton]; exact shift_pow_ne_zero _ _ _ (by norm_num)
    rw [e0, e1]
  · intro i hi
    simp only [Finset.mem_range] at hi
    unfold rpOddRatPiece
    rw [if_neg (by omega), if_neg (by omega)]
    simp

lemma rp_cup (k : ℕ) : cupLength ℚ (rpOddRatPiece k) = 1 := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨r, rfl, d, a, hd, ha, hp⟩
    have hc := fun i => mem_rp_pos k (d i) (hd i) (a i) (ha i)
    choose c hc using hc
    rw [prod_smul_pow _ _ r (fun _ => 1) a c hc] at hp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hp
    have : r < 2 := by
      by_contra hh
      apply hp
      rw [shift_pow_eq_zero _ _ _ (by omega), smul_zero]
    exact_mod_cast (by omega : r ≤ 1)
  · apply le_sSup
    refine ⟨1, rfl, fun _ => 2 * k + 1, fun _ => shiftMat ℚ 2 ^ 1, fun _ => Nat.succ_pos _,
      fun _ => ?_, ?_⟩
    · show shiftMat ℚ 2 ^ 1 ∈ rpOddRatPiece k (2 * k + 1)
      unfold rpOddRatPiece
      rw [if_neg (by omega), if_pos rfl]
      exact Submodule.mem_span_singleton_self _
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      exact shift_pow_ne_zero _ _ _ (by norm_num)

theorem main_proof : type_of% @OMA.S_mo_313067.main := by
  refine ⟨part1, part2, part3, ?_, ?_⟩
  · intro g hg
    exact ⟨by rw [← surf_one]; exact Submodule.mem_span_singleton_self _, surf_mult g,
      surf_betti g, surf_cup g hg⟩
  · intro k
    refine ⟨?_, rp_mult k, rp_betti k, rp_cup k, cup_trunc k, ?_⟩
    · simp only [rpOddRatPiece, if_true, pow_zero]
      exact Submodule.mem_span_singleton_self _
    · intro X _ _ vanish hvan hmulv huniv
      have := part2 X (ZMod 2) _ (truncPolyPiece (ZMod 2) (2 * k + 2)) vanish hvan hmulv huniv
      rw [cup_trunc] at this
      refine le_trans ?_ this
      norm_cast

end MO313067

theorem OMA.solution : type_of% @OMA.S_mo_313067.main := MO313067.main_proof
