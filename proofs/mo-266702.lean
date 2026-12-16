import OMAStatements.S_mo_266702
import Mathlib

open OMA.S_mo_266702

lemma oma_L1 {L : Type*} [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hinv : ∀ x, φ (φ x) = x) (hw : ∃ w : L, φ w ≠ w) (a c : L)
    (ha : a * φ a = 1) (hc : a * φ c + c = 0) :
    ∃ u v : L, u ≠ 0 ∧ ∀ y, u * φ y + u * v = a * φ (u * y + u * v) + c := by
  have h0 : φ 0 = 0 := by simpa using hadd 0 0
  have h1 : φ 1 = 1 := by
    have h : φ 1 ≠ 0 := by
      intro h
      have := hinv 1
      rw [h, h0] at this
      exact zero_ne_one this
    have := hmul 1 1
    rw [one_mul] at this
    exact (mul_right_eq_self₀.mp this.symm).resolve_right h
  let R : L →+* L := ⟨⟨⟨φ, h1⟩, hmul⟩, h0, hadd⟩
  have hneg : ∀ x, φ (-x) = -φ x := fun x => map_neg R x
  have hdiv : ∀ x y, φ (x / y) = φ x / φ y := fun x y => map_div₀ R x y
  have hsub : ∀ x y, φ (x - y) = φ x - φ y := fun x y => map_sub R x y
  obtain ⟨w, hw⟩ := hw
  have hex : ∃ t, t + a * φ t ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have e1 := hcon 1
    rw [h1] at e1
    have e2 := hcon w
    have : a = -1 := by linear_combination e1
    rw [this] at e2
    exact hw (by linear_combination -e2)
  obtain ⟨t, ht⟩ := hex
  set u := t + a * φ t with hu
  have hφu : φ u = φ t + φ a * t := by
    rw [hu, hadd, hmul, hinv]
  have hau : a * φ u = u := by
    rw [hφu]; linear_combination t * ha
  have hu' : φ u ≠ 0 := by
    intro h; rw [h, mul_zero] at hau; exact ht hau.symm
  have hcu : φ c * u = - (c * φ u) := by
    have : a * φ c * φ u = φ c * (a * φ u) := by ring
    rw [hau] at this
    have h2 : a * φ c = -c := by linear_combination hc
    rw [h2] at this
    linear_combination -this
  have hd : φ (c / u) = - (c / u) := by
    rw [hdiv]; field_simp; linear_combination hcu
  have hs0 : w - φ w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  have hs : φ (w - φ w) = -(w - φ w) := by rw [hsub, hinv]; ring
  refine ⟨u, c / u / (w - φ w) * w, ht, ?_⟩
  have hv : φ (c / u / (w - φ w) * w) = c / u / (w - φ w) * φ w := by
    rw [hmul, hdiv, hd, hs]; field_simp
  have key : u * (c / u / (w - φ w) * w) = u * (c / u / (w - φ w) * φ w) + c := by
    field_simp; ring
  intro y
  rw [hadd, hmul, hmul, hv]
  have : a * (φ u * φ y + φ u * (c / u / (w - φ w) * φ w)) + c
      = u * φ y + u * (c / u / (w - φ w) * φ w) + c := by
    linear_combination (φ y + (c / u / (w - φ w) * φ w)) * hau
  rw [this]; linear_combination key

lemma oma_part1 {L : Type*} [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hinv : ∀ x, φ (φ x) = x) (hw : ∃ w : L, φ w ≠ w) (a b : L)
    (h : ∀ x, a * φ (a * φ x + b) + b = x) :
    (a * φ a = 1 ∧ a * φ b + b = 0) ∧
      (∃ u v : L, u ≠ 0 ∧
        (∀ y, u * φ y + u * v = a * φ (u * y + u * v) + b) ∧
        ∃ ψ : {y : L // φ y = y} → {x : L // a * φ x + b = x},
          Function.Injective ψ ∧ Function.Surjective ψ) := by
  have h0 : φ 0 = 0 := by simpa using hadd 0 0
  have h1 : φ 1 = 1 := by
    have h : φ 1 ≠ 0 := by
      intro h
      have := hinv 1
      rw [h, h0] at this
      exact zero_ne_one this
    have := hmul 1 1
    rw [one_mul] at this
    exact (mul_right_eq_self₀.mp this.symm).resolve_right h
  have e0 := h 0
  have e1 := h 1
  rw [h0, mul_zero, zero_add] at e0
  rw [h1, mul_one, hadd] at e1
  have hb : a * φ b + b = 0 := e0
  have ha : a * φ a = 1 := by linear_combination e1 - e0
  refine ⟨⟨ha, hb⟩, ?_⟩
  obtain ⟨u, v, hu, hsp⟩ := oma_L1 φ hadd hmul hinv hw a b ha hb
  refine ⟨u, v, hu, hsp, ?_⟩
  have hfix : ∀ y, φ y = y → a * φ (u * y + u * v) + b = u * y + u * v := by
    intro y hy
    have := hsp y
    rw [hy] at this
    exact this.symm
  refine ⟨fun y => ⟨u * y.1 + u * v, hfix y.1 y.2⟩, ?_, ?_⟩
  · intro y y' hyy
    have := congrArg Subtype.val hyy
    simp only at this
    exact Subtype.ext (mul_left_cancel₀ hu (add_right_cancel this))
  · rintro ⟨x, hx⟩
    have e : u * (x / u - v) + u * v = x := by field_simp; ring
    have hy : φ (x / u - v) = x / u - v := by
      have h2 := hsp (x / u - v)
      rw [e, hx] at h2
      exact mul_left_cancel₀ hu (by linear_combination h2 - e)
    refine ⟨⟨x / u - v, hy⟩, Subtype.ext ?_⟩
    exact e

lemma oma_part2 {L : Type*} [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hinv : ∀ x, φ (φ x) = x) (hw : ∃ w : L, φ w ≠ w)
    (n : ℕ) (a : Fin n → L) (f : (i : Fin n) → (Fin n → L) → L)
    (hf : ∀ (i : Fin n) (x y : Fin n → L),
        (∀ j : Fin n, j.val < i.val → x j = y j) → f i x = f i y)
    (hinv2 : ∀ x : Fin n → L, triFrob φ a f (triFrob φ a f x) = x) :
    ∃ Ψ : (Fin n → {y : L // φ y = y}) → {x : Fin n → L // triFrob φ a f x = x},
        Function.Injective Ψ ∧ Function.Surjective Ψ := by
  have h0 : φ 0 = 0 := by simpa using hadd 0 0
  have h1 : φ 1 = 1 := by
    have h : φ 1 ≠ 0 := by
      intro h
      have := hinv 1
      rw [h, h0] at this
      exact zero_ne_one this
    have := hmul 1 1
    rw [one_mul] at this
    exact (mul_right_eq_self₀.mp this.symm).resolve_right h
  -- cocycle
  have C : ∀ (i : Fin n) (z : Fin n → L), (∀ j : Fin n, j.val < i.val → triFrob φ a f z j = z j) →
      a i * φ (a i) = 1 ∧ a i * φ (f i z) + f i z = 0 := by
    intro i z hz
    have key : ∀ t : L, a i * φ (a i * φ t + f i z) + f i z = t := by
      intro t
      have hz' : ∀ j : Fin n, j.val < i.val → Function.update z i t j = z j := by
        intro j hj
        exact Function.update_of_ne (by intro h; rw [h] at hj; exact lt_irrefl _ hj) _ _
      have hfz : f i (Function.update z i t) = f i z := hf i _ _ hz'
      have hF : ∀ j : Fin n, j.val < i.val →
          triFrob φ a f (Function.update z i t) j = z j := by
        intro j hj
        rw [← hz j hj]
        unfold triFrob
        rw [hz' j hj, hf j (Function.update z i t) z (fun k hk => hz' k (lt_trans hk hj))]
      have this : a i * φ (triFrob φ a f (Function.update z i t) i)
          + f i (triFrob φ a f (Function.update z i t)) = Function.update z i t i :=
        congrFun (hinv2 (Function.update z i t)) i
      have e2 : f i (triFrob φ a f (Function.update z i t)) = f i z :=
        hf i _ _ (fun j hj => by rw [hF j hj])
      have e3 : triFrob φ a f (Function.update z i t) i = a i * φ t + f i z := by
        unfold triFrob; rw [Function.update_self, hfz]
      rw [e2, e3, Function.update_self] at this
      exact this
    have k0 := key 0
    have k1 := key 1
    rw [h0, mul_zero, zero_add] at k0
    rw [h1, mul_one, hadd] at k1
    exact ⟨by linear_combination k1 - k0, k0⟩
  have L1' : ∀ a c : L, ∃ u v : L, (a * φ a = 1 ∧ a * φ c + c = 0) →
      u ≠ 0 ∧ ∀ y, u * φ y + u * v = a * φ (u * y + u * v) + c := by
    intro a c
    by_cases h : a * φ a = 1 ∧ a * φ c + c = 0
    · obtain ⟨u, v, hu, hs⟩ := oma_L1 φ hadd hmul hinv hw a c h.1 h.2
      exact ⟨u, v, fun _ => ⟨hu, hs⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose U V hUV using L1'
  have ex : ∀ y : Fin n → L, ∃ x : Fin n → L, ∀ i : Fin n,
      x i = U (a i) (f i x) * y i + U (a i) (f i x) * V (a i) (f i x) := by
    intro y
    have : ∀ k : ℕ, ∃ x : Fin n → L, ∀ i : Fin n, i.val < k →
        x i = U (a i) (f i x) * y i + U (a i) (f i x) * V (a i) (f i x) := by
      intro k
      induction k with
      | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      | succ k ih =>
        obtain ⟨x, hx⟩ := ih
        by_cases hk : k < n
        · obtain ⟨i0, hi0v⟩ : ∃ i0 : Fin n, i0.val = k := ⟨⟨k, hk⟩, rfl⟩
          obtain ⟨g, hg⟩ : ∃ g : L, g = U (a i0) (f i0 x) * y i0
              + U (a i0) (f i0 x) * V (a i0) (f i0 x) := ⟨_, rfl⟩
          refine ⟨Function.update x i0 g, ?_⟩
          intro i hi
          by_cases hi0 : i = i0
          · subst hi0
            have hag : f i (Function.update x i g) = f i x :=
              hf i _ _ (fun j hj => Function.update_of_ne
                (by intro h; rw [h] at hj; exact lt_irrefl _ hj) _ _)
            rw [hag, Function.update_self, hg]
          · have hlt : i.val < k := by
              have : i.val ≠ k := fun h => hi0 (Fin.ext (h.trans hi0v.symm))
              omega
            have hag : f i (Function.update x i0 g) = f i x :=
              hf i _ _ (fun j hj => Function.update_of_ne
                (by intro h; rw [h] at hj; omega) _ _)
            rw [hag, Function.update_of_ne hi0]
            exact hx i hlt
        · refine ⟨x, fun i hi => hx i ?_⟩
          have := i.isLt
          omega
    obtain ⟨x, hx⟩ := this n
    exact ⟨x, fun i => hx i i.isLt⟩
  choose Φ hΦ using ex
  have fixed : ∀ y : Fin n → L, (∀ i, φ (y i) = y i) → ∀ i, triFrob φ a f (Φ y) i = Φ y i := by
    intro y hy
    have : ∀ m : ℕ, ∀ i : Fin n, i.val = m → triFrob φ a f (Φ y) i = Φ y i := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro i hi
        have hpre : ∀ j : Fin n, j.val < i.val → triFrob φ a f (Φ y) j = Φ y j :=
          fun j hj => ih j.val (hi ▸ hj) j rfl
        obtain ⟨c1, c2⟩ := C i (Φ y) hpre
        obtain ⟨_, hsp⟩ := hUV (a i) (f i (Φ y)) ⟨c1, c2⟩
        have := hsp (y i)
        rw [hy i] at this
        unfold triFrob
        rw [← hΦ y i] at this
        exact this.symm
    exact fun i => this i.val i rfl
  refine ⟨fun y => ⟨Φ (fun i => (y i : L)), funext (fixed _ (fun i => (y i).2))⟩, ?_, ?_⟩
  · intro y y' hyy
    have hE := congrArg Subtype.val hyy
    simp only at hE
    funext i
    apply Subtype.ext
    have fx := fixed (fun i => (y i : L)) (fun i => (y i).2)
    obtain ⟨c1, c2⟩ := C i (Φ fun i => (y i : L)) (fun j _ => fx j)
    obtain ⟨hu, _⟩ := hUV (a i) (f i (Φ fun i => (y i : L))) ⟨c1, c2⟩
    have e1 := hΦ (fun i => (y i : L)) i
    have e2 := hΦ (fun i => (y' i : L)) i
    rw [← hE] at e2
    rw [e1] at e2
    exact mul_left_cancel₀ hu (add_right_cancel e2)
  · rintro ⟨x, hx⟩
    have cx : ∀ i, a i * φ (a i) = 1 ∧ a i * φ (f i x) + f i x = 0 :=
      fun i => C i x (fun j _ => congrFun hx j)
    have hy : ∀ i, φ (x i / U (a i) (f i x) - V (a i) (f i x)) =
        x i / U (a i) (f i x) - V (a i) (f i x) := by
      intro i
      obtain ⟨hu, hsp⟩ := hUV (a i) (f i x) (cx i)
      have e : U (a i) (f i x) * (x i / U (a i) (f i x) - V (a i) (f i x))
          + U (a i) (f i x) * V (a i) (f i x) = x i := by field_simp; ring
      have h2 := hsp (x i / U (a i) (f i x) - V (a i) (f i x))
      have hxi := congrFun hx i
      unfold triFrob at hxi
      rw [e, hxi] at h2
      exact mul_left_cancel₀ hu (by linear_combination h2 - e)
    refine ⟨fun i => ⟨x i / U (a i) (f i x) - V (a i) (f i x), hy i⟩, Subtype.ext ?_⟩
    simp only
    have : ∀ m : ℕ, ∀ i : Fin n, i.val = m →
        Φ (fun i => x i / U (a i) (f i x) - V (a i) (f i x)) i = x i := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro i hi
        have hpre : f i (Φ (fun i => x i / U (a i) (f i x) - V (a i) (f i x))) = f i x :=
          hf i _ _ (fun j hj => ih j.val (hi ▸ hj) j rfl)
        obtain ⟨hu, _⟩ := hUV (a i) (f i x) (cx i)
        rw [hΦ _ i, hpre]
        field_simp
        ring
    funext i
    exact this i.val i rfl

theorem OMA.solution : type_of% @OMA.S_mo_266702.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L _ φ hadd hmul hinv hw a b h
    exact oma_part1 φ hadd hmul hinv hw a b h
  · intro L _ φ hadd hmul hinv hw n a f hf hinv2
    exact oma_part2 φ hadd hmul hinv hw n a f hf hinv2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · have hc : Fintype.card {p : Fin 4 × Fin 4 // f4F1 p.1 = p.1 ∧ f4F2 p.1 p.2 = p.2} = 4 := by
        decide
      have : Fintype.card (Fin 2 × Fin 2) =
          Fintype.card {p : Fin 4 × Fin 4 // f4F1 p.1 = p.1 ∧ f4F2 p.1 p.2 = p.2} := by
        rw [hc]; simp
      exact ⟨Fintype.equivOfCardEq this, (Fintype.equivOfCardEq this).injective,
        (Fintype.equivOfCardEq this).surjective⟩
