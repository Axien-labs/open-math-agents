import OMAStatements.S_mo_445234
import Mathlib

open Set CategoryTheory

lemma OMA.idem_linInd {R : Type*} [NonUnitalRing R] [Module ℂ R] [IsScalarTower ℂ R R]
    {ι : Type*} (v : ι → R) (h1 : ∀ i, v i * v i = v i) (h0 : ∀ i, v i ≠ 0)
    (h2 : ∀ i j, i ≠ j → v i * v j = 0) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s c hs j hj
  have := congrArg (· * v j) hs
  simp only [Finset.sum_mul, smul_mul_assoc, zero_mul] at this
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [h2 i j hij, smul_zero])
    (fun h => absurd hj h), h1] at this
  exact (smul_eq_zero.mp this).resolve_right (h0 j)

lemma OMA.affkey {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (e : V ≃ᵃⁱ[ℝ] V) (a b : V) :
    e a - e b = e.linearIsometryEquiv (a - b) := by
  simpa using (e.map_vsub a b).symm

theorem OMA.solution : type_of% @OMA.S_mo_445234.main := by
  intro V _ _ P G hPinf hDfin hspan hmap htrans
  set D := OMA.S_mo_445234.Differences P with hD
  have hlin : ∀ (g : G) (d : V), d ∈ D → g.val.linearIsometryEquiv d ∈ D := by
    rintro g d ⟨K, hK, x, hx, y, hy, rfl⟩
    obtain ⟨L, hL, hgL⟩ := hmap g K hK
    exact ⟨L, hL, g.val x, hgL x hx, g.val y, hgL y hy, OMA.affkey _ _ _⟩
  have hfinG : Finite G := by
    have : Finite D := hDfin.to_subtype
    let φ : G → (D → D) := fun g d => ⟨g.val.linearIsometryEquiv d, hlin g d d.2⟩
    refine Finite.of_injective φ ?_
    intro g h hgh
    have heq : ∀ d ∈ D, g.val.linearIsometryEquiv d = h.val.linearIsometryEquiv d := by
      intro d hd
      have := congrArg (fun F => (F ⟨d, hd⟩ : V)) hgh
      simpa [φ] using this
    have hall : ∀ v, g.val.linearIsometryEquiv v = h.val.linearIsometryEquiv v := by
      intro v
      have : (g.val.linearIsometryEquiv.toLinearEquiv.toLinearMap) =
          (h.val.linearIsometryEquiv.toLinearEquiv.toLinearMap) := by
        apply LinearMap.ext_on_range (v := fun d : D => (d : V))
        · rw [Subtype.range_coe]; exact hspan
        · intro d; exact heq d d.2
      exact congrArg (fun F => F v) this
    have hk := htrans (h⁻¹ * g) ⟨h.val⁻¹ (g.val 0), fun x => ?_⟩
    · have : g = h * (h⁻¹ * g) := by group
      rw [this, hk, mul_one]
    · have e1 : (h.val⁻¹ (g.val x)) - h.val⁻¹ (g.val 0) = x := by
        rw [OMA.affkey, OMA.affkey, sub_zero, hall, ← sub_zero x, ← OMA.affkey, ← OMA.affkey]
        simp
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, AffineIsometryEquiv.coe_mul,
        Function.comp_apply]
      exact eq_add_of_sub_eq e1
  have := hfinG
  refine ⟨hfinG, inferInstance, ?_⟩
  intro _ A _ u hu0 horth hcomp Φ
  have hidem : ∀ x : P, u (𝟙 x) * u (𝟙 x) = u (𝟙 x) := by
    intro x; rw [hcomp]; simp
  have keyfin : ∀ T : Set P, (∀ x ∈ T, Φ (u (𝟙 x)) ≠ 0) → T.Finite := by
    intro T hT
    have li : LinearIndependent ℂ (fun x : T => Φ (u (𝟙 (x : P)))) :=
      OMA.idem_linInd _ (fun i => by rw [← map_mul, hidem]) (fun i => hT i i.2)
        (fun i j hij => by
          rw [← map_mul, horth _ _ (fun h => hij (Subtype.ext h)), map_zero])
    exact Set.finite_coe_iff.mp li.finite
  refine ⟨fun hinj => ?_, {x | Φ (u (𝟙 x)) ≠ 0}, keyfin _ (fun x hx => hx), ?_⟩
  · have := keyfin Set.univ (fun x _ h => hu0 x (hinj (by rw [h, map_zero])))
    exact hPinf (Set.finite_coe_iff.mp (Set.finite_univ_iff.mp this))
  · intro x y f
    have hl : u f = u (𝟙 x) * u f := by rw [hcomp]; simp
    have hr : u f = u f * u (𝟙 y) := by rw [hcomp]; simp
    have hx : u (𝟙 x) = u f * u (inv f) := by rw [hcomp]; simp
    have hy : u (𝟙 y) = u (inv f) * u f := by rw [hcomp]; simp
    have A1 : Φ (u f) ≠ 0 ↔ Φ (u (𝟙 x)) ≠ 0 := by
      constructor
      · intro h h'; apply h; rw [hl, map_mul, h', zero_mul]
      · intro h h'; apply h; rw [hx, map_mul, h', zero_mul]
    have A2 : Φ (u f) ≠ 0 ↔ Φ (u (𝟙 y)) ≠ 0 := by
      constructor
      · intro h h'; apply h; rw [hr, map_mul, h', mul_zero]
      · intro h h'; apply h; rw [hy, map_mul, h', mul_zero]
    simp only [Set.mem_ofPred_eq]
    exact ⟨A1.symm.trans A2, A1⟩
