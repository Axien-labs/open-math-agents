import OMAStatements.S_mo_139449
import Mathlib
open Set Filter
open scoped Topology

lemma key (u g : ℝ → ℝ) (s : Set ℝ) (hs : IsOpen s) (hgu : ∀ y ∈ s, g y = u y)
    (l : Filter ℝ) (hl : l ≤ 𝓝[≠] (0:ℝ)) (hls : s ∈ l)
    (hc : ContinuousAt u 0) (a : ℝ)
    (ht : Tendsto (fun x => (deriv (deriv u) x - u x) / x) (𝓝[≠] (0 : ℝ)) (𝓝 a))
    (hg0 : g 0 = u 0) :
    Tendsto (deriv (deriv g)) l (𝓝 (g 0)) := by
  have h1 : ∀ y ∈ s, deriv g y = deriv u y := by
    intro y hy
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hs.mem_nhds hy] with z hz using hgu z hz
  have h2 : ∀ x ∈ s, deriv (deriv g) x = deriv (deriv u) x := by
    intro x hx
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hs.mem_nhds hx] with z hz using h1 z hz
  have h3 : Tendsto (fun x => x * ((deriv (deriv u) x - u x) / x) + u x) (𝓝[≠] (0:ℝ)) (𝓝 (0 * a + u 0)) := by
    apply Tendsto.add
    · apply Tendsto.mul _ ht
      exact tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto' 0 0 rfl)
    · exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (deriv (deriv u)) (𝓝[≠] (0:ℝ)) (𝓝 (u 0)) := by
    rw [zero_mul, zero_add] at h3
    apply h3.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : x ≠ 0 := hx
    field_simp
    ring
  rw [hg0]
  apply (h4.mono_left hl).congr'
  filter_upwards [hls] with x hx using (h2 x hx).symm

lemma contAt (f : ℝ → ℝ → ℝ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hc : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc (-1) 1 ×ˢ Icc 0 1)) :
    ContinuousAt (fun y => f y t) 0 := by
  have : ContinuousOn (fun y => f y t) (Icc (-1) 1) := by
    have := hc.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
      (s := Icc (-1:ℝ) 1) (fun y hy => ⟨hy, ht⟩)
    exact this
  exact this.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))

theorem OMA.solution : type_of% @OMA.S_mo_139449.main := by
  have P1 : ∀ f g₀ g₁, OMA.S_mo_139449.IsMixedSolution f g₀ g₁ →
      Tendsto (deriv (deriv g₀)) (𝓝[>] (0 : ℝ)) (𝓝 (g₀ 0)) ∧
      Tendsto (deriv (deriv g₁)) (𝓝[<] (0 : ℝ)) (𝓝 (g₁ 0)) := by
    intro f g₀ g₁ ⟨hc, _, hi, h0, h1⟩
    have t0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_refl _, by norm_num⟩
    have t1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, le_refl _⟩
    obtain ⟨a0, ha0⟩ := (hi 0 t0).2
    obtain ⟨a1, ha1⟩ := (hi 1 t1).2
    constructor
    · apply key (fun y => f y 0) g₀ (Ioo 0 1) isOpen_Ioo
        (fun y hy => (h0 y ⟨hy.1.le, hy.2.le⟩).symm) _
        (nhdsWithin_mono _ (fun x hx => ne_of_gt hx)) (Ioo_mem_nhdsGT (by norm_num))
        (contAt f 0 t0 hc) a0 ha0 (h0 0 ⟨le_refl _, by norm_num⟩).symm
    · apply key (fun y => f y 1) g₁ (Ioo (-1) 0) isOpen_Ioo
        (fun y hy => (h1 y ⟨hy.1.le, hy.2.le⟩).symm) _
        (nhdsWithin_mono _ (fun x hx => ne_of_lt hx)) (Ioo_mem_nhdsLT (by norm_num))
        (contAt f 1 t1 hc) a1 ha1 (h1 0 ⟨by norm_num, le_refl _⟩).symm
  refine ⟨P1, ?_⟩
  rintro g₀ ⟨f, hf⟩
  have h := (P1 f g₀ _ hf).2
  have hz : deriv (deriv (fun _ : ℝ => (1:ℝ))) = fun _ => 0 := by
    funext x; simp
  rw [hz] at h
  have := tendsto_nhds_unique h tendsto_const_nhds
  norm_num at this
