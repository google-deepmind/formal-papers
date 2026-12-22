/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.NormalIntersection

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Normal Cones, Limiting Subdifferentials, and Lipschitz Continuity at Infinity

This module develops first-order variational analysis at infinity in real inner product spaces:

1. **Normal cone at infinity (`VariationalAnalysis.normalConeAtInfinity`)**:
   the outer limit `N(∞; Ω)` of Fréchet normal vectors along unbounded sequences in `Ω`,
   its closedness, conicity, characterization via limiting normals on locally closed sets, and
   the normal cone intersection rule at infinity (`normalConeAtInfinity_inter_subset`).
2. **Limiting and singular subdifferentials at infinity
   (`VariationalAnalysis.limitingSubdiffAtInfinity`,
   `VariationalAnalysis.horizonSubdiffAtInfinity`)**:
   defined epigraphically via `epigraphNormalSetAtInfinity`, together with their limiting
   representations via `innerLimitingSubdiff` and `innerFrechetSubdiff` and the indicator
   function identities `∂δ_Ω(∞) = ∂^∞ δ_Ω(∞) = N(∞; Ω)`.
3. **Lipschitz continuity at infinity (`VariationalAnalysis.IsLipschitzAtInfinity`)**:
   uniform Lipschitz behavior outside a bounded ball.

## Main declarations

- `VariationalAnalysis.normalConeAtInfinity`, `VariationalAnalysis.normalConeAtInfinity_def`,
  `VariationalAnalysis.mem_normalConeAtInfinity_iff`,
  `VariationalAnalysis.isClosed_normalConeAtInfinity`,
  `VariationalAnalysis.smul_mem_normalConeAtInfinity`,
  `VariationalAnalysis.zero_mem_normalConeAtInfinity_of_not_isBounded`,
  `VariationalAnalysis.normalConeAtInfinity_eq_empty_of_isBounded`,
  `VariationalAnalysis.normalConeAtInfinity_univ`,
  `VariationalAnalysis.mem_normalConeAtInfinity_Iic_iff`,
  `VariationalAnalysis.mem_normalConeAtInfinity_iff_exists_innerLimitingNormalCone`,
  `VariationalAnalysis.normalConeAtInfinity_inter_subset`.
- `VariationalAnalysis.epigraphNormalSetAtInfinity`,
  `VariationalAnalysis.limitingSubdiffAtInfinity`, `VariationalAnalysis.horizonSubdiffAtInfinity`,
  `VariationalAnalysis.isClosed_limitingSubdiffAtInfinity`,
  `VariationalAnalysis.isClosed_horizonSubdiffAtInfinity`,
  `VariationalAnalysis.smul_mem_horizonSubdiffAtInfinity`,
  `VariationalAnalysis.mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff`,
  `VariationalAnalysis.mem_limitingSubdiffAtInfinity_iff_exists_innerFrechetSubdiff`,
  `VariationalAnalysis.mem_horizonSubdiffAtInfinity_iff_exists_innerLimitingSubdiff`,
  `VariationalAnalysis.limitingSubdiffAtInfinity_charIndicator`,
  `VariationalAnalysis.horizonSubdiffAtInfinity_charIndicator`.
- `VariationalAnalysis.IsLipschitzAtInfinity`, `VariationalAnalysis.isLipschitzAtInfinity_def`,
  `VariationalAnalysis.isLipschitzAtInfinity_iff`.

## References

* Nguyen Van Tuyen, *On error bounds and optimality conditions at infinity*, arXiv:2311.01758
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α]
    {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / ((k : ℝ) + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl))
    (by simpa using tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1 hbc))

private lemma tendsto_norm_atTop_of_ge {H : Type*} [SeminormedAddCommGroup H]
    {x : ℕ → H} (hx : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖x k‖) :
    Tendsto (fun k ↦ ‖x k‖) atTop atTop :=
  tendsto_atTop_mono hx (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_norm_atTop_of_dist_lt_one {H : Type*} [SeminormedAddCommGroup H]
    {x y : ℕ → H} (hx_inf : Tendsto (fun k ↦ ‖x k‖) atTop atTop)
    (hyx : ∀ k : ℕ, ‖y k - x k‖ < 1) :
    Tendsto (fun k ↦ ‖y k‖) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_) (hx_inf.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have htri : ‖x k‖ ≤ ‖y k‖ + ‖y k - x k‖ := by
    calc ‖x k‖ = ‖y k - (y k - x k)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖y k‖ + ‖y k - x k‖ := norm_sub_le _ _
  linarith [hyx k]

/-! ### Normal Cone at Infinity -/

section NormalConeAtInfinity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **normal cone to `Ω : Set H` at infinity**, defined as the outer limit of Fréchet normal
vectors along sequences `x k ∈ Ω` with `‖x k‖ → +∞`. -/
def normalConeAtInfinity (Ω : Set H) : Set H :=
  {v | ∃ (x w : ℕ → H), (∀ k, x k ∈ Ω) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
    (∀ k, w k ∈ innerFrechetNormalCone Ω (x k)) ∧ Tendsto w atTop (𝓝 v)}

/-- Definitional unfolding of `VariationalAnalysis.normalConeAtInfinity`. -/
theorem normalConeAtInfinity_def (Ω : Set H) :
    normalConeAtInfinity Ω =
      {v | ∃ (x w : ℕ → H), (∀ k, x k ∈ Ω) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
        (∀ k, w k ∈ innerFrechetNormalCone Ω (x k)) ∧ Tendsto w atTop (𝓝 v)} :=
  rfl

/-- Membership characterization for `VariationalAnalysis.normalConeAtInfinity`. -/
theorem mem_normalConeAtInfinity_iff {Ω : Set H} {v : H} :
    v ∈ normalConeAtInfinity Ω ↔
      ∃ (x w : ℕ → H), (∀ k, x k ∈ Ω) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
        (∀ k, w k ∈ innerFrechetNormalCone Ω (x k)) ∧ Tendsto w atTop (𝓝 v) :=
  Iff.rfl

/-- If `Ω : Set H` is unbounded, then `0 ∈ normalConeAtInfinity Ω`. -/
theorem zero_mem_normalConeAtInfinity_of_not_isBounded {Ω : Set H}
    (hΩ : ¬ Bornology.IsBounded Ω) : (0 : H) ∈ normalConeAtInfinity Ω := by
  have hex : ∀ k : ℕ, ∃ x ∈ Ω, (k : ℝ) + 1 ≤ ‖x‖ := fun k ↦ by
    by_contra h
    push Not at h
    refine hΩ (isBounded_iff_forall_norm_le.2 ⟨(k : ℝ) + 1, fun x hx ↦ (h x hx).le⟩)
  choose x hxΩ hxnorm using hex
  exact ⟨x, fun _ ↦ 0, hxΩ, tendsto_norm_atTop_of_ge hxnorm,
    fun k ↦ zero_mem_innerFrechetNormalCone_iff.2 (hxΩ k), tendsto_const_nhds⟩

/-- If `Ω : Set H` is bounded, then `normalConeAtInfinity Ω = ∅`. -/
@[simp]
theorem normalConeAtInfinity_eq_empty_of_isBounded {Ω : Set H}
    (hΩ : Bornology.IsBounded Ω) : normalConeAtInfinity Ω = ∅ := by
  ext v
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨x, _, hxΩ, hx_inf, _, _⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hΩ
  obtain ⟨k, hk⟩ := (tendsto_atTop.1 hx_inf (R + 1)).exists
  linarith [hR (x k) (hxΩ k)]

/-- Positive scalar invariance of `VariationalAnalysis.normalConeAtInfinity`. -/
theorem smul_mem_normalConeAtInfinity {Ω : Set H} {v : H} {c : ℝ}
    (hc : 0 ≤ c) (hv : v ∈ normalConeAtInfinity Ω) : c • v ∈ normalConeAtInfinity Ω := by
  obtain ⟨x, w, hxΩ, hx_inf, hw, hw_lim⟩ := hv
  exact ⟨x, fun k ↦ c • w k, hxΩ, hx_inf,
    fun k ↦ smul_mem_innerFrechetNormalCone hc (hw k), tendsto_const_nhds.smul hw_lim⟩

/-- The normal cone at infinity `normalConeAtInfinity Ω` is norm-closed. -/
theorem isClosed_normalConeAtInfinity (Ω : Set H) : IsClosed (normalConeAtInfinity Ω) := by
  refine closure_subset_iff_isClosed.1 fun v hv ↦ ?_
  rw [Metric.mem_closure_iff] at hv
  have hex : ∀ k : ℕ, ∃ y ∈ Ω, (k : ℝ) + 1 ≤ ‖y‖ ∧
      ∃ z ∈ innerFrechetNormalCone Ω y, dist z v < (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    have hpos : (0 : ℝ) < (1 : ℝ) / (2 * ((k : ℝ) + 1)) := by positivity
    obtain ⟨u, hu, huv⟩ := hv _ hpos
    obtain ⟨x, w, hxΩ, hx_inf, hw, hw_lim⟩ := hu
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf ((k : ℝ) + 1))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (tendsto_iff_dist_tendsto_zero.1 hw_lim |>.eventually (Iio_mem_nhds hpos))
    let m : ℕ := max N₁ N₂
    refine ⟨x m, hxΩ m, hN₁ m (le_max_left _ _), w m, hw m, ?_⟩
    calc dist (w m) v ≤ dist (w m) u + dist u v := dist_triangle _ _ _
      _ < (1 : ℝ) / (2 * ((k : ℝ) + 1)) + (1 : ℝ) / (2 * ((k : ℝ) + 1)) :=
          add_lt_add (hN₂ m (le_max_right _ _)) (dist_comm v u ▸ huv)
      _ = (1 : ℝ) / ((k : ℝ) + 1) := by field_simp; ring
  choose y hyΩ hynorm z hz hzv using hex
  exact ⟨y, z, hyΩ, tendsto_norm_atTop_of_ge hynorm, hz,
    tendsto_of_dist_lt_one_div hzv tendsto_const_nhds⟩

/-- In a nontrivial inner product space, `normalConeAtInfinity Set.univ = {0}`. -/
@[simp]
theorem normalConeAtInfinity_univ [Nontrivial H] :
    normalConeAtInfinity (Set.univ : Set H) = {0} := by
  ext v
  simp only [mem_singleton_iff]
  constructor
  · rintro ⟨x, w, _, _, hw, hw_lim⟩
    have hw0 : w = fun _ ↦ 0 := funext fun k ↦ by
      simpa [innerFrechetNormalCone_univ] using hw k
    rw [hw0] at hw_lim
    exact tendsto_nhds_unique hw_lim tendsto_const_nhds
  · rintro rfl
    exact zero_mem_normalConeAtInfinity_of_not_isBounded fun h ↦ by
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h
      obtain ⟨u, hu⟩ := exists_ne (0 : H)
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
      have h1 := hR (((max R 0 + 1) / ‖u‖) • u) (mem_univ _)
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu_pos.ne'] at h1
      linarith [le_max_left R 0]

/-- On `ℝ`, `v ∈ normalConeAtInfinity (Set.Iic K) ↔ v = 0`. -/
@[simp]
theorem mem_normalConeAtInfinity_Iic_iff {K v : ℝ} :
    v ∈ normalConeAtInfinity (Set.Iic K) ↔ v = 0 := by
  constructor
  · rintro ⟨x, w, hx, hx_inf, hw, hw_lim⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf (|K| + 1))
    have hw_ev : ∀ᶠ k in atTop, w k = 0 := eventually_atTop.2 ⟨N, fun k hk ↦ by
      have hxk_le : x k ≤ K := hx k
      have hxk_norm : |K| + 1 ≤ |x k| := by simpa [Real.norm_eq_abs] using hN k hk
      have hlt : x k < K := by
        by_cases hK : 0 ≤ K
        · rw [abs_of_nonneg hK] at hxk_norm
          have : x k ≤ -1 := by
            rcases le_or_gt 0 (x k) with h0 | h0
            · rw [abs_of_nonneg h0] at hxk_norm; linarith
            · rw [abs_of_neg h0] at hxk_norm; linarith
          linarith
        · push Not at hK
          rw [abs_of_neg hK] at hxk_norm
          rcases le_or_gt 0 (x k) with h0 | h0
          · linarith
          · rw [abs_of_neg h0] at hxk_norm; linarith
      exact (mem_innerFrechetNormalCone_Iic_iff.1 (hw k)).2.2 hlt⟩
    exact tendsto_nhds_unique (hw_lim.congr' hw_ev) tendsto_const_nhds
  · rintro rfl
    exact zero_mem_normalConeAtInfinity_of_not_isBounded fun h ↦ by
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h
      have h1 := hR (min K 0 - (|R| + 1))
        (Set.mem_Iic.2 (by linarith [min_le_left K 0, abs_nonneg R]))
      rw [Real.norm_eq_abs] at h1
      linarith [min_le_right K 0, le_abs_self R, neg_abs_le (min K 0 - (|R| + 1))]

/-- In a complete inner product space, on a locally closed set `Ω`, `normalConeAtInfinity Ω`
coincides with the outer limit of limiting normal vectors `innerLimitingNormalCone Ω (x k)` along
unbounded sequences `x k ∈ Ω`. -/
theorem mem_normalConeAtInfinity_iff_exists_innerLimitingNormalCone [CompleteSpace H]
    {Ω : Set H} (hΩ : ∀ x ∈ Ω, ∃ r > (0 : ℝ), IsClosed (Ω ∩ Metric.closedBall x r)) {v : H} :
    v ∈ normalConeAtInfinity Ω ↔
      ∃ (x w : ℕ → H), (∀ k, x k ∈ Ω) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
        (∀ k, w k ∈ innerLimitingNormalCone Ω (x k)) ∧ Tendsto w atTop (𝓝 v) := by
  have _ := hΩ
  constructor
  · rintro ⟨x, w, hxΩ, hx_inf, hw, hw_lim⟩
    exact ⟨x, w, hxΩ, hx_inf,
      fun k ↦ innerFrechetNormalCone_subset_innerLimitingNormalCone Ω _ (hw k), hw_lim⟩
  · rintro ⟨x, w, hxΩ, hx_inf, hw, hw_lim⟩
    have hex : ∀ k : ℕ, ∃ y ∈ Ω, ‖y - x k‖ < 1 ∧
        ∃ η ∈ innerFrechetNormalCone Ω y, dist η (w k) < (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨u, η, huΩ, hu_lim, hη_lim, hη⟩ :=
        mem_innerLimitingNormalCone_iff_exists_seq.1 (hw k)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hu_lim |>.eventually (Iio_mem_nhds zero_lt_one))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hη_lim |>.eventually (Iio_mem_nhds (inv_nat_pos k)))
      let m : ℕ := max N₁ N₂
      refine ⟨u m, huΩ m, ?_, η m, hη m, hN₂ m (le_max_right _ _)⟩
      simpa [dist_eq_norm] using hN₁ m (le_max_left _ _)
    choose y hyΩ hyx η hη hηw using hex
    exact ⟨y, η, hyΩ, tendsto_norm_atTop_of_dist_lt_one hx_inf hyx, hη,
      tendsto_of_dist_lt_one_div hηw hw_lim⟩

/-- **Normal cone intersection rule at infinity** in finite dimensions: if `Ω₁, Ω₂ : Set H` are
locally closed and satisfy `normalConeAtInfinity Ω₁ ∩ (-normalConeAtInfinity Ω₂) ⊆ {0}`, then
`normalConeAtInfinity (Ω₁ ∩ Ω₂) ⊆ normalConeAtInfinity Ω₁ + normalConeAtInfinity Ω₂`. -/
theorem normalConeAtInfinity_inter_subset [FiniteDimensional ℝ H]
    {Ω₁ Ω₂ : Set H}
    (hΩ₁ : ∀ x ∈ Ω₁, ∃ r > (0 : ℝ), IsClosed (Ω₁ ∩ Metric.closedBall x r))
    (hΩ₂ : ∀ x ∈ Ω₂, ∃ r > (0 : ℝ), IsClosed (Ω₂ ∩ Metric.closedBall x r))
    (hcq : normalConeAtInfinity Ω₁ ∩ (-normalConeAtInfinity Ω₂) ⊆ {0}) :
    normalConeAtInfinity (Ω₁ ∩ Ω₂) ⊆ normalConeAtInfinity Ω₁ + normalConeAtInfinity Ω₂ := by
  have hloc_cq : ∃ R > (0 : ℝ), ∀ x ∈ Ω₁ ∩ Ω₂, R < ‖x‖ →
      innerLimitingNormalCone Ω₁ x ∩ (-innerLimitingNormalCone Ω₂ x) ⊆ {0} := by
    by_contra hno
    push Not at hno
    have hex : ∀ k : ℕ, ∃ z ∈ Ω₁ ∩ Ω₂, (k : ℝ) + 1 < ‖z‖ ∧
        ∃ u ∈ innerLimitingNormalCone Ω₁ z ∩ (-innerLimitingNormalCone Ω₂ z), u ≠ 0 := by
      intro k
      obtain ⟨z, hz, hznorm, hnot_sub⟩ := hno ((k : ℝ) + 1) (by positivity)
      rw [Set.not_subset] at hnot_sub
      obtain ⟨u, hu, hu0⟩ := hnot_sub
      simp only [mem_singleton_iff] at hu0
      exact ⟨z, hz, hznorm, u, hu, hu0⟩
    choose z hz hznorm u hu hu0 using hex
    let e : ℕ → H := fun k ↦ ‖u k‖⁻¹ • u k
    have he_sphere : ∀ k : ℕ, e k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hu0 k))]
    obtain ⟨e₀, he₀_sphere, φ, hφ_mono, he_lim⟩ :=
      (isCompact_sphere (0 : H) 1).tendsto_subseq he_sphere
    have he₀_mem₁ : e₀ ∈ normalConeAtInfinity Ω₁ :=
      (mem_normalConeAtInfinity_iff_exists_innerLimitingNormalCone hΩ₁).2
        ⟨z ∘ φ, e ∘ φ, fun k ↦ (hz (φ k)).1,
          (tendsto_norm_atTop_of_ge fun k ↦ (hznorm k).le).comp hφ_mono.tendsto_atTop,
          fun k ↦ smul_mem_innerLimitingNormalCone (by positivity) (hu (φ k)).1, he_lim⟩
    have he₀_mem₂ : -e₀ ∈ normalConeAtInfinity Ω₂ :=
      (mem_normalConeAtInfinity_iff_exists_innerLimitingNormalCone hΩ₂).2
        ⟨z ∘ φ, fun k ↦ -(e (φ k)), fun k ↦ (hz (φ k)).2,
          (tendsto_norm_atTop_of_ge fun k ↦ (hznorm k).le).comp hφ_mono.tendsto_atTop,
          fun k ↦ by
            have hneg : -u (φ k) ∈ innerLimitingNormalCone Ω₂ (z (φ k)) := (hu (φ k)).2
            simpa [e, smul_neg] using smul_mem_innerLimitingNormalCone (by positivity) hneg,
          he_lim.neg⟩
    have he₀_zero : e₀ = 0 := hcq ⟨he₀_mem₁, by simpa using he₀_mem₂⟩
    rw [mem_sphere_zero_iff_norm, he₀_zero, norm_zero] at he₀_sphere
    norm_num at he₀_sphere
  obtain ⟨R, _, hR⟩ := hloc_cq
  intro v ⟨x, w, hx, hx_inf, hw, hw_lim⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf (R + 1))
  have hsplit : ∀ k : ℕ, ∃ a b : H,
      (N₀ ≤ k → a ∈ innerLimitingNormalCone Ω₁ (x k) ∧
        b ∈ innerLimitingNormalCone Ω₂ (x k) ∧ a + b = w k) := by
    intro k
    by_cases hk : N₀ ≤ k
    · have hmem : w k ∈ innerLimitingNormalCone Ω₁ (x k) + innerLimitingNormalCone Ω₂ (x k) :=
        innerLimitingNormalCone_inter_subset (hΩ₁ _ (hx k).1) (hΩ₂ _ (hx k).2)
          (hR _ (hx k) (lt_of_lt_of_le (lt_add_one R) (hN₀ k hk)))
          (innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ (hw k))
      obtain ⟨a, ha, b, hb, hab⟩ := hmem
      exact ⟨a, b, fun _ ↦ ⟨ha, hb, hab⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hk⟩
  choose a b hab using hsplit
  by_cases ha_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, ∃ k ≥ N, ‖a k‖ ≤ M
  · obtain ⟨M, hM_nn, hM⟩ := ha_bdd
    have hex_sub : ∀ n : ℕ, ∃ k ≥ N₀ + n, ‖a k‖ ≤ M := fun n ↦ hM (N₀ + n)
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex_sub 0))
      fun n prev ↦ Classical.choose (hex_sub (prev + 1))
    have hψ_ge : ∀ n : ℕ, N₀ ≤ ψ n := by
      intro n
      induction n with
      | zero => exact le_trans (Nat.le_add_right N₀ 0) (Classical.choose_spec (hex_sub 0)).1
      | succ n _ =>
          exact le_trans (Nat.le_add_right N₀ _) (Classical.choose_spec (hex_sub (ψ n + 1))).1
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦ by
      have hspec : N₀ + (ψ n + 1) ≤ Classical.choose (hex_sub (ψ n + 1)) :=
        (Classical.choose_spec (hex_sub (ψ n + 1))).1
      change ψ n < Classical.choose (hex_sub (ψ n + 1))
      omega
    have ha_ball : ∀ n : ℕ, a (ψ n) ∈ Metric.closedBall (0 : H) M := fun n ↦ by
      rw [mem_closedBall_zero_iff]
      induction n with
      | zero => exact (Classical.choose_spec (hex_sub 0)).2
      | succ n _ => exact (Classical.choose_spec (hex_sub (ψ n + 1))).2
    obtain ⟨a₀, _, φ, hφ_mono, ha_lim⟩ :=
      (isCompact_closedBall (0 : H) M).tendsto_subseq ha_ball
    let ρ : ℕ → ℕ := ψ ∘ φ
    have hρ_mono : StrictMono ρ := hψ_mono.comp hφ_mono
    have hρ_ge : ∀ n : ℕ, N₀ ≤ ρ n := fun n ↦ hψ_ge (φ n)
    have hb_lim : Tendsto (b ∘ ρ) atTop (𝓝 (v - a₀)) := by
      have heq : (b ∘ ρ) = fun n ↦ w (ρ n) - a (ρ n) := funext fun n ↦
        eq_sub_of_add_eq' (hab (ρ n) (hρ_ge n)).2.2
      rw [heq]
      exact (hw_lim.comp hρ_mono.tendsto_atTop).sub ha_lim
    refine ⟨a₀, ?_, v - a₀, ?_, add_sub_cancel a₀ v⟩
    · exact (mem_normalConeAtInfinity_iff_exists_innerLimitingNormalCone hΩ₁).2
        ⟨x ∘ ρ, a ∘ ρ, fun n ↦ (hx (ρ n)).1, hx_inf.comp hρ_mono.tendsto_atTop,
          fun n ↦ (hab (ρ n) (hρ_ge n)).1, ha_lim⟩
    · exact (mem_normalConeAtInfinity_iff_exists_innerLimitingNormalCone hΩ₂).2
        ⟨x ∘ ρ, b ∘ ρ, fun n ↦ (hx (ρ n)).2, hx_inf.comp hρ_mono.tendsto_atTop,
          fun n ↦ (hab (ρ n) (hρ_ge n)).2.1, hb_lim⟩
  · push Not at ha_bdd
    have ha_inf : Tendsto (fun k ↦ ‖a k‖) atTop atTop := by
      refine tendsto_atTop.2 fun B ↦ ?_
      obtain ⟨N, hN⟩ := ha_bdd (max B 0) (le_max_right _ _)
      exact eventually_atTop.2 ⟨N, fun k hk ↦ le_trans (le_max_left B 0) (hN k hk).le⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (tendsto_atTop.1 ha_inf 1)
    let N₂ : ℕ := max N₀ N₁
    let e : ℕ → H := fun k ↦ ‖a (N₂ + k)‖⁻¹ • a (N₂ + k)
    have ha_pos : ∀ k : ℕ, 0 < ‖a (N₂ + k)‖ := fun k ↦
      lt_of_lt_of_le zero_lt_one (hN₁ (N₂ + k) (le_trans (le_max_right _ _) (Nat.le_add_right _ _)))
    have he_sphere : ∀ k : ℕ, e k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (ha_pos k).ne']
    obtain ⟨e₀, he₀_sphere, φ, hφ_mono, he_lim⟩ :=
      (isCompact_sphere (0 : H) 1).tendsto_subseq he_sphere
    let ρ : ℕ → ℕ := fun k ↦ N₂ + φ k
    have hρ_mono : StrictMono ρ := fun i j hij ↦ Nat.add_lt_add_left (hφ_mono hij) N₂
    have hρ_ge : ∀ k : ℕ, N₀ ≤ ρ k := fun k ↦
      le_trans (le_max_left _ _) (Nat.le_add_right _ _)
    have hb_scale_lim : Tendsto (fun k ↦ ‖a (ρ k)‖⁻¹ • b (ρ k)) atTop (𝓝 (-e₀)) := by
      have hdiff : Tendsto (fun k ↦ ‖a (ρ k)‖⁻¹ • w (ρ k)) atTop (𝓝 0) := by
        have hinv0 : Tendsto (fun k ↦ ‖a (ρ k)‖⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (ha_inf.comp hρ_mono.tendsto_atTop)
        simpa using hinv0.smul (hw_lim.comp hρ_mono.tendsto_atTop)
      have heq : (fun k ↦ ‖a (ρ k)‖⁻¹ • b (ρ k)) =
          fun k ↦ ‖a (ρ k)‖⁻¹ • w (ρ k) - e (φ k) := by
        ext k
        have hsum : a (ρ k) + b (ρ k) = w (ρ k) := (hab (ρ k) (hρ_ge k)).2.2
        calc ‖a (ρ k)‖⁻¹ • b (ρ k)
            = ‖a (ρ k)‖⁻¹ • (w (ρ k) - a (ρ k)) := by rw [← hsum, add_sub_cancel_left]
          _ = ‖a (ρ k)‖⁻¹ • w (ρ k) - e (φ k) := by simp [e, ρ, smul_sub]
      rw [heq]
      simpa using hdiff.sub he_lim
    have he₀_mem₁ : e₀ ∈ normalConeAtInfinity Ω₁ :=
      (mem_normalConeAtInfinity_iff_exists_innerLimitingNormalCone hΩ₁).2
        ⟨x ∘ ρ, e ∘ φ, fun k ↦ (hx (ρ k)).1, hx_inf.comp hρ_mono.tendsto_atTop,
          fun k ↦ smul_mem_innerLimitingNormalCone (inv_nonneg.2 (ha_pos (φ k)).le)
            (hab (ρ k) (hρ_ge k)).1, he_lim⟩
    have he₀_mem₂ : -e₀ ∈ normalConeAtInfinity Ω₂ :=
      (mem_normalConeAtInfinity_iff_exists_innerLimitingNormalCone hΩ₂).2
        ⟨x ∘ ρ, fun k ↦ ‖a (ρ k)‖⁻¹ • b (ρ k), fun k ↦ (hx (ρ k)).2,
          hx_inf.comp hρ_mono.tendsto_atTop,
          fun k ↦ smul_mem_innerLimitingNormalCone (inv_nonneg.2 (ha_pos (φ k)).le)
            (hab (ρ k) (hρ_ge k)).2.1, hb_scale_lim⟩
    have he₀_zero : e₀ = 0 := hcq ⟨he₀_mem₁, by simpa using he₀_mem₂⟩
    rw [mem_sphere_zero_iff_norm, he₀_zero, norm_zero] at he₀_sphere
    norm_num at he₀_sphere

end NormalConeAtInfinity

/-! ### Limiting and Singular Subdifferentials at Infinity -/

section SubdiffAtInfinity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **epigraphical normal set at infinity** `𝓝(f)` of `f : H → EReal`, consisting of limits
`(u, s) ∈ H × ℝ` of limiting normals to `epigraph f` at `(x k, (f (x k)).toReal)` as
`‖x k‖ → +∞`. -/
def epigraphNormalSetAtInfinity (f : H → EReal) : Set (H × ℝ) :=
  {p | ∃ (x : ℕ → H) (w : ℕ → WithLp 2 (H × ℝ)),
    (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≠ ⊤) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
    (∀ k, w k ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f)
      (WithLp.toLp 2 (x k, (f (x k)).toReal))) ∧
    Tendsto (fun k ↦ (w k).fst) atTop (𝓝 p.1) ∧
    Tendsto (fun k ↦ (w k).snd) atTop (𝓝 p.2)}

/-- Definitional unfolding of `VariationalAnalysis.epigraphNormalSetAtInfinity`. -/
theorem epigraphNormalSetAtInfinity_def (f : H → EReal) :
    epigraphNormalSetAtInfinity f =
      {p | ∃ (x : ℕ → H) (w : ℕ → WithLp 2 (H × ℝ)),
        (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≠ ⊤) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
        (∀ k, w k ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f)
          (WithLp.toLp 2 (x k, (f (x k)).toReal))) ∧
        Tendsto (fun k ↦ (w k).fst) atTop (𝓝 p.1) ∧
        Tendsto (fun k ↦ (w k).snd) atTop (𝓝 p.2)} :=
  rfl

/-- Membership characterization for `VariationalAnalysis.epigraphNormalSetAtInfinity`. -/
theorem mem_epigraphNormalSetAtInfinity_iff {f : H → EReal} {p : H × ℝ} :
    p ∈ epigraphNormalSetAtInfinity f ↔
      ∃ (x : ℕ → H) (w : ℕ → WithLp 2 (H × ℝ)),
        (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≠ ⊤) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
        (∀ k, w k ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f)
          (WithLp.toLp 2 (x k, (f (x k)).toReal))) ∧
        Tendsto (fun k ↦ (w k).fst) atTop (𝓝 p.1) ∧
        Tendsto (fun k ↦ (w k).snd) atTop (𝓝 p.2) :=
  Iff.rfl

/-- The **limiting/Mordukhovich subdifferential of `f : H → EReal` at infinity** `∂f(∞)`, defined
as `{u ∈ H | (u, -1) ∈ epigraphNormalSetAtInfinity f}`. -/
def limitingSubdiffAtInfinity (f : H → EReal) : Set H :=
  {u | (u, (-1 : ℝ)) ∈ epigraphNormalSetAtInfinity f}

/-- Definitional unfolding of `VariationalAnalysis.limitingSubdiffAtInfinity`. -/
theorem limitingSubdiffAtInfinity_def (f : H → EReal) :
    limitingSubdiffAtInfinity f = {u | (u, (-1 : ℝ)) ∈ epigraphNormalSetAtInfinity f} :=
  rfl

/-- Membership characterization for `VariationalAnalysis.limitingSubdiffAtInfinity`. -/
theorem mem_limitingSubdiffAtInfinity_iff {f : H → EReal} {u : H} :
    u ∈ limitingSubdiffAtInfinity f ↔ (u, (-1 : ℝ)) ∈ epigraphNormalSetAtInfinity f :=
  Iff.rfl

/-- The **singular/horizon subdifferential of `f : H → EReal` at infinity** `∂^∞ f(∞)`, defined
as `{u ∈ H | (u, 0) ∈ epigraphNormalSetAtInfinity f}`. -/
def horizonSubdiffAtInfinity (f : H → EReal) : Set H :=
  {u | (u, (0 : ℝ)) ∈ epigraphNormalSetAtInfinity f}

/-- Definitional unfolding of `VariationalAnalysis.horizonSubdiffAtInfinity`. -/
theorem horizonSubdiffAtInfinity_def (f : H → EReal) :
    horizonSubdiffAtInfinity f = {u | (u, (0 : ℝ)) ∈ epigraphNormalSetAtInfinity f} :=
  rfl

/-- Membership characterization for `VariationalAnalysis.horizonSubdiffAtInfinity`. -/
theorem mem_horizonSubdiffAtInfinity_iff {f : H → EReal} {u : H} :
    u ∈ horizonSubdiffAtInfinity f ↔ (u, (0 : ℝ)) ∈ epigraphNormalSetAtInfinity f :=
  Iff.rfl

/-- Positive scalar invariance of `VariationalAnalysis.horizonSubdiffAtInfinity`. -/
theorem smul_mem_horizonSubdiffAtInfinity {f : H → EReal} {u : H} {c : ℝ}
    (hc : 0 ≤ c) (hu : u ∈ horizonSubdiffAtInfinity f) :
    c • u ∈ horizonSubdiffAtInfinity f := by
  obtain ⟨x, w, hfin, hx_inf, hw, hw1, hw2⟩ := hu
  exact ⟨x, fun k ↦ c • w k, hfin, hx_inf,
    fun k ↦ smul_mem_innerLimitingNormalCone hc (hw k),
    (tendsto_const_nhds (x := c)).smul hw1, by simpa using (tendsto_const_nhds (x := c)).mul hw2⟩

private lemma ne_bot_ne_top_of_mem_innerLimitingSubdiff {f : H → EReal} {x g : H}
    (hg : g ∈ innerLimitingSubdiff f x) : f x ≠ ⊥ ∧ f x ≠ ⊤ := by
  rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff] at hg
  exact ⟨hg.1, hg.2.1⟩

/-- **Limiting subdifferential at infinity via `innerLimitingSubdiff`**:
`u ∈ limitingSubdiffAtInfinity f` iff `u` is a limit of `d k ∈ innerLimitingSubdiff f (x k)`
along a sequence with `‖x k‖ → +∞`. -/
theorem mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff
    {f : H → EReal} {u : H} :
    u ∈ limitingSubdiffAtInfinity f ↔
      ∃ (x d : ℕ → H), (∀ k, d k ∈ innerLimitingSubdiff f (x k)) ∧
        Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto d atTop (𝓝 u) := by
  constructor
  · rintro ⟨x, w, hfin, hx_inf, hw, hw1, hw2⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hw2.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
    let ρ : ℕ → ℕ := fun k ↦ N + k
    have hρ_mono : StrictMono ρ := fun i j hij ↦ Nat.add_lt_add_left hij N
    have ht_pos : ∀ k : ℕ, 0 < -(w (ρ k)).snd := fun k ↦ neg_pos.2 (hN (ρ k) (Nat.le_add_right _ _))
    let d : ℕ → H := fun k ↦ (-(w (ρ k)).snd)⁻¹ • (w (ρ k)).fst
    refine ⟨x ∘ ρ, d, fun k ↦ ?_, hx_inf.comp hρ_mono.tendsto_atTop, ?_⟩
    · refine (mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
        (EReal.coe_toReal (hfin (ρ k)).2 (hfin (ρ k)).1).symm).2 ?_
      have hscale := smul_mem_innerLimitingNormalCone (inv_nonneg.2 (ht_pos k).le) (hw (ρ k))
      have heq : (-(w (ρ k)).snd)⁻¹ • w (ρ k) = WithLp.toLp 2 (d k, (-1 : ℝ)) :=
        congrArg (WithLp.toLp 2) (Prod.ext rfl (by
          change (-(w (ρ k)).snd)⁻¹ * (w (ρ k)).snd = -1
          rw [inv_neg, neg_mul, inv_mul_cancel₀ (neg_ne_zero.1 (ht_pos k).ne')]))
      rwa [heq] at hscale
    · have ht_lim : Tendsto (fun k ↦ (-(w (ρ k)).snd)⁻¹) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k ↦ -(w (ρ k)).snd) atTop (𝓝 1) := by
          simpa using (hw2.comp hρ_mono.tendsto_atTop).neg
        simpa using h1.inv₀ one_ne_zero
      simpa [d] using ht_lim.smul (hw1.comp hρ_mono.tendsto_atTop)
  · rintro ⟨x, d, hd, hx_inf, hd_lim⟩
    have hfin : ∀ k : ℕ, f (x k) ≠ ⊥ ∧ f (x k) ≠ ⊤ := fun k ↦
      ne_bot_ne_top_of_mem_innerLimitingSubdiff (hd k)
    refine ⟨x, fun k ↦ WithLp.toLp 2 (d k, (-1 : ℝ)), hfin, hx_inf, fun k ↦ ?_, hd_lim,
      tendsto_const_nhds⟩
    exact (mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
      (EReal.coe_toReal (hfin k).2 (hfin k).1).symm).1 (hd k)

/-- In a complete inner product space, `limitingSubdiffAtInfinity f` coincides with the outer
limit of Fréchet subgradients `innerFrechetSubdiff f (x k)` along `‖x k‖ → +∞`. -/
theorem mem_limitingSubdiffAtInfinity_iff_exists_innerFrechetSubdiff [CompleteSpace H]
    {f : H → EReal} {u : H} :
    u ∈ limitingSubdiffAtInfinity f ↔
      ∃ (x d : ℕ → H), (∀ k, d k ∈ innerFrechetSubdiff f (x k)) ∧
        Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto d atTop (𝓝 u) := by
  rw [mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff]
  constructor
  · rintro ⟨x, d, hd, hx_inf, hd_lim⟩
    have hex : ∀ k : ℕ, ∃ y : H, ‖y - x k‖ < 1 ∧
        ∃ g ∈ innerFrechetSubdiff f y, dist g (d k) < (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨_, _, z, g, hg, hz_lim, _, hg_lim⟩ :=
        mem_innerLimitingSubdiff_iff_exists_seq.1 (hd k)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hz_lim |>.eventually (Iio_mem_nhds zero_lt_one))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hg_lim |>.eventually (Iio_mem_nhds (inv_nat_pos k)))
      let m : ℕ := max N₁ N₂
      refine ⟨z m, ?_, g m, hg m, hN₂ m (le_max_right _ _)⟩
      simpa [dist_eq_norm] using hN₁ m (le_max_left _ _)
    choose y hyx g hg hgd using hex
    exact ⟨y, g, hg, tendsto_norm_atTop_of_dist_lt_one hx_inf hyx,
      tendsto_of_dist_lt_one_div hgd hd_lim⟩
  · rintro ⟨x, d, hd, hx_inf, hd_lim⟩
    exact ⟨x, d, fun k ↦ innerFrechetSubdiff_subset_innerLimitingSubdiff f _ (hd k), hx_inf, hd_lim⟩

/-- The limiting subdifferential at infinity `limitingSubdiffAtInfinity f` is norm-closed. -/
theorem isClosed_limitingSubdiffAtInfinity (f : H → EReal) :
    IsClosed (limitingSubdiffAtInfinity f) := by
  refine closure_subset_iff_isClosed.1 fun u hu ↦ ?_
  rw [Metric.mem_closure_iff] at hu
  have hex : ∀ k : ℕ, ∃ y : H, (k : ℝ) + 1 ≤ ‖y‖ ∧
      ∃ g ∈ innerLimitingSubdiff f y, dist g u < (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    have hpos : (0 : ℝ) < (1 : ℝ) / (2 * ((k : ℝ) + 1)) := by positivity
    obtain ⟨v, hv, hvu⟩ := hu _ hpos
    obtain ⟨x, d, hd, hx_inf, hd_lim⟩ :=
      mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff.1 hv
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf ((k : ℝ) + 1))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (tendsto_iff_dist_tendsto_zero.1 hd_lim |>.eventually (Iio_mem_nhds hpos))
    let m : ℕ := max N₁ N₂
    refine ⟨x m, hN₁ m (le_max_left _ _), d m, hd m, ?_⟩
    calc dist (d m) u ≤ dist (d m) v + dist v u := dist_triangle _ _ _
      _ < (1 : ℝ) / (2 * ((k : ℝ) + 1)) + (1 : ℝ) / (2 * ((k : ℝ) + 1)) :=
          add_lt_add (hN₂ m (le_max_right _ _)) (dist_comm v u ▸ hvu)
      _ = (1 : ℝ) / ((k : ℝ) + 1) := by field_simp; ring
  choose y hynorm g hg hgu using hex
  exact mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff.2
    ⟨y, g, hg, tendsto_norm_atTop_of_ge hynorm, tendsto_of_dist_lt_one_div hgu tendsto_const_nhds⟩

/-- If `limitingSubdiffAtInfinity f` is nonempty, then `0 ∈ horizonSubdiffAtInfinity f`. -/
theorem zero_mem_horizonSubdiffAtInfinity_of_nonempty_limitingSubdiffAtInfinity
    {f : H → EReal} (hne : (limitingSubdiffAtInfinity f).Nonempty) :
    (0 : H) ∈ horizonSubdiffAtInfinity f := by
  obtain ⟨u, x, w, hfin, hx_inf, hw, hw1, hw2⟩ := hne
  let r : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  refine ⟨x, fun k ↦ r k • w k, hfin, hx_inf,
    fun k ↦ smul_mem_innerLimitingNormalCone (inv_nat_pos k).le (hw k), ?_, ?_⟩
  · have h1 : Tendsto (fun k ↦ r k • (w k).fst) atTop (𝓝 ((0 : ℝ) • u)) :=
      tendsto_inv_nat.smul hw1
    simpa using h1
  · have h2 : Tendsto (fun k ↦ r k * (w k).snd) atTop (𝓝 ((0 : ℝ) * (-1))) :=
      tendsto_inv_nat.mul hw2
    simpa using h2

/-- **Singular subdifferential at infinity via scaled limiting subgradients**:
in finite dimensions, for a lower semicontinuous function `f : H → EReal` with `f z ≠ ⊥`,
`u ∈ horizonSubdiffAtInfinity f` if and only if `u = lim_{k → ∞} r_k d_k` with `r_k > 0`,
`r_k → 0`, `d_k ∈ innerLimitingSubdiff f (x k)`, and `‖x k‖ → +∞`. -/
theorem mem_horizonSubdiffAtInfinity_iff_exists_innerLimitingSubdiff [FiniteDimensional ℝ H]
    {f : H → EReal} (hf : LowerSemicontinuous f) (hbot : ∀ z, f z ≠ ⊥) {u : H} :
    u ∈ horizonSubdiffAtInfinity f ↔
      ∃ (x d : ℕ → H) (r : ℕ → ℝ),
        (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
        (∀ k, d k ∈ innerLimitingSubdiff f (x k)) ∧
        Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
        Tendsto (fun k ↦ r k • d k) atTop (𝓝 u) := by
  constructor
  · rintro ⟨x, w, hfin, hx_inf, hw, hw1, hw2⟩
    have hex : ∀ k : ℕ, ∃ (y g : H) (t : ℝ),
        0 < t ∧ t < (1 : ℝ) / ((k : ℝ) + 1) + |(w k).snd| ∧
        g ∈ innerLimitingSubdiff f y ∧
        ‖y - x k‖ < 1 ∧
        dist (t • g) (w k).fst < (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨p, η, hp_epi, hp_lim, hη_lim, hη⟩ :=
        mem_innerLimitingNormalCone_iff_exists_seq.1 (hw k)
      have hpos : (0 : ℝ) < (1 : ℝ) / (2 * ((k : ℝ) + 1)) := by positivity
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hp_lim |>.eventually (Iio_mem_nhds zero_lt_one))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hη_lim |>.eventually (Iio_mem_nhds hpos))
      let m : ℕ := max N₁ N₂
      let q : WithLp 2 (H × ℝ) := p m
      let ζ : WithLp 2 (H × ℝ) := η m
      have hq_epi : f q.fst ≤ (q.snd : EReal) := hp_epi m
      have hζ_fre : ζ ∈ innerFrechetNormalCone (WithLp.ofLp ⁻¹' epigraph f) q := hη m
      have hq_dist : ‖q.fst - x k‖ < 1 := by
        have h1 : dist q (WithLp.toLp 2 (x k, (f (x k)).toReal)) < 1 := hN₁ m (le_max_left _ _)
        rw [dist_eq_norm] at h1
        have hfst : ‖(q - WithLp.toLp 2 (x k, (f (x k)).toReal)).fst‖ ≤
            ‖q - WithLp.toLp 2 (x k, (f (x k)).toReal)‖ := by
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          rw [WithLp.prod_norm_sq_eq_of_L2]
          linarith [sq_nonneg ‖(q - WithLp.toLp 2 (x k, (f (x k)).toReal)).snd‖]
        exact lt_of_le_of_lt hfst h1
      have hζ_dist : dist ζ (w k) < (1 : ℝ) / (2 * ((k : ℝ) + 1)) := hN₂ m (le_max_right _ _)
      have hζ_fst_dist : dist ζ.fst (w k).fst < (1 : ℝ) / (2 * ((k : ℝ) + 1)) := by
        rw [dist_eq_norm] at hζ_dist ⊢
        refine lt_of_le_of_lt ?_ hζ_dist
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(ζ - w k).fst‖ ^ 2 ≤ ‖(ζ - w k).fst‖ ^ 2 + ‖(ζ - w k).snd‖ ^ 2
        linarith [sq_nonneg ‖(ζ - w k).snd‖]
      have hζ_snd_le : ζ.snd ≤ 0 := by
        obtain ⟨_, hball⟩ := mem_innerFrechetNormalCone_iff_exists_pos.1 hζ_fre
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ, hδ_ball⟩ := hball ε hε
        let s : ℝ := δ / 2
        have hs : 0 < s := half_pos hδ
        let q' : WithLp 2 (H × ℝ) := WithLp.toLp 2 (q.fst, q.snd + s)
        have hq'_epi : q' ∈ WithLp.ofLp ⁻¹' epigraph f := by
          change f q.fst ≤ ((q.snd + s : ℝ) : EReal)
          exact hq_epi.trans (EReal.coe_le_coe_iff.2 (by linarith))
        have hq'_norm : ‖q' - q‖ = s := by
          have heq : q' - q = WithLp.toLp 2 ((0 : H), s) :=
            congrArg (WithLp.toLp 2) (Prod.ext (sub_self _) (add_sub_cancel_left _ _))
          rw [heq]
          refine (sq_eq_sq₀ (norm_nonneg _) hs.le).1 ?_
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp [Real.norm_of_nonneg hs.le]
        have hineq := hδ_ball q' hq'_epi (hq'_norm.symm ▸ half_lt_self hδ)
        have hinner : ⟪ζ, q' - q⟫_ℝ = ζ.snd * s := by
          rw [WithLp.prod_inner_apply]
          simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, RCLike.inner_apply, conj_trivial]
          change ⟪ζ.fst, q.fst - q.fst⟫_ℝ + (q.snd + s - q.snd) * ζ.snd = ζ.snd * s
          simp [mul_comm]
        rw [hinner, hq'_norm] at hineq
        have hmul : s * ζ.snd ≤ s * ε := by linarith
        linarith [(mul_le_mul_iff_right₀ hs).1 hmul]
      by_cases hζ_neg : ζ.snd < 0
      · have hq_eq : f q.fst = (q.snd : EReal) := by
          refine le_antisymm hq_epi ?_
          by_contra hlt
          push Not at hlt
          have hbot_q : f q.fst ≠ ⊥ := hbot q.fst
          have htop_q : f q.fst ≠ ⊤ := fun htop ↦ by
            rw [htop] at hq_epi; exact not_lt_of_ge hq_epi (EReal.coe_lt_top _)
          have hreal_lt : (f q.fst).toReal < q.snd := by
            rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop_q hbot_q]
            exact hlt
          obtain ⟨_, hball⟩ := mem_innerFrechetNormalCone_iff_exists_pos.1 hζ_fre
          obtain ⟨δ, hδ, hδ_ball⟩ := hball ((-ζ.snd) / 2) (by linarith)
          let s : ℝ := min (q.snd - (f q.fst).toReal) (δ / 2)
          have hs : 0 < s := lt_min (by linarith) (half_pos hδ)
          let q' : WithLp 2 (H × ℝ) := WithLp.toLp 2 (q.fst, q.snd - s)
          have hq'_epi : q' ∈ WithLp.ofLp ⁻¹' epigraph f := by
            change f q.fst ≤ ((q.snd - s : ℝ) : EReal)
            rw [← EReal.coe_toReal htop_q hbot_q, EReal.coe_le_coe_iff]
            linarith [min_le_left (q.snd - (f q.fst).toReal) (δ / 2)]
          have hq'_norm : ‖q' - q‖ = s := by
            have heq : q' - q = WithLp.toLp 2 ((0 : H), -s) :=
              congrArg (WithLp.toLp 2) (Prod.ext (sub_self _) (sub_sub_cancel_left _ _))
            rw [heq]
            refine (sq_eq_sq₀ (norm_nonneg _) hs.le).1 ?_
            rw [WithLp.prod_norm_sq_eq_of_L2]
            simp [Real.norm_of_nonneg hs.le]
          have hineq := hδ_ball q' hq'_epi
            (hq'_norm.symm ▸ lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
          have hinner : ⟪ζ, q' - q⟫_ℝ = (-ζ.snd) * s := by
            rw [WithLp.prod_inner_apply]
            simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, RCLike.inner_apply,
              conj_trivial]
            change ⟪ζ.fst, q.fst - q.fst⟫_ℝ + (q.snd - s - q.snd) * ζ.snd = (-ζ.snd) * s
            simp; ring
          rw [hinner, hq'_norm] at hineq
          have hmul : s * (-ζ.snd) ≤ s * ((-ζ.snd) / 2) := by linarith
          linarith [(mul_le_mul_iff_right₀ hs).1 hmul]
        let g : H := (-ζ.snd)⁻¹ • ζ.fst
        have hg_fre : g ∈ innerFrechetSubdiff f q.fst := by
          rw [mem_innerFrechetSubdiff_iff_exists_pos]
          refine ⟨by rw [hq_eq]; exact EReal.coe_ne_bot _, by rw [hq_eq]; exact EReal.coe_ne_top _,
            fun ε hε ↦ ?_⟩
          have hbot_q : f q.fst ≠ ⊥ := by rw [hq_eq]; exact EReal.coe_ne_bot _
          have htop_q : f q.fst ≠ ⊤ := by rw [hq_eq]; exact EReal.coe_ne_top _
          have htoReal : (f q.fst).toReal = q.snd := by
            rw [← EReal.coe_eq_coe_iff, EReal.coe_toReal htop_q hbot_q, hq_eq]
          rw [htoReal]
          have hη_pos : 0 < (-ζ.snd) * ε / (2 * (‖g‖ + ε + 1)) :=
            div_pos (mul_pos (neg_pos.2 hζ_neg) hε) (by positivity)
          obtain ⟨_, hball⟩ := mem_innerFrechetNormalCone_iff_exists_pos.1 hζ_fre
          obtain ⟨δ, hδ, hδ_ball⟩ := hball ((-ζ.snd) * ε / (2 * (‖g‖ + ε + 1))) hη_pos
          refine ⟨min (δ / 2) (δ / (2 * (‖g‖ + ε + 1))),
            lt_min (half_pos hδ) (div_pos hδ (by positivity)), fun y hy ↦ ?_⟩
          by_contra hnot_le
          push Not at hnot_le
          let r : ℝ := q.snd + ⟪g, y - q.fst⟫_ℝ - ε * ‖y - q.fst‖
          have hy_ne : y ≠ q.fst := fun hy_eq ↦ by
            subst hy_eq
            simp only [sub_self, inner_zero_right, norm_zero, mul_zero, add_zero, sub_zero]
              at hnot_le
            rw [hq_eq] at hnot_le
            exact lt_irrefl _ hnot_le
          have hy_pos : 0 < ‖y - q.fst‖ := norm_pos_iff.2 (sub_ne_zero.2 hy_ne)
          let p' : WithLp 2 (H × ℝ) := WithLp.toLp 2 (y, r)
          have hp'_epi : p' ∈ WithLp.ofLp ⁻¹' epigraph f := le_of_lt hnot_le
          have hr_bound : |r - q.snd| ≤ (‖g‖ + ε) * ‖y - q.fst‖ := by
            have h1 : r - q.snd = ⟪g, y - q.fst⟫_ℝ - ε * ‖y - q.fst‖ := by dsimp [r]; ring
            rw [h1]
            calc |⟪g, y - q.fst⟫_ℝ - ε * ‖y - q.fst‖|
                ≤ |⟪g, y - q.fst⟫_ℝ| + |ε * ‖y - q.fst‖| := abs_sub _ _
              _ ≤ ‖g‖ * ‖y - q.fst‖ + ε * ‖y - q.fst‖ := by
                  rw [abs_of_pos (mul_pos hε hy_pos)]
                  exact add_le_add (abs_real_inner_le_norm _ _) le_rfl
              _ = (‖g‖ + ε) * ‖y - q.fst‖ := by ring
          have hp'_dist : ‖p' - q‖ ≤ (‖g‖ + ε + 1) * ‖y - q.fst‖ := by
            have htri : ‖p' - q‖ ≤ ‖y - q.fst‖ + |r - q.snd| := by
              refine le_of_sq_le_sq ?_ (by positivity)
              rw [WithLp.prod_norm_sq_eq_of_L2]
              change ‖y - q.fst‖ ^ 2 + ‖r - q.snd‖ ^ 2 ≤ (‖y - q.fst‖ + |r - q.snd|) ^ 2
              rw [Real.norm_eq_abs, sq_abs]
              have hsq : |r - q.snd| ^ 2 = (r - q.snd) ^ 2 := sq_abs _
              change ‖y - q.fst‖ ^ 2 + (r - q.snd) ^ 2 ≤ (‖y - q.fst‖ + |r - q.snd|) ^ 2
              nlinarith [norm_nonneg (y - q.fst), abs_nonneg (r - q.snd)]
            linarith
          have hp'_lt_δ : ‖p' - q‖ < δ := by
            have hy2 : ‖y - q.fst‖ < δ / (2 * (‖g‖ + ε + 1)) :=
              lt_of_lt_of_le hy (min_le_right _ _)
            have hmul : (‖g‖ + ε + 1) * ‖y - q.fst‖ < δ / 2 := by
              have hpos_c : 0 < ‖g‖ + ε + 1 := by positivity
              calc (‖g‖ + ε + 1) * ‖y - q.fst‖
                  < (‖g‖ + ε + 1) * (δ / (2 * (‖g‖ + ε + 1))) :=
                      mul_lt_mul_of_pos_left hy2 hpos_c
                _ = δ / 2 := by field_simp [hpos_c.ne']
            linarith [half_lt_self hδ]
          have hineq := hδ_ball p' hp'_epi hp'_lt_δ
          have hinner : ⟪ζ, p' - q⟫_ℝ = (-ζ.snd) * ε * ‖y - q.fst‖ := by
            rw [WithLp.prod_inner_apply]
            have hζ_fst : ζ.fst = (-ζ.snd) • g := by
              dsimp [g]
              rw [smul_smul, mul_inv_cancel₀ (by linarith : -ζ.snd ≠ 0), one_smul]
            simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, RCLike.inner_apply,
              conj_trivial]
            change ⟪ζ.fst, y - q.fst⟫_ℝ + (r - q.snd) * ζ.snd = (-ζ.snd) * ε * ‖y - q.fst‖
            rw [hζ_fst, real_inner_smul_left]
            dsimp [r]
            ring
          rw [hinner] at hineq
          have hpos_c : 0 < ‖g‖ + ε + 1 := by positivity
          have hpos_ζ : 0 < -ζ.snd := neg_pos.2 hζ_neg
          have hrhs_le : ((-ζ.snd) * ε / (2 * (‖g‖ + ε + 1))) * ‖p' - q‖ ≤
              ((-ζ.snd) * ε / 2) * ‖y - q.fst‖ := by
            calc ((-ζ.snd) * ε / (2 * (‖g‖ + ε + 1))) * ‖p' - q‖
                ≤ ((-ζ.snd) * ε / (2 * (‖g‖ + ε + 1))) * ((‖g‖ + ε + 1) * ‖y - q.fst‖) :=
                    mul_le_mul_of_nonneg_left hp'_dist (by positivity)
              _ = ((-ζ.snd) * ε / 2) * ‖y - q.fst‖ := by field_simp [hpos_c.ne']
          have hprod_pos : 0 < (-ζ.snd) * ε * ‖y - q.fst‖ := by positivity
          linarith
        refine ⟨q.fst, g, -ζ.snd, neg_pos.2 hζ_neg, ?_,
          innerFrechetSubdiff_subset_innerLimitingSubdiff f _ hg_fre, hq_dist, ?_⟩
        · have hsnd_dist : |-ζ.snd - (-(w k).snd)| < (1 : ℝ) / (2 * ((k : ℝ) + 1)) := by
            have hsub : -ζ.snd - -(w k).snd = -(ζ - w k).snd := by
              change -ζ.snd - -(w k).snd = -(ζ.snd - (w k).snd)
              ring
            rw [hsub, abs_neg]
            rw [dist_eq_norm] at hζ_dist
            refine lt_of_le_of_lt ?_ hζ_dist
            refine le_of_sq_le_sq ?_ (norm_nonneg _)
            rw [WithLp.prod_norm_sq_eq_of_L2]
            change |(ζ - w k).snd| ^ 2 ≤ ‖(ζ - w k).fst‖ ^ 2 + |(ζ - w k).snd| ^ 2
            linarith [sq_nonneg ‖(ζ - w k).fst‖]
          have habs := (abs_lt.1 hsnd_dist).2
          have hwk_le : -(w k).snd ≤ |(w k).snd| := neg_le_abs _
          have hhalf : (1 : ℝ) / (2 * ((k : ℝ) + 1)) < (1 : ℝ) / ((k : ℝ) + 1) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            linarith
          linarith
        · have hsmul : (-ζ.snd) • g = ζ.fst := by
            dsimp [g]
            rw [smul_smul, mul_inv_cancel₀ (by linarith : -ζ.snd ≠ 0), one_smul]
          rw [hsmul]
          exact lt_trans hζ_fst_dist (by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            linarith)
      · have hζ_snd_zero : ζ.snd = 0 := le_antisymm hζ_snd_le (not_lt.1 hζ_neg)
        have hbot_q : f q.fst ≠ ⊥ := hbot q.fst
        have htop_q : f q.fst ≠ ⊤ := fun htop ↦ by
          rw [htop] at hq_epi
          exact not_lt_of_ge hq_epi (EReal.coe_lt_top q.snd)
        have hr_le : (f q.fst).toReal ≤ q.snd := by
          rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop_q hbot_q]
          exact hq_epi
        let q₀ : WithLp 2 (H × ℝ) := WithLp.toLp 2 (q.fst, (f q.fst).toReal)
        have hζ_fre₀ : ζ ∈ innerFrechetNormalCone (WithLp.ofLp ⁻¹' epigraph f) q₀ := by
          rw [mem_innerFrechetNormalCone_iff_exists_pos] at hζ_fre ⊢
          refine ⟨?_, fun ε hε ↦ ?_⟩
          · change f q.fst ≤ ((f q.fst).toReal : EReal)
            rw [EReal.coe_toReal htop_q hbot_q]
          · obtain ⟨δ, hδ, hball⟩ := hζ_fre.2 ε hε
            refine ⟨δ, hδ, fun p' hp' hdist ↦ ?_⟩
            let p'' : WithLp 2 (H × ℝ) :=
              WithLp.toLp 2 (p'.fst, p'.snd + (q.snd - (f q.fst).toReal))
            have hp''_epi : p'' ∈ WithLp.ofLp ⁻¹' epigraph f := by
              change f p'.fst ≤ ((p'.snd + (q.snd - (f q.fst).toReal) : ℝ) : EReal)
              have h1 : f p'.fst ≤ (p'.snd : EReal) := hp'
              exact h1.trans (EReal.coe_le_coe_iff.2 (by linarith))
            have hdiff_eq : p'' - q = p' - q₀ :=
              congrArg (WithLp.toLp 2) (Prod.ext rfl (by
                change p'.snd + (q.snd - (f q.fst).toReal) - q.snd = p'.snd - (f q.fst).toReal
                ring))
            have h1 := hball p'' hp''_epi (by rwa [hdiff_eq])
            rwa [hdiff_eq] at h1
        have hζ_eq : ζ = WithLp.toLp 2 (ζ.fst, (0 : ℝ)) :=
          congrArg (WithLp.toLp 2) (Prod.ext rfl hζ_snd_zero)
        have hhor : ζ.fst ∈ innerHorizonSubdiff f q.fst := by
          refine (mem_innerHorizonSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
            (hf.isLocallyLowerSemicontinuousAt hbot_q htop_q)).2 ?_
          rw [← hζ_eq]
          exact innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ hζ_fre₀
        obtain ⟨_, _, z, d, t, ht_pos, ht_lim, hd_fre, hz_lim, _, htd_lim⟩ :=
          mem_innerHorizonSubdiff_iff_exists_seq.1 hhor
        have hrem_pos : 0 < 1 - ‖q.fst - x k‖ := sub_pos.2 hq_dist
        obtain ⟨N₃, hN₃⟩ := eventually_atTop.1
          (tendsto_iff_dist_tendsto_zero.1 hz_lim |>.eventually (Iio_mem_nhds hrem_pos))
        obtain ⟨N₄, hN₄⟩ := eventually_atTop.1 (ht_lim.eventually (Iio_mem_nhds (inv_nat_pos k)))
        obtain ⟨N₅, hN₅⟩ := eventually_atTop.1
          (tendsto_iff_dist_tendsto_zero.1 htd_lim |>.eventually (Iio_mem_nhds hpos))
        let n : ℕ := max N₃ (max N₄ N₅)
        refine ⟨z n, d n, t n, ht_pos n, ?_,
          innerFrechetSubdiff_subset_innerLimitingSubdiff f _ (hd_fre n), ?_, ?_⟩
        · linarith [hN₄ n (le_trans (le_max_left _ _) (le_max_right _ _)), abs_nonneg (w k).snd]
        · have hz_dist : ‖z n - q.fst‖ < 1 - ‖q.fst - x k‖ := by
            simpa [dist_eq_norm] using hN₃ n (le_max_left _ _)
          have htri : ‖z n - x k‖ ≤ ‖z n - q.fst‖ + ‖q.fst - x k‖ := by
            calc ‖z n - x k‖ = ‖(z n - q.fst) + (q.fst - x k)‖ := by abel_nf
              _ ≤ ‖z n - q.fst‖ + ‖q.fst - x k‖ := norm_add_le _ _
          linarith
        · calc dist (t n • d n) (w k).fst ≤ dist (t n • d n) ζ.fst + dist ζ.fst (w k).fst :=
                dist_triangle _ _ _
            _ < (1 : ℝ) / (2 * ((k : ℝ) + 1)) + (1 : ℝ) / (2 * ((k : ℝ) + 1)) :=
                add_lt_add (hN₅ n (le_trans (le_max_right _ _) (le_max_right _ _))) hζ_fst_dist
            _ = (1 : ℝ) / ((k : ℝ) + 1) := by field_simp; ring
    choose y g t ht_pos ht_lt hg hyx htg using hex
    refine ⟨y, g, t, ht_pos,
      squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ (ht_lt k).le) ?_, hg,
      tendsto_norm_atTop_of_dist_lt_one hx_inf hyx, tendsto_of_dist_lt_one_div htg hw1⟩
    simpa using tendsto_inv_nat.add hw2.abs
  · rintro ⟨x, d, r, hr_pos, hr0, hd, hx_inf, hrd_lim⟩
    have hfin : ∀ k : ℕ, f (x k) ≠ ⊥ ∧ f (x k) ≠ ⊤ := fun k ↦
      ne_bot_ne_top_of_mem_innerLimitingSubdiff (hd k)
    refine ⟨x, fun k ↦ r k • WithLp.toLp 2 (d k, (-1 : ℝ)), hfin, hx_inf, fun k ↦ ?_,
      by simpa using hrd_lim, by simpa using hr0.neg⟩
    exact smul_mem_innerLimitingNormalCone (hr_pos k).le
      ((mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
        (EReal.coe_toReal (hfin k).2 (hfin k).1).symm).1 (hd k))

/-- The singular subdifferential at infinity `horizonSubdiffAtInfinity f` is norm-closed. -/
theorem isClosed_horizonSubdiffAtInfinity (f : H → EReal) :
    IsClosed (horizonSubdiffAtInfinity f) := by
  refine closure_subset_iff_isClosed.1 fun u hu ↦ ?_
  rw [Metric.mem_closure_iff] at hu
  have hex : ∀ k : ℕ, ∃ (x : H) (w : WithLp 2 (H × ℝ)),
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ (k : ℝ) + 1 ≤ ‖x‖ ∧
      w ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f)
        (WithLp.toLp 2 (x, (f x).toReal)) ∧
      dist w.fst u < (1 : ℝ) / ((k : ℝ) + 1) ∧
      dist w.snd 0 < (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    have hpos : (0 : ℝ) < (1 : ℝ) / (2 * ((k : ℝ) + 1)) := by positivity
    obtain ⟨v, hv, hvu⟩ := hu _ hpos
    obtain ⟨x, w, hfin, hx_inf, hw, hw1, hw2⟩ := hv
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf ((k : ℝ) + 1))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (tendsto_iff_dist_tendsto_zero.1 hw1 |>.eventually (Iio_mem_nhds hpos))
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.1
      (tendsto_iff_dist_tendsto_zero.1 hw2 |>.eventually (Iio_mem_nhds (inv_nat_pos k)))
    let m : ℕ := max N₁ (max N₂ N₃)
    refine ⟨x m, w m, (hfin m).1, (hfin m).2, hN₁ m (le_max_left _ _), hw m, ?_,
      hN₃ m (le_trans (le_max_right _ _) (le_max_right _ _))⟩
    calc dist (w m).fst u ≤ dist (w m).fst v + dist v u := dist_triangle _ _ _
      _ < (1 : ℝ) / (2 * ((k : ℝ) + 1)) + (1 : ℝ) / (2 * ((k : ℝ) + 1)) :=
          add_lt_add (hN₂ m (le_trans (le_max_left _ _) (le_max_right _ _)))
            (dist_comm v u ▸ hvu)
      _ = (1 : ℝ) / ((k : ℝ) + 1) := by field_simp; ring
  choose x w hbot htop hxnorm hw hw1 hw2 using hex
  exact ⟨x, w, fun k ↦ ⟨hbot k, htop k⟩, tendsto_norm_atTop_of_ge hxnorm, hw,
    tendsto_of_dist_lt_one_div hw1 tendsto_const_nhds,
    tendsto_of_dist_lt_one_div hw2 tendsto_const_nhds⟩

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma mem_epigraph_charIndicator_iff {Ω : Set H} {p : WithLp 2 (H × ℝ)} :
    p ∈ WithLp.ofLp ⁻¹' epigraph (charIndicator Ω) ↔ p.fst ∈ Ω ∧ 0 ≤ p.snd := by
  change charIndicator Ω p.fst ≤ (p.snd : EReal) ↔ p.fst ∈ Ω ∧ 0 ≤ p.snd
  by_cases hx : p.fst ∈ Ω
  · simp [hx, EReal.coe_nonneg]
  · simp [hx, EReal.coe_ne_top]

private lemma fst_mem_innerFrechetNormalCone_of_epigraph_charIndicator {Ω : Set H}
    {q ζ : WithLp 2 (H × ℝ)}
    (hζ : ζ ∈ innerFrechetNormalCone (WithLp.ofLp ⁻¹' epigraph (charIndicator Ω)) q) :
    ζ.fst ∈ innerFrechetNormalCone Ω q.fst := by
  rw [mem_innerFrechetNormalCone_iff_exists_pos] at hζ ⊢
  refine ⟨(mem_epigraph_charIndicator_iff.1 hζ.1).1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hζ.2 ε hε
  refine ⟨δ, hδ, fun y hyΩ hy_dist ↦ ?_⟩
  let q' : WithLp 2 (H × ℝ) := WithLp.toLp 2 (y, q.snd)
  have hq'_epi : q' ∈ WithLp.ofLp ⁻¹' epigraph (charIndicator Ω) :=
    mem_epigraph_charIndicator_iff.2 ⟨hyΩ, (mem_epigraph_charIndicator_iff.1 hζ.1).2⟩
  have hdiff : q' - q = WithLp.toLp 2 (y - q.fst, (0 : ℝ)) :=
    congrArg (WithLp.toLp 2) (Prod.ext rfl (by change q.snd - q.snd = 0; exact sub_self _))
  have hnorm : ‖q' - q‖ = ‖y - q.fst‖ := by
    rw [hdiff]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hineq := hball q' hq'_epi (hnorm.symm ▸ hy_dist)
  have hinner : ⟪ζ, q' - q⟫_ℝ = ⟪ζ.fst, y - q.fst⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, RCLike.inner_apply, conj_trivial]
    change ⟪ζ.fst, y - q.fst⟫_ℝ + (q.snd - q.snd) * ζ.snd = ⟪ζ.fst, y - q.fst⟫_ℝ
    simp
  rwa [hinner, hnorm] at hineq

private lemma prodLp_mem_innerFrechetNormalCone_epigraph_charIndicator {Ω : Set H} {x v : H} {s : ℝ}
    (hv : v ∈ innerFrechetNormalCone Ω x) (hs : s ≤ 0) :
    WithLp.toLp 2 (v, s) ∈
      innerFrechetNormalCone (WithLp.ofLp ⁻¹' epigraph (charIndicator Ω))
        (WithLp.toLp 2 (x, (0 : ℝ))) := by
  rw [mem_innerFrechetNormalCone_iff_exists_pos] at hv ⊢
  refine ⟨mem_epigraph_charIndicator_iff.2 ⟨hv.1, le_rfl⟩, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hv.2 ε hε
  refine ⟨δ, hδ, fun q hq hq_dist ↦ ?_⟩
  obtain ⟨hqΩ, hq_snd⟩ := mem_epigraph_charIndicator_iff.1 hq
  have hfst_le : ‖q.fst - x‖ ≤ ‖q - WithLp.toLp 2 (x, (0 : ℝ))‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖q.fst - x‖ ^ 2 ≤ ‖q.fst - x‖ ^ 2 + ‖q.snd - 0‖ ^ 2
    linarith [sq_nonneg ‖q.snd - 0‖]
  have hinner : ⟪WithLp.toLp 2 (v, s), q - WithLp.toLp 2 (x, (0 : ℝ))⟫_ℝ ≤
      ⟪v, q.fst - x⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, RCLike.inner_apply, conj_trivial]
    change ⟪v, q.fst - x⟫_ℝ + (q.snd - 0) * s ≤ ⟪v, q.fst - x⟫_ℝ
    nlinarith
  exact hinner.trans ((hball q.fst hqΩ (hfst_le.trans_lt hq_dist)).trans
    (mul_le_mul_of_nonneg_left hfst_le hε.le))

private lemma epigraphNormalSetAtInfinity_charIndicator_snd_eq [CompleteSpace H]
    {Ω : Set H} {u : H} {s : ℝ} (hs : s ≤ 0) :
    (u, s) ∈ epigraphNormalSetAtInfinity (charIndicator Ω) ↔ u ∈ normalConeAtInfinity Ω := by
  constructor
  · rintro ⟨x, w, hfin, hx_inf, hw, hw1, _⟩
    have hxΩ : ∀ k : ℕ, x k ∈ Ω := fun k ↦ by
      by_contra hnot
      exact (hfin k).2 (charIndicator_of_notMem hnot)
    have hex : ∀ k : ℕ, ∃ y ∈ Ω, ‖y - x k‖ < 1 ∧
        ∃ η ∈ innerFrechetNormalCone Ω y, dist η (w k).fst < (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨p, ζ, hp_epi, hp_lim, hζ_lim, hζ⟩ :=
        mem_innerLimitingNormalCone_iff_exists_seq.1 (hw k)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hp_lim |>.eventually (Iio_mem_nhds zero_lt_one))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hζ_lim |>.eventually (Iio_mem_nhds (inv_nat_pos k)))
      let m : ℕ := max N₁ N₂
      refine ⟨(p m).fst, (mem_epigraph_charIndicator_iff.1 (hp_epi m)).1, ?_,
        (ζ m).fst, fst_mem_innerFrechetNormalCone_of_epigraph_charIndicator (hζ m), ?_⟩
      · have h1 : dist (p m) (WithLp.toLp 2 (x k, (charIndicator Ω (x k)).toReal)) < 1 :=
          hN₁ m (le_max_left _ _)
        rw [dist_eq_norm] at h1
        have hfst : ‖(p m - WithLp.toLp 2 (x k, (charIndicator Ω (x k)).toReal)).fst‖ ≤
            ‖p m - WithLp.toLp 2 (x k, (charIndicator Ω (x k)).toReal)‖ := by
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          rw [WithLp.prod_norm_sq_eq_of_L2]
          linarith [sq_nonneg ‖(p m - WithLp.toLp 2 (x k, (charIndicator Ω (x k)).toReal)).snd‖]
        exact lt_of_le_of_lt hfst h1
      · have h1 : dist (ζ m) (w k) < (1 : ℝ) / ((k : ℝ) + 1) := hN₂ m (le_max_right _ _)
        rw [dist_eq_norm] at h1 ⊢
        refine lt_of_le_of_lt ?_ h1
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(ζ m - w k).fst‖ ^ 2 ≤ ‖(ζ m - w k).fst‖ ^ 2 + ‖(ζ m - w k).snd‖ ^ 2
        linarith [sq_nonneg ‖(ζ m - w k).snd‖]
    choose y hyΩ hyx η hη hηw using hex
    exact ⟨y, η, hyΩ, tendsto_norm_atTop_of_dist_lt_one hx_inf hyx, hη,
      tendsto_of_dist_lt_one_div hηw hw1⟩
  · rintro ⟨x, w, hxΩ, hx_inf, hw, hw_lim⟩
    have hfin : ∀ k : ℕ, charIndicator Ω (x k) ≠ ⊥ ∧ charIndicator Ω (x k) ≠ ⊤ := fun k ↦
      ⟨charIndicator_ne_bot Ω (x k), by simp [hxΩ k]⟩
    refine ⟨x, fun k ↦ WithLp.toLp 2 (w k, s), hfin, hx_inf, fun k ↦ ?_, hw_lim,
      tendsto_const_nhds⟩
    have h0 : (charIndicator Ω (x k)).toReal = 0 := by simp [hxΩ k]
    rw [h0]
    exact innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
      (prodLp_mem_innerFrechetNormalCone_epigraph_charIndicator (hw k) hs)

/-- **Indicator limiting subdifferential at infinity**: for any subset `Ω : Set H`,
`limitingSubdiffAtInfinity (charIndicator Ω) = normalConeAtInfinity Ω`. -/
@[simp]
theorem limitingSubdiffAtInfinity_charIndicator [CompleteSpace H] {Ω : Set H} :
    limitingSubdiffAtInfinity (charIndicator Ω) = normalConeAtInfinity Ω :=
  Set.ext fun _ ↦ epigraphNormalSetAtInfinity_charIndicator_snd_eq (by norm_num)

/-- **Indicator singular subdifferential at infinity**: for any subset `Ω : Set H`,
`horizonSubdiffAtInfinity (charIndicator Ω) = normalConeAtInfinity Ω`. -/
@[simp]
theorem horizonSubdiffAtInfinity_charIndicator [CompleteSpace H] {Ω : Set H} :
    horizonSubdiffAtInfinity (charIndicator Ω) = normalConeAtInfinity Ω :=
  Set.ext fun _ ↦ epigraphNormalSetAtInfinity_charIndicator_snd_eq le_rfl

end SubdiffAtInfinity

/-! ### Lipschitz Continuity at Infinity -/

section LipschitzAtInfinity

variable {H : Type*} [SeminormedAddCommGroup H]

/-- A function `f : H → ℝ` is **Lipschitz at infinity** if there exist `L > 0` and `R > 0` such
that `|f x - f x'| ≤ L * ‖x - x'‖` for all `x, x' : H` with `R < ‖x‖` and `R < ‖x'‖`. -/
def IsLipschitzAtInfinity (f : H → ℝ) : Prop :=
  ∃ L > (0 : ℝ), ∃ R > (0 : ℝ), ∀ x x' : H, R < ‖x‖ → R < ‖x'‖ → |f x - f x'| ≤ L * ‖x - x'‖

/-- Definitional unfolding of `VariationalAnalysis.IsLipschitzAtInfinity`. -/
theorem isLipschitzAtInfinity_def (f : H → ℝ) :
    IsLipschitzAtInfinity f =
      (∃ L > (0 : ℝ), ∃ R > (0 : ℝ),
        ∀ x x' : H, R < ‖x‖ → R < ‖x'‖ → |f x - f x'| ≤ L * ‖x - x'‖) :=
  rfl

/-- Characterization of `VariationalAnalysis.IsLipschitzAtInfinity`. -/
theorem isLipschitzAtInfinity_iff {f : H → ℝ} :
    IsLipschitzAtInfinity f ↔
      ∃ L > (0 : ℝ), ∃ R > (0 : ℝ),
        ∀ x x' : H, R < ‖x‖ → R < ‖x'‖ → |f x - f x'| ≤ L * ‖x - x'‖ :=
  Iff.rfl

end LipschitzAtInfinity

end VariationalAnalysis
