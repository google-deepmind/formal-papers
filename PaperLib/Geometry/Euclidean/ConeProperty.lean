module

public import PaperLib.Geometry.Euclidean.DirectionalCone
public import PaperLib.Topology.Separation.Semiregular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Punctured Truncated Cones, the Uniform Cone Property, and Hausdorff Boundary Control

Punctured open truncated cones and the uniform `(θ, ε)`-cone property on subsets of real inner
product spaces (requiring no completeness or finite-dimensionality assumptions), their openness,
interior and exterior axial open-ball inclusions, regular openness
(`TopologicalSpace.IsRegularOpen` and `interior (closure Ω) = Ω`), the planar quadratic-cusp
non-example `quadraticCusp` in
`EuclideanSpace ℝ (Fin 2)`, uniform cone bounds for bounded open convex domains containing an
inner ball, and quantitative extended Hausdorff distance control of boundaries
`frontier Ω₁` and `frontier Ω₂` under small extended Hausdorff distance of domains.

## Main declarations
- `EuclideanGeometry.puncturedTruncatedCone`: punctured open truncated cone
  `{z : V | 0 < ‖z - p‖ ∧ ‖z - p‖ < ε ∧ ‖z - p‖ * Real.cos θ < ⟪u, z - p⟫_ℝ}` at apex `p` with
  axis vector `u`, half-angle `θ`, and truncation radius `ε`.
- `EuclideanGeometry.isOpen_puncturedTruncatedCone`,
  `EuclideanGeometry.ball_add_half_smul_subset_puncturedTruncatedCone_inter_ball`: openness of
  `puncturedTruncatedCone` and inclusion of the forward axial ball
  `Metric.ball (p + (r / 2) • u) ((r / 2) * Real.sin θ)` inside
  `puncturedTruncatedCone p u θ ε ∩ Metric.ball p r`.
- `EuclideanGeometry.HasUniformConeProperty`: uniform `(θ, ε)`-cone property on `Ω : Set V`
  (`0 < θ < π / 2`, `0 < ε`, and a unit inward cone direction at each `y ∈ frontier Ω` valid on
  `closure Ω ∩ Metric.ball y ε`), with parameter projections and shrinking monotonicity.
- `EuclideanGeometry.ball_add_half_smul_subset_inter_ball_of_cone`,
  `EuclideanGeometry.ball_sub_half_smul_subset_compl_closure_inter_ball_of_cone`,
  `EuclideanGeometry.ball_axial_inclusions_of_cone`,
  `EuclideanGeometry.interior_closure_eq_of_isOpen_of_hasUniformConeProperty`,
  `EuclideanGeometry.isRegularOpen_of_isOpen_of_hasUniformConeProperty`: interior and exterior
  axial ball inclusions at frontier points and regular openness of open uniform-cone domains.
- `EuclideanGeometry.quadraticCusp`, `EuclideanGeometry.isOpen_quadraticCusp`,
  `EuclideanGeometry.zero_mem_frontier_quadraticCusp`,
  `EuclideanGeometry.not_exists_puncturedTruncatedCone_zero_subset_quadraticCusp`,
  `EuclideanGeometry.not_hasUniformConeProperty_quadraticCusp_of_mem_Ioo`,
  `EuclideanGeometry.not_hasUniformConeProperty_quadraticCusp`: planar open quadratic cusp in
  `EuclideanSpace ℝ (Fin 2)` failing the cone condition at `(0, 0)` for all parameters.
- `EuclideanGeometry.hasUniformConeProperty_of_isOpen_convex_ball_subset_diam`,
  `EuclideanGeometry.hasUniformConeProperty_ball`: uniform
  `(Real.arctan (r / (2 * D)), r / 2)`-cone property for open convex domains containing
  `Metric.ball x₀ r` with closure diameter at most `D`, and specialization to open balls.
- `EuclideanGeometry.hausdorffEDist_frontier_le_of_hasUniformConeProperty`: quantitative boundary
  stability `Metric.hausdorffEDist (frontier Ω₁) (frontier Ω₂) ≤
  ENNReal.ofReal (2 / Real.sin θ) * Metric.hausdorffEDist Ω₁ Ω₂` when
  `Metric.hausdorffEDist Ω₁ Ω₂ < ENNReal.ofReal ((ε / 2) * Real.sin θ)`.
- `EuclideanGeometry.exists_hasUniformConeProperty_euclideanSpace_fin_two`,
  `EuclideanGeometry.exists_not_hasUniformConeProperty_euclideanSpace_fin_two`,
  `EuclideanGeometry.exists_hausdorffEDist_frontier_witness_euclideanSpace_fin_two`: positive,
  negative, and active Hausdorff boundary witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Otmar Scherzer, Cong Shi, Thi Lan Nhi Vu, *Neural network parametrized level sets for image
  segmentation*, arXiv:2603.16516 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ENNReal

namespace EuclideanGeometry

section PuncturedTruncatedCone

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The punctured open truncated cone at apex `p` with axis vector `u`, half-angle `θ`, and
truncation radius `ε` in a real inner product space `V`:
`{z : V | 0 < ‖z - p‖ ∧ ‖z - p‖ < ε ∧ ‖z - p‖ * Real.cos θ < ⟪u, z - p⟫_ℝ}`. -/
def puncturedTruncatedCone (p u : V) (θ ε : ℝ) : Set V :=
  {z : V | 0 < ‖z - p‖ ∧ ‖z - p‖ < ε ∧ ‖z - p‖ * Real.cos θ < ⟪u, z - p⟫_ℝ}

/-- Definitional set-builder unfolding of `EuclideanGeometry.puncturedTruncatedCone`. -/
theorem puncturedTruncatedCone_def (p u : V) (θ ε : ℝ) :
    puncturedTruncatedCone p u θ ε =
      {z : V | 0 < ‖z - p‖ ∧ ‖z - p‖ < ε ∧ ‖z - p‖ * Real.cos θ < ⟪u, z - p⟫_ℝ} := by
  rfl

/-- Membership characterization of `EuclideanGeometry.puncturedTruncatedCone`. -/
@[simp, grind =]
theorem mem_puncturedTruncatedCone_iff {p u : V} {θ ε : ℝ} {z : V} :
    z ∈ puncturedTruncatedCone p u θ ε ↔
      0 < ‖z - p‖ ∧ ‖z - p‖ < ε ∧ ‖z - p‖ * Real.cos θ < ⟪u, z - p⟫_ℝ := by
  rfl

/-- The apex `p` never belongs to `puncturedTruncatedCone p u θ ε`. -/
theorem notMem_puncturedTruncatedCone_self (p u : V) (θ ε : ℝ) :
    p ∉ puncturedTruncatedCone p u θ ε := by
  simp

/-- Every punctured truncated cone is contained in the corresponding closed `directionalCone`. -/
theorem puncturedTruncatedCone_subset_directionalCone (p u : V) (θ ε : ℝ) :
    puncturedTruncatedCone p u θ ε ⊆ directionalCone p u θ :=
  fun _ hz ↦ mem_directionalCone_iff.mpr hz.2.2.le

/-- Every punctured truncated cone is contained in the open ball `Metric.ball p ε`. -/
theorem puncturedTruncatedCone_subset_ball (p u : V) (θ ε : ℝ) :
    puncturedTruncatedCone p u θ ε ⊆ Metric.ball p ε :=
  fun _ hz ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hz.2.1

/-- Simultaneous left-translation equivariance of `puncturedTruncatedCone`. -/
@[grind =]
theorem add_mem_puncturedTruncatedCone_add_left_iff (v p u : V) (θ ε : ℝ) (z : V) :
    v + z ∈ puncturedTruncatedCone (v + p) u θ ε ↔ z ∈ puncturedTruncatedCone p u θ ε := by
  simp [add_sub_add_left_eq_sub]

/-- Simultaneous right-translation equivariance of `puncturedTruncatedCone`. -/
@[grind =]
theorem add_mem_puncturedTruncatedCone_add_right_iff (p v u : V) (θ ε : ℝ) (z : V) :
    z + v ∈ puncturedTruncatedCone (p + v) u θ ε ↔ z ∈ puncturedTruncatedCone p u θ ε := by
  simp [add_sub_add_right_eq_sub]

/-- Preimage translation equivariance of `puncturedTruncatedCone` under `(v + ·)`. -/
@[simp, grind =]
theorem preimage_add_left_puncturedTruncatedCone (v p u : V) (θ ε : ℝ) :
    (v + ·) ⁻¹' puncturedTruncatedCone p u θ ε = puncturedTruncatedCone (p - v) u θ ε := by
  ext z
  simp only [Set.mem_preimage, mem_puncturedTruncatedCone_iff]
  rw [show v + z - p = z - (p - v) by abel]

/-- Image translation equivariance of `puncturedTruncatedCone` under `(v + ·)`. -/
@[grind =]
theorem image_add_left_puncturedTruncatedCone (v p u : V) (θ ε : ℝ) :
    (v + ·) '' puncturedTruncatedCone p u θ ε = puncturedTruncatedCone (v + p) u θ ε := by
  ext z
  exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ (add_mem_puncturedTruncatedCone_add_left_iff v p u θ ε x).mpr hx,
    fun hz ↦ ⟨z - v, (add_mem_puncturedTruncatedCone_add_left_iff v p u θ ε (z - v)).mp
      (by rwa [add_sub_cancel]), add_sub_cancel v z⟩⟩

/-- Monotonicity of `puncturedTruncatedCone p u θ ε` in the truncation radius `ε`. -/
theorem puncturedTruncatedCone_subset_of_le_radius {p u : V} {θ ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    puncturedTruncatedCone p u θ ε₁ ⊆ puncturedTruncatedCone p u θ ε₂ :=
  fun _ hz ↦ ⟨hz.1, hz.2.1.trans_le hε, hz.2.2⟩

/-- Decreasing `Real.cos θ` enlarges `puncturedTruncatedCone p u θ ε`. -/
theorem puncturedTruncatedCone_subset_of_cos_le {p u : V} {θ₁ θ₂ ε : ℝ}
    (hcos : Real.cos θ₂ ≤ Real.cos θ₁) :
    puncturedTruncatedCone p u θ₁ ε ⊆ puncturedTruncatedCone p u θ₂ ε :=
  fun _ hz ↦ ⟨hz.1, hz.2.1, (mul_le_mul_of_nonneg_left hcos (norm_nonneg _)).trans_lt hz.2.2⟩

/-- On `[0, π]`, `puncturedTruncatedCone p u · ε` is monotone in the half-angle parameter `θ`. -/
theorem monotoneOn_puncturedTruncatedCone_angle (p u : V) (ε : ℝ) :
    MonotoneOn (fun θ ↦ puncturedTruncatedCone p u θ ε) (Set.Icc 0 Real.pi) :=
  fun _ hθ₁ _ hθ₂ hle ↦
    puncturedTruncatedCone_subset_of_cos_le (Real.antitoneOn_cos hθ₁ hθ₂ hle)

/-- Joint inclusion monotonicity of `puncturedTruncatedCone` for angles in `Set.Icc 0 Real.pi` and
truncation radii `ε₁ ≤ ε₂`. -/
theorem puncturedTruncatedCone_subset_puncturedTruncatedCone {p u : V} {θ₁ θ₂ ε₁ ε₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc 0 Real.pi) (hθ₂ : θ₂ ∈ Set.Icc 0 Real.pi)
    (hθ : θ₁ ≤ θ₂) (hε : ε₁ ≤ ε₂) :
    puncturedTruncatedCone p u θ₁ ε₁ ⊆ puncturedTruncatedCone p u θ₂ ε₂ :=
  (monotoneOn_puncturedTruncatedCone_angle p u ε₁ hθ₁ hθ₂ hθ).trans
    (puncturedTruncatedCone_subset_of_le_radius hε)

/-- For all `p, u : V` and `θ, ε : ℝ`, the punctured truncated cone
`puncturedTruncatedCone p u θ ε` is an open subset of `V`. -/
theorem isOpen_puncturedTruncatedCone (p u : V) (θ ε : ℝ) :
    IsOpen (puncturedTruncatedCone p u θ ε) := by
  have h1 : IsOpen {z : V | 0 < ‖z - p‖} := isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {z : V | ‖z - p‖ < ε} := isOpen_lt (by fun_prop) continuous_const
  have h3 : IsOpen {z : V | ‖z - p‖ * Real.cos θ < ⟪u, z - p⟫_ℝ} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  rw [show puncturedTruncatedCone p u θ ε =
      ({z : V | 0 < ‖z - p‖} ∩ {z : V | ‖z - p‖ < ε}) ∩
        {z : V | ‖z - p‖ * Real.cos θ < ⟪u, z - p⟫_ℝ} by ext z; simp [and_assoc]]
  exact (h1.inter h2).inter h3

private lemma sin_pos_and_lt_one_of_mem_Ioo_pi_div_two {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.sin θ ∧ Real.sin θ < 1 := by
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2]), ?_⟩
  rw [← Real.sin_pi_div_two]
  exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩
    ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2

/-- Axial ball inclusion inside a punctured truncated cone: for a unit vector `u` (`‖u‖ = 1`),
acute angle `θ ∈ (0, π / 2)`, and `r ∈ (0, ε]`, the open ball centered at `p + (r / 2) • u` of
radius `(r / 2) * Real.sin θ` is contained in `puncturedTruncatedCone p u θ ε ∩ Metric.ball p r`
(note `0 < ε` follows immediately from `r ∈ Set.Ioc 0 ε`). -/
theorem ball_add_half_smul_subset_puncturedTruncatedCone_inter_ball
    (p : V) {u : V} (hu : ‖u‖ = 1) {θ ε r : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hr : r ∈ Set.Ioc 0 ε) :
    Metric.ball (p + (r / 2) • u) ((r / 2) * Real.sin θ) ⊆
      puncturedTruncatedCone p u θ ε ∩ Metric.ball p r := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_one_of_mem_Ioo_pi_div_two hθ
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_neg_of_pos (half_pos Real.pi_pos)) hθ.1, hθ.2⟩
  set w : V := z - (p + (r / 2) • u)
  have hw_norm : ‖w‖ < (r / 2) * Real.sin θ := hz
  have hzp : z - p = (r / 2) • u + w := by
    change z - p = (r / 2) • u + (z - (p + (r / 2) • u)); abel
  have hr2_pos : 0 < r / 2 := half_pos hr.1
  have hnorm_half : ‖(r / 2) • u‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hr2_pos.le, hu, mul_one]
  have hzp_lt_r : ‖z - p‖ < r :=
    (hzp ▸ norm_add_le _ _).trans_lt (by nlinarith [hnorm_half, hw_norm, hr2_pos, hsin_lt])
  have hzp_pos : 0 < ‖z - p‖ := by
    have htri : ‖(r / 2) • u‖ ≤ ‖z - p‖ + ‖w‖ := by
      simpa [hzp, add_sub_cancel_right] using norm_sub_le (z - p) w
    exact (mul_pos hr2_pos (sub_pos.mpr hsin_lt)).trans (by linarith [hnorm_half, hw_norm, htri])
  refine ⟨⟨hzp_pos, hzp_lt_r.trans_le hr.2, ?_⟩, ?_⟩
  · rw [norm_mul_cos_lt_inner_iff hu hθ (z - p)]
    set α : ℝ := ⟪u, w⟫_ℝ
    have hα_gt : -(r / 2 * Real.sin θ) < α := by
      have hα_abs : |α| ≤ ‖w‖ := by simpa [α, hu, one_mul] using abs_real_inner_le_norm u w
      linarith [(abs_le.mp hα_abs).1, hw_norm]
    have hinner : ⟪u, z - p⟫_ℝ = r / 2 + α := by
      rw [hzp, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
        mul_one]
    have hinner_pos : 0 < ⟪u, z - p⟫_ℝ := by rw [hinner]; nlinarith [hr2_pos, hsin_lt, hα_gt]
    refine ⟨hinner_pos, ?_⟩
    have horth_eq : orthComplProj u (z - p) = orthComplProj u w := by
      rw [hzp, map_add, orthComplProj_smul_self, zero_add]
    have hw_pyth : ‖w‖ ^ 2 = α ^ 2 + ‖orthComplProj u w‖ ^ 2 :=
      norm_sq_eq_inner_sq_add_norm_orthComplProj_sq hu w
    have hw_sq_lt : ‖w‖ ^ 2 < ((r / 2) * Real.sin θ) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg w) (mul_pos hr2_pos hsin_pos).le).mpr hw_norm
    have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
    refine (sq_lt_sq₀ (norm_nonneg _) (mul_pos htan_pos hinner_pos).le).mp ?_
    rw [horth_eq, hinner]
    have hcos2 : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hcos_pos
    suffices hmul :
        Real.cos θ ^ 2 * ‖orthComplProj u w‖ ^ 2 <
          Real.cos θ ^ 2 * (Real.tan θ * (r / 2 + α)) ^ 2 from
      lt_of_mul_lt_mul_left hmul hcos2.le
    have htan_cos : Real.tan θ * Real.cos θ = Real.sin θ := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
    have hrhs :
        Real.cos θ ^ 2 * (Real.tan θ * (r / 2 + α)) ^ 2 = (r / 2 + α) ^ 2 * Real.sin θ ^ 2 := by
      rw [show Real.cos θ ^ 2 * (Real.tan θ * (r / 2 + α)) ^ 2 =
        (Real.tan θ * Real.cos θ) ^ 2 * (r / 2 + α) ^ 2 by ring, htan_cos, mul_comm]
    rw [hrhs]
    have hlhs :
        Real.cos θ ^ 2 * ‖orthComplProj u w‖ ^ 2 <
          Real.cos θ ^ 2 * (((r / 2) * Real.sin θ) ^ 2 - α ^ 2) :=
      mul_lt_mul_of_pos_left (by linarith [hw_pyth, hw_sq_lt]) hcos2
    have hident :
        (r / 2 + α) ^ 2 * Real.sin θ ^ 2 -
          Real.cos θ ^ 2 * (((r / 2) * Real.sin θ) ^ 2 - α ^ 2) =
          (α + (r / 2) * Real.sin θ ^ 2) ^ 2 := by
      rw [show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith [Real.cos_sq_add_sin_sq θ]]; ring
    linarith [sq_nonneg (α + (r / 2) * Real.sin θ ^ 2)]
  · simpa [Metric.mem_ball, dist_eq_norm] using hzp_lt_r

end PuncturedTruncatedCone

section UniformConeProperty

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A subset `Ω` of a real inner product space `V` satisfies the uniform `(θ, ε)`-cone property
(`0 < θ < π / 2` and `0 < ε`) if every boundary point `y ∈ frontier Ω` admits a unit vector
`u : V` (`‖u‖ = 1`) such that `puncturedTruncatedCone x u θ ε ⊆ Ω` for all
`x ∈ closure Ω ∩ Metric.ball y ε`. -/
def HasUniformConeProperty (Ω : Set V) (θ ε : ℝ) : Prop :=
  0 < θ ∧ θ < Real.pi / 2 ∧ 0 < ε ∧
    ∀ y ∈ frontier Ω, ∃ u : V, ‖u‖ = 1 ∧
      ∀ x ∈ closure Ω ∩ Metric.ball y ε, puncturedTruncatedCone x u θ ε ⊆ Ω

/-- Definitional unfolding of `EuclideanGeometry.HasUniformConeProperty`. -/
theorem hasUniformConeProperty_def (Ω : Set V) (θ ε : ℝ) :
    HasUniformConeProperty Ω θ ε =
      (0 < θ ∧ θ < Real.pi / 2 ∧ 0 < ε ∧
        ∀ y ∈ frontier Ω, ∃ u : V, ‖u‖ = 1 ∧
          ∀ x ∈ closure Ω ∩ Metric.ball y ε, puncturedTruncatedCone x u θ ε ⊆ Ω) := by
  rfl

/-- Equivalence unfolding of `EuclideanGeometry.HasUniformConeProperty`. -/
@[simp, grind =]
theorem hasUniformConeProperty_iff {Ω : Set V} {θ ε : ℝ} :
    HasUniformConeProperty Ω θ ε ↔
      0 < θ ∧ θ < Real.pi / 2 ∧ 0 < ε ∧
        ∀ y ∈ frontier Ω, ∃ u : V, ‖u‖ = 1 ∧
          ∀ x ∈ closure Ω ∩ Metric.ball y ε, puncturedTruncatedCone x u θ ε ⊆ Ω := by
  rfl

/-- Strict positivity `0 < θ` extracted from `HasUniformConeProperty Ω θ ε`. -/
theorem HasUniformConeProperty.angle_pos {Ω : Set V} {θ ε : ℝ}
    (h : HasUniformConeProperty Ω θ ε) : 0 < θ :=
  h.1

/-- Acute-angle bound `θ < Real.pi / 2` extracted from `HasUniformConeProperty Ω θ ε`. -/
theorem HasUniformConeProperty.angle_lt_pi_div_two {Ω : Set V} {θ ε : ℝ}
    (h : HasUniformConeProperty Ω θ ε) : θ < Real.pi / 2 :=
  h.2.1

/-- Interval membership `θ ∈ Set.Ioo 0 (Real.pi / 2)` extracted from
`HasUniformConeProperty Ω θ ε`. -/
theorem HasUniformConeProperty.angle_mem_Ioo {Ω : Set V} {θ ε : ℝ}
    (h : HasUniformConeProperty Ω θ ε) : θ ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨h.1, h.2.1⟩

/-- Strict positivity `0 < ε` extracted from `HasUniformConeProperty Ω θ ε`. -/
theorem HasUniformConeProperty.radius_pos {Ω : Set V} {θ ε : ℝ}
    (h : HasUniformConeProperty Ω θ ε) : 0 < ε :=
  h.2.2.1

/-- Boundary cone-direction witness extracted from `HasUniformConeProperty Ω θ ε` at any
`y ∈ frontier Ω`. -/
theorem HasUniformConeProperty.exists_unit_cone {Ω : Set V} {θ ε : ℝ}
    (h : HasUniformConeProperty Ω θ ε) {y : V} (hy : y ∈ frontier Ω) :
    ∃ u : V, ‖u‖ = 1 ∧
      ∀ x ∈ closure Ω ∩ Metric.ball y ε, puncturedTruncatedCone x u θ ε ⊆ Ω :=
  h.2.2.2 y hy

/-- Shrinking monotonicity of `HasUniformConeProperty`: if `Ω` satisfies the uniform `(θ, ε)`-cone
property and `0 < θ' ≤ θ`, `0 < ε' ≤ ε`, then `Ω` satisfies the uniform `(θ', ε')`-cone property. -/
theorem HasUniformConeProperty.mono {Ω : Set V} {θ θ' ε ε' : ℝ}
    (h : HasUniformConeProperty Ω θ ε) (hθ'_pos : 0 < θ') (hθ' : θ' ≤ θ)
    (hε'_pos : 0 < ε') (hε' : ε' ≤ ε) :
    HasUniformConeProperty Ω θ' ε' := by
  refine ⟨hθ'_pos, hθ'.trans_lt h.angle_lt_pi_div_two, hε'_pos, fun y hy ↦ ?_⟩
  obtain ⟨u, hu, hcone⟩ := h.exists_unit_cone hy
  refine ⟨u, hu, fun x hx ↦ ?_⟩
  have hsub_cone : puncturedTruncatedCone x u θ' ε' ⊆ puncturedTruncatedCone x u θ ε :=
    puncturedTruncatedCone_subset_puncturedTruncatedCone
      ⟨hθ'_pos.le, (hθ'.trans_lt h.angle_lt_pi_div_two).le.trans (half_le_self Real.pi_pos.le)⟩
      ⟨h.angle_pos.le, h.angle_lt_pi_div_two.le.trans (half_le_self Real.pi_pos.le)⟩
      hθ' hε'
  exact hsub_cone.trans (hcone x ⟨hx.1, Metric.ball_subset_ball hε' hx.2⟩)

/-- Interior axial open-ball inclusion at a frontier point `y ∈ frontier Ω` with unit cone
direction `u`: for `θ ∈ (0, π / 2)` and `r ∈ (0, ε]`, the forward axial ball
`Metric.ball (y + (r / 2) • u) ((r / 2) * Real.sin θ)` lies inside `Ω ∩ Metric.ball y r`. -/
theorem ball_add_half_smul_subset_inter_ball_of_cone
    {Ω : Set V} {y u : V} (hy : y ∈ frontier Ω) (hu : ‖u‖ = 1) {θ ε r : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hr : r ∈ Set.Ioc 0 ε)
    (hcone : ∀ x ∈ closure Ω ∩ Metric.ball y ε, puncturedTruncatedCone x u θ ε ⊆ Ω) :
    Metric.ball (y + (r / 2) • u) ((r / 2) * Real.sin θ) ⊆ Ω ∩ Metric.ball y r := by
  have hy_mem : y ∈ closure Ω ∩ Metric.ball y ε :=
    ⟨frontier_subset_closure hy, Metric.mem_ball_self (hr.1.trans_le hr.2)⟩
  exact (ball_add_half_smul_subset_puncturedTruncatedCone_inter_ball y hu hθ hr).trans
    (Set.inter_subset_inter_left _ (hcone y hy_mem))

/-- Exterior axial open-ball inclusion at a frontier point `y ∈ frontier Ω` of an open set `Ω`
with unit cone direction `u`: for `θ ∈ (0, π / 2)` and `r ∈ (0, ε]`, the backward axial ball
`Metric.ball (y - (r / 2) • u) ((r / 2) * Real.sin θ)` lies inside
`(closure Ω)ᶜ ∩ Metric.ball y r`. -/
theorem ball_sub_half_smul_subset_compl_closure_inter_ball_of_cone
    {Ω : Set V} (hΩ_open : IsOpen Ω) {y u : V} (hy : y ∈ frontier Ω) (hu : ‖u‖ = 1) {θ ε r : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hr : r ∈ Set.Ioc 0 ε)
    (hcone : ∀ x ∈ closure Ω ∩ Metric.ball y ε, puncturedTruncatedCone x u θ ε ⊆ Ω) :
    Metric.ball (y - (r / 2) • u) ((r / 2) * Real.sin θ) ⊆ (closure Ω)ᶜ ∩ Metric.ball y r := by
  intro x hx
  have hx_symm : y ∈ Metric.ball (x + (r / 2) • u) ((r / 2) * Real.sin θ) := by
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    rwa [show y - (x + (r / 2) • u) = -(x - (y - (r / 2) • u)) by abel, norm_neg]
  have hy_cone_ball :=
    ball_add_half_smul_subset_puncturedTruncatedCone_inter_ball x hu hθ hr hx_symm
  have hx_ball_y : x ∈ Metric.ball y r := by rw [Metric.mem_ball, dist_comm]; exact hy_cone_ball.2
  refine ⟨fun hx_cl ↦ ?_, hx_ball_y⟩
  have hy_in_Ω : y ∈ Ω :=
    hcone x ⟨hx_cl, Metric.ball_subset_ball hr.2 hx_ball_y⟩ hy_cone_ball.1
  exact (hΩ_open.frontier_eq ▸ hy).2 hy_in_Ω

/-- Combined interior and exterior axial open-ball inclusions at a boundary point `y ∈ frontier Ω`
of an open domain `Ω` with unit cone direction `u`. -/
theorem ball_axial_inclusions_of_cone
    {Ω : Set V} (hΩ_open : IsOpen Ω) {y u : V} (hy : y ∈ frontier Ω) (hu : ‖u‖ = 1) {θ ε r : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hr : r ∈ Set.Ioc 0 ε)
    (hcone : ∀ x ∈ closure Ω ∩ Metric.ball y ε, puncturedTruncatedCone x u θ ε ⊆ Ω) :
    Metric.ball (y + (r / 2) • u) ((r / 2) * Real.sin θ) ⊆ Ω ∩ Metric.ball y r ∧
      Metric.ball (y - (r / 2) • u) ((r / 2) * Real.sin θ) ⊆ (closure Ω)ᶜ ∩ Metric.ball y r :=
  ⟨ball_add_half_smul_subset_inter_ball_of_cone hy hu hθ hr hcone,
    ball_sub_half_smul_subset_compl_closure_inter_ball_of_cone hΩ_open hy hu hθ hr hcone⟩

/-- Every open subset `Ω ⊆ V` satisfying `HasUniformConeProperty Ω θ ε` equals the interior of its
closure (`interior (closure Ω) = Ω`). -/
theorem interior_closure_eq_of_isOpen_of_hasUniformConeProperty
    {Ω : Set V} (hΩ_open : IsOpen Ω) {θ ε : ℝ} (hΩ_cone : HasUniformConeProperty Ω θ ε) :
    interior (closure Ω) = Ω := by
  refine Set.Subset.antisymm ?_ hΩ_open.subset_interior_closure
  intro y hy_int
  by_contra hy_not_Ω
  have hy_fr : y ∈ frontier Ω := hΩ_open.frontier_eq.symm ▸ ⟨interior_subset hy_int, hy_not_Ω⟩
  obtain ⟨u, hu, hcone⟩ := hΩ_cone.exists_unit_cone hy_fr
  obtain ⟨s, hs_sub, hs_open, hy_s⟩ := mem_interior.mp hy_int
  obtain ⟨δ, hδ_pos, hball_s⟩ := Metric.isOpen_iff.mp hs_open y hy_s
  set r : ℝ := min ε δ
  have hr_pos : 0 < r := lt_min hΩ_cone.radius_pos hδ_pos
  have hout :=
    ball_sub_half_smul_subset_compl_closure_inter_ball_of_cone
      hΩ_open hy_fr hu hΩ_cone.angle_mem_Ioo ⟨hr_pos, min_le_left _ _⟩ hcone
  obtain ⟨hsin_pos, -⟩ := sin_pos_and_lt_one_of_mem_Ioo_pi_div_two hΩ_cone.angle_mem_Ioo
  have hp_out := hout (Metric.mem_ball_self (mul_pos (half_pos hr_pos) hsin_pos))
  exact hp_out.1 (hs_sub (hball_s (Metric.ball_subset_ball (min_le_right _ _) hp_out.2)))

/-- Every open subset `Ω ⊆ V` satisfying `HasUniformConeProperty Ω θ ε` is regularly open
(`TopologicalSpace.IsRegularOpen Ω`). -/
theorem isRegularOpen_of_isOpen_of_hasUniformConeProperty
    {Ω : Set V} (hΩ_open : IsOpen Ω) {θ ε : ℝ} (hΩ_cone : HasUniformConeProperty Ω θ ε) :
    TopologicalSpace.IsRegularOpen Ω := by
  rw [TopologicalSpace.isRegularOpen_iff]
  exact interior_closure_eq_of_isOpen_of_hasUniformConeProperty hΩ_open hΩ_cone

end UniformConeProperty

section QuadraticCusp

/-- The planar open quadratic cusp `{(x, y) ∈ ℝ² | 0 < x < 1 ∧ |y| < x²}` modeled on
`EuclideanSpace ℝ (Fin 2)`. -/
def quadraticCusp : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ p 0 < 1 ∧ |p 1| < (p 0) ^ 2}

/-- Definitional set-builder unfolding of `EuclideanGeometry.quadraticCusp`. -/
theorem quadraticCusp_def :
    quadraticCusp = {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < 1 ∧ |p 1| < (p 0) ^ 2} := by
  rfl

/-- Membership characterization of `EuclideanGeometry.quadraticCusp`. -/
@[simp, grind =]
theorem mem_quadraticCusp_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ quadraticCusp ↔ 0 < p 0 ∧ p 0 < 1 ∧ |p 1| < (p 0) ^ 2 := by
  rfl

/-- The planar quadratic cusp `quadraticCusp` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_quadraticCusp : IsOpen quadraticCusp := by
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
    (EuclideanSpace.proj 0).continuous
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
    (EuclideanSpace.proj 1).continuous
  have h1 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0} := isOpen_lt continuous_const hc0
  have h2 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 0 < 1} := isOpen_lt hc0 continuous_const
  have h3 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | |p 1| < (p 0) ^ 2} :=
    isOpen_lt hc1.abs (hc0.pow 2)
  rw [show quadraticCusp =
      ({p : EuclideanSpace ℝ (Fin 2) | 0 < p 0} ∩
        {p : EuclideanSpace ℝ (Fin 2) | p 0 < 1}) ∩
        {p : EuclideanSpace ℝ (Fin 2) | |p 1| < (p 0) ^ 2} by ext p; simp [and_assoc]]
  exact (h1.inter h2).inter h3

/-- The planar quadratic cusp `quadraticCusp` is nonempty. -/
theorem nonempty_quadraticCusp : quadraticCusp.Nonempty := by
  refine ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), ?_⟩
  rw [mem_quadraticCusp_iff]
  simp only [PiLp.single_apply, ↓reduceIte, Fin.one_eq_zero_iff]
  norm_num

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` lies on `frontier quadraticCusp`. -/
theorem zero_mem_frontier_quadraticCusp :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier quadraticCusp := by
  rw [isOpen_quadraticCusp.frontier_eq]
  refine ⟨Metric.mem_closure_iff.mpr fun r hr ↦ ?_, by simp⟩
  set t : ℝ := min (r / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hr) (by norm_num)
  have ht_lt_r : t < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨EuclideanSpace.single 0 t, by simp [ht_pos, ht_lt_one], ?_⟩
  rw [dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg ht_pos.le]
  exact ht_lt_r

/-- At the cusp tip `0 ∈ frontier quadraticCusp`, for every acute angle `θ' ∈ (0, π / 2)` and
radius `ε' > 0`, no unit vector `u` satisfies `puncturedTruncatedCone 0 u θ' ε' ⊆ quadraticCusp`. -/
theorem not_exists_puncturedTruncatedCone_zero_subset_quadraticCusp
    {θ' ε' : ℝ} (hθ' : θ' ∈ Set.Ioo 0 (Real.pi / 2)) (hε' : 0 < ε') :
    ¬ ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧
        puncturedTruncatedCone 0 u θ' ε' ⊆ quadraticCusp := by
  rintro ⟨u, hu, hsub⟩
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hnorm : ‖u‖ ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    rwa [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), one_pow] at hnorm
  have hcos_lt_one : Real.cos θ' < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ'.1.le, by linarith [Real.pi_pos, hθ'.2]⟩ hθ'.1
  have haxial :
      ∀ {t : ℝ}, 0 < t → t < ε' → t • u ∈ puncturedTruncatedCone 0 u θ' ε' := by
    intro t ht_pos ht_lt_ε
    rw [mem_puncturedTruncatedCone_iff, sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le,
      hu, mul_one, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    exact ⟨ht_pos, ht_lt_ε, mul_lt_of_lt_one_right ht_pos hcos_lt_one⟩
  by_cases hu1 : u 1 ≠ 0
  · set t : ℝ := min (ε' / 2) (|u 1| / 2)
    have hu1_pos : 0 < |u 1| := abs_pos.mpr hu1
    have ht_pos : 0 < t := lt_min (half_pos hε') (half_pos hu1_pos)
    have ht_lt_ε : t < ε' := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε')
    have ht_lt_u1 : t < |u 1| := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hu1_pos)
    have hmem_cusp := (mem_quadraticCusp_iff.mp (hsub (haxial ht_pos ht_lt_ε))).2.2
    change |t * u 1| < (t * u 0) ^ 2 at hmem_cusp
    rw [abs_mul, abs_of_pos ht_pos] at hmem_cusp
    have ht_sq : t * |u 1| < t ^ 2 := by nlinarith [ht_pos, sq_nonneg (u 1), hu_sq]
    nlinarith [ht_pos, ht_lt_u1]
  · push Not at hu1
    rcases sq_eq_one_iff.mp (by nlinarith : u 0 ^ 2 = 1) with hu0 | hu0
    · set α : ℝ := θ' / 2
      have hα_pos : 0 < α := half_pos hθ'.1
      have hα_lt_θ : α < θ' := half_lt_self hθ'.1
      have hsin_pos : 0 < Real.sin α :=
        Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos, hθ'.2, hα_lt_θ])
      set t : ℝ := min (ε' / 2) (Real.sin α / 2)
      have ht_pos : 0 < t := lt_min (half_pos hε') (half_pos hsin_pos)
      have ht_lt_ε : t < ε' := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε')
      have ht_lt_sin : t < Real.sin α := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hsin_pos)
      let v : EuclideanSpace ℝ (Fin 2) :=
        (Real.cos α) • EuclideanSpace.single 0 1 + (Real.sin α) • EuclideanSpace.single 1 1
      have hv0 : v 0 = Real.cos α := by simp [v]
      have hv1 : v 1 = Real.sin α := by simp [v]
      have hv_norm : ‖v‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hv0, hv1]
        simp only [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]
      have huv_inner : ⟪u, v⟫_ℝ = Real.cos α := by
        rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply]
        simp [hu0, hu1, hv0, hv1]
      have hcos_lt : Real.cos θ' < Real.cos α :=
        Real.strictAntiOn_cos ⟨hα_pos.le, by linarith [Real.pi_pos, hθ'.2, hα_lt_θ]⟩
          ⟨hθ'.1.le, by linarith [Real.pi_pos, hθ'.2]⟩ hα_lt_θ
      have hmem_cone : t • v ∈ puncturedTruncatedCone 0 u θ' ε' := by
        rw [mem_puncturedTruncatedCone_iff, sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le,
          hv_norm, mul_one, real_inner_smul_right, huv_inner]
        exact ⟨ht_pos, ht_lt_ε, mul_lt_mul_of_pos_left hcos_lt ht_pos⟩
      have hmem_cusp := (mem_quadraticCusp_iff.mp (hsub hmem_cone)).2.2
      rw [show (t • v) 0 = t * Real.cos α by simp [hv0],
        show (t • v) 1 = t * Real.sin α by simp [hv1],
        abs_of_pos (mul_pos ht_pos hsin_pos)] at hmem_cusp
      have ht_sq : t * Real.sin α < t ^ 2 := by nlinarith [ht_pos, Real.cos_sq_le_one α]
      nlinarith [ht_pos, ht_lt_sin]
    · have hmem_cusp :=
        (mem_quadraticCusp_iff.mp (hsub (haxial (half_pos hε') (half_lt_self hε')))).1
      change 0 < (ε' / 2) * u 0 at hmem_cusp
      rw [hu0] at hmem_cusp; linarith

/-- The planar quadratic cusp `quadraticCusp` fails `HasUniformConeProperty quadraticCusp θ' ε'`
for all `θ' ∈ (0, π / 2)` and `ε' > 0`. -/
theorem not_hasUniformConeProperty_quadraticCusp_of_mem_Ioo
    {θ' ε' : ℝ} (hθ' : θ' ∈ Set.Ioo 0 (Real.pi / 2)) (hε' : 0 < ε') :
    ¬ HasUniformConeProperty quadraticCusp θ' ε' := fun hcone ↦
  let ⟨u, hu, hball_cone⟩ := hcone.exists_unit_cone zero_mem_frontier_quadraticCusp
  not_exists_puncturedTruncatedCone_zero_subset_quadraticCusp hθ' hε'
    ⟨u, hu, hball_cone 0
      ⟨frontier_subset_closure zero_mem_frontier_quadraticCusp, Metric.mem_ball_self hε'⟩⟩

/-- Unconditionally over all real parameters `θ' ε' : ℝ`, `quadraticCusp` fails
`HasUniformConeProperty quadraticCusp θ' ε'`. -/
theorem not_hasUniformConeProperty_quadraticCusp (θ' ε' : ℝ) :
    ¬ HasUniformConeProperty quadraticCusp θ' ε' := fun h ↦
  not_hasUniformConeProperty_quadraticCusp_of_mem_Ioo h.angle_mem_Ioo h.radius_pos h

end QuadraticCusp

section ConvexConeAndHausdorff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Convex-domain inner-ball cone bound: if `Ω ⊆ V` is open and convex, contains an open ball
`Metric.ball x₀ r ⊆ Ω` (`r > 0`), and `closure Ω` has diameter bounded by `D > 0`
(`∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D`), then `Ω` satisfies the uniform
`(Real.arctan (r / (2 * D)), r / 2)`-cone property. -/
theorem hasUniformConeProperty_of_isOpen_convex_ball_subset_diam
    {Ω : Set V} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {x₀ : V} {r D : ℝ}
    (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ Ω) (hD : 0 < D)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D) :
    HasUniformConeProperty Ω (Real.arctan (r / (2 * D))) (r / 2) := by
  set θ : ℝ := Real.arctan (r / (2 * D))
  have hθ_pos : 0 < θ := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (div_pos hr (mul_pos zero_lt_two hD))
  have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  refine ⟨hθ_pos, hθ_lt, half_pos hr, fun y hy ↦ ?_⟩
  have hy_not_mem : y ∉ Ω := (hΩ_open.frontier_eq ▸ hy).2
  set L : ℝ := ‖x₀ - y‖
  have hr_le_L : r ≤ L := by
    by_contra! hlt
    exact hy_not_mem (hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev, L] using hlt))
  have hL_pos : 0 < L := hr.trans_le hr_le_L
  have hL_le_D : L ≤ D :=
    hdiam x₀ (subset_closure (hball (Metric.mem_ball_self hr))) y (frontier_subset_closure hy)
  set u : V := L⁻¹ • (x₀ - y)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
  refine ⟨u, hu, fun x ⟨hx_cl, hx_ball⟩ z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx_ball
  rcases mem_puncturedTruncatedCone_iff.mp hz with ⟨_, hv_lt, hv_cone⟩
  set v : V := z - x
  obtain ⟨hinner_pos, horth_lt⟩ := (norm_mul_cos_lt_inner_iff hu ⟨hθ_pos, hθ_lt⟩ v).mp hv_cone
  rw [Real.tan_arctan] at horth_lt
  set s : ℝ := ⟪u, v⟫_ℝ / L
  have hs_pos : 0 < s := div_pos hinner_pos hL_pos
  have hinner_le : ⟪u, v⟫_ℝ ≤ ‖v‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm u v).trans_eq (by rw [hu, one_mul]))
  have hs_lt_one : s < 1 := (div_lt_one hL_pos).mpr (by linarith [hv_lt, hr_le_L])
  set w : V := x + s⁻¹ • v
  have hw_decomp : w - (x + L • u) = s⁻¹ • orthComplProj u v := by
    have hv_split := inner_smul_add_orthComplProj_of_norm_eq_one hu v
    have hsLu : s⁻¹ • (⟪u, v⟫_ℝ • u) = L • u := by
      rw [smul_smul]; congr 1
      have hinner_ne : ⟪u, v⟫_ℝ ≠ 0 := hinner_pos.ne'
      dsimp [s]; field_simp
    calc
      w - (x + L • u) = s⁻¹ • v - L • u := by simp [w, add_sub_add_left_eq_sub]
      _ = s⁻¹ • (⟪u, v⟫_ℝ • u + orthComplProj u v) - L • u := by rw [hv_split]
      _ = s⁻¹ • orthComplProj u v := by rw [smul_add, hsLu, add_sub_cancel_left]
  have hw_sub_x₀ : w - x₀ = (w - (x + L • u)) + (x - y) := by
    rw [show L • u = x₀ - y by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]]
    abel
  have hnorm_orth : ‖w - (x + L • u)‖ < r / 2 := by
    rw [hw_decomp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
      show s⁻¹ = L / ⟪u, v⟫_ℝ from inv_div _ _, div_mul_eq_mul_div, div_lt_iff₀ hinner_pos]
    have h1 : L * ‖orthComplProj u v‖ < L * (r / (2 * D) * ⟪u, v⟫_ℝ) :=
      mul_lt_mul_of_pos_left horth_lt hL_pos
    have hLD : L * (r / (2 * D)) ≤ r / 2 := by
      rw [mul_div_assoc' L r (2 * D)]
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL_le_D hr.le)
        (mul_pos zero_lt_two hD).le).trans_eq ?_
      have hD_ne : D ≠ 0 := hD.ne'
      field_simp
    have h2 : L * (r / (2 * D) * ⟪u, v⟫_ℝ) ≤ r / 2 * ⟪u, v⟫_ℝ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hLD hinner_pos.le
    linarith
  have hw_ball : w ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, hw_sub_x₀]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hnorm_orth hx_ball).trans_eq (add_halves r))
  have hw_int : w ∈ interior Ω := hΩ_open.interior_eq.symm ▸ hball hw_ball
  have hz_combo : s • w + (1 - s) • x = z := by
    change s • (x + s⁻¹ • (z - x)) + (1 - s) • x = z
    rw [smul_add, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, sub_smul, one_smul]; abel
  exact interior_subset (hz_combo ▸
    hΩ_conv.combo_interior_closure_mem_interior hw_int hx_cl hs_pos
      (sub_nonneg.mpr hs_lt_one.le) (add_sub_cancel _ _))

/-- Every open ball `Metric.ball x₀ r` (`r > 0`) in a real inner product space `V` satisfies
`HasUniformConeProperty (Metric.ball x₀ r) (Real.arctan (1 / 4)) (r / 2)`. -/
theorem hasUniformConeProperty_ball (x₀ : V) {r : ℝ} (hr : 0 < r) :
    HasUniformConeProperty (Metric.ball x₀ r) (Real.arctan (1 / 4)) (r / 2) := by
  have hdiam :
      ∀ x ∈ closure (Metric.ball x₀ r), ∀ y ∈ closure (Metric.ball x₀ r), ‖x - y‖ ≤ 2 * r := by
    intro x hx y hy
    have hx' : ‖x - x₀‖ ≤ r :=
      dist_eq_norm x x₀ ▸ Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
    have hy' : ‖y - x₀‖ ≤ r :=
      dist_eq_norm y x₀ ▸ Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hy)
    exact (sub_sub_sub_cancel_right x y x₀ ▸ norm_sub_le (x - x₀) (y - x₀)).trans
      ((add_le_add hx' hy').trans_eq (two_mul r).symm)
  have hcone :=
    hasUniformConeProperty_of_isOpen_convex_ball_subset_diam
      Metric.isOpen_ball (convex_ball x₀ r) hr Set.Subset.rfl (mul_pos zero_lt_two hr) hdiam
  rwa [show r / (2 * (2 * r)) = 1 / 4 by have hr_ne : r ≠ 0 := hr.ne'; field_simp; norm_num]
    at hcone

private lemma infEDist_frontier_le_of_hausdorffEDist_lt
    {A B : Set V} (hA_open : IsOpen A) {θ ε η : ℝ}
    (hA_cone : HasUniformConeProperty A θ ε) (hη_pos : 0 < η)
    (hη_lt : η < (ε / 2) * Real.sin θ)
    (hAB_lt : Metric.hausdorffEDist A B < ENNReal.ofReal η)
    {y : V} (hy : y ∈ frontier A) :
    Metric.infEDist y (frontier B) ≤ ENNReal.ofReal ((2 / Real.sin θ) * η) := by
  have hθ_mem := hA_cone.angle_mem_Ioo
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_one_of_mem_Ioo_pi_div_two hθ_mem
  obtain ⟨u, hu, hcone_y⟩ := hA_cone.exists_unit_cone hy
  set r : ℝ := (2 / Real.sin θ) * η
  have hr_pos : 0 < r := mul_pos (div_pos zero_lt_two hsin_pos) hη_pos
  have hr_lt_ε : r < ε := by
    change (2 / Real.sin θ) * η < ε; rw [div_mul_eq_mul_div, div_lt_iff₀ hsin_pos]; linarith
  have hr_sin : (r / 2) * Real.sin θ = η := by
    change ((2 / Real.sin θ) * η / 2) * Real.sin θ = η; field_simp [hsin_pos.ne']
  obtain ⟨hin, hout⟩ :=
    ball_axial_inclusions_of_cone hA_open hy hu hθ_mem ⟨hr_pos, hr_lt_ε.le⟩ hcone_y
  rw [hr_sin] at hin hout
  set p_plus : V := y + (r / 2) • u
  set p_minus : V := y - (r / 2) • u
  obtain ⟨q_plus, hq_plus_mem, hq_edist⟩ :=
    Metric.exists_edist_lt_of_hausdorffEDist_lt (hin (Metric.mem_ball_self hη_pos)).1 hAB_lt
  have hq_dist : ‖q_plus - p_plus‖ < η := by
    rw [edist_dist, dist_comm, dist_eq_norm] at hq_edist
    exact (ENNReal.ofReal_lt_ofReal_iff hη_pos).mp hq_edist
  have hq_sub_y : ‖q_plus - y‖ < r := by
    have hsplit : q_plus - y = (q_plus - p_plus) + (r / 2) • u := by
      change q_plus - y = (q_plus - (y + (r / 2) • u)) + (r / 2) • u; abel
    have hnh : ‖(r / 2) • u‖ = r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le, hu, mul_one]
    exact (hsplit ▸ norm_add_le _ _).trans_lt (by nlinarith [hq_dist, hnh, hr_sin, hr_pos, hsin_lt])
  have hp_minus_notMem : p_minus ∉ B := fun hpB ↦ by
    have hBA_lt : Metric.hausdorffEDist B A < ENNReal.ofReal η := by
      rwa [Metric.hausdorffEDist_comm]
    obtain ⟨a, haA, ha_edist⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hpB hBA_lt
    have ha_ball : a ∈ Metric.ball p_minus η := by
      rwa [Metric.mem_ball, dist_comm, ← ENNReal.ofReal_lt_ofReal_iff hη_pos, ← edist_dist]
    exact (hout ha_ball).1 (subset_closure haA)
  have hp_minus_sub_y : ‖p_minus - y‖ < r := by
    rw [show p_minus - y = -((r / 2) • u) by change (y - (r / 2) • u) - y = -((r / 2) • u); abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le, hu, mul_one]
    linarith
  obtain ⟨t, ht, hfr⟩ := exists_mem_Icc_line_mem_frontier hq_plus_mem hp_minus_notMem
  set z : V := (1 - t) • q_plus + t • p_minus
  have hz_sub_y : ‖z - y‖ < r := by
    have hconv : z - y = (1 - t) • (q_plus - y) + t • (p_minus - y) := by
      symm; rw [sub_smul, one_smul, smul_sub, smul_sub]
      change q_plus - y - (t • q_plus - t • y) + (t • p_minus - t • y) =
        (1 - t) • q_plus + t • p_minus - y
      rw [sub_smul, one_smul]; abel
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [hconv]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa using hq_sub_y
    · exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hq_sub_y.le ht1)
        (mul_lt_mul_of_pos_left hp_minus_sub_y ht_pos)).trans_eq (by ring)
  exact (Metric.infEDist_le_edist_of_mem hfr).trans
    (by rw [edist_dist, dist_eq_norm, norm_sub_rev]; exact ENNReal.ofReal_le_ofReal hz_sub_y.le)

/-- Quantitative Hausdorff boundary control under the uniform `(θ, ε)`-cone property: if `Ω₁` and
`Ω₂` are open subsets of `V` both satisfying `HasUniformConeProperty · θ ε` and
`Metric.hausdorffEDist Ω₁ Ω₂ < ENNReal.ofReal ((ε / 2) * Real.sin θ)`, then
`Metric.hausdorffEDist (frontier Ω₁) (frontier Ω₂) ≤
  ENNReal.ofReal (2 / Real.sin θ) * Metric.hausdorffEDist Ω₁ Ω₂`. -/
theorem hausdorffEDist_frontier_le_of_hasUniformConeProperty
    {Ω₁ Ω₂ : Set V} (hΩ₁_open : IsOpen Ω₁) (hΩ₂_open : IsOpen Ω₂)
    {θ ε : ℝ} (hΩ₁ : HasUniformConeProperty Ω₁ θ ε) (hΩ₂ : HasUniformConeProperty Ω₂ θ ε)
    (hhd : Metric.hausdorffEDist Ω₁ Ω₂ < ENNReal.ofReal ((ε / 2) * Real.sin θ)) :
    Metric.hausdorffEDist (frontier Ω₁) (frontier Ω₂) ≤
      ENNReal.ofReal (2 / Real.sin θ) * Metric.hausdorffEDist Ω₁ Ω₂ := by
  obtain ⟨hsin_pos, -⟩ := sin_pos_and_lt_one_of_mem_Ioo_pi_div_two hΩ₁.angle_mem_Ioo
  set d_val : ℝ := (Metric.hausdorffEDist Ω₁ Ω₂).toReal
  have hd_nonneg : 0 ≤ d_val := ENNReal.toReal_nonneg
  have hofReal_d : ENNReal.ofReal d_val = Metric.hausdorffEDist Ω₁ Ω₂ :=
    ENNReal.ofReal_toReal hhd.ne_top
  have hd_lt : d_val < (ε / 2) * Real.sin θ :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos (half_pos hΩ₁.radius_pos) hsin_pos)).mp
      (hofReal_d.symm ▸ hhd)
  rw [← hofReal_d, ← ENNReal.ofReal_mul (div_nonneg zero_le_two hsin_pos.le)]
  have hle_of_forall :
      ∀ {A B : Set V}, IsOpen A → HasUniformConeProperty A θ ε →
        Metric.hausdorffEDist A B = ENNReal.ofReal d_val →
        ∀ y ∈ frontier A,
          Metric.infEDist y (frontier B) ≤ ENNReal.ofReal ((2 / Real.sin θ) * d_val) := by
    intro A B hA_open hA_cone hAB_eq y hy
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδ_real : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    set δ' : ℝ := min ((ε / 2) * Real.sin θ - d_val) ((Real.sin θ / 2) * (δ : ℝ))
    have hδ'_pos : 0 < δ' := lt_min (sub_pos.mpr hd_lt) (mul_pos (half_pos hsin_pos) hδ_real)
    have hδ'_le_gap : δ' ≤ (ε / 2) * Real.sin θ - d_val := min_le_left _ _
    have hδ'_le_δ : δ' ≤ (Real.sin θ / 2) * (δ : ℝ) := min_le_right _ _
    set η : ℝ := d_val + δ' / 2
    have hη_def : η = d_val + δ' / 2 := rfl
    have hη_pos : 0 < η := by linarith [hd_nonneg, hδ'_pos, hη_def]
    have hη_lt : η < (ε / 2) * Real.sin θ := by linarith [hδ'_pos, hδ'_le_gap, hη_def]
    have hAB_lt : Metric.hausdorffEDist A B < ENNReal.ofReal η :=
      hAB_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr (by linarith [hδ'_pos, hη_def])
    have step := infEDist_frontier_le_of_hausdorffEDist_lt hA_open hA_cone hη_pos hη_lt hAB_lt hy
    have hsplit_η :
        ENNReal.ofReal ((2 / Real.sin θ) * η) =
          ENNReal.ofReal ((2 / Real.sin θ) * d_val) +
            ENNReal.ofReal ((2 / Real.sin θ) * (δ' / 2)) := by
      rw [show (2 / Real.sin θ) * η = (2 / Real.sin θ) * d_val + (2 / Real.sin θ) * (δ' / 2) by
        rw [hη_def]; ring, ENNReal.ofReal_add (by positivity) (by positivity)]
    have hterm_le : ENNReal.ofReal ((2 / Real.sin θ) * (δ' / 2)) ≤ (δ : ℝ≥0∞) := by
      have h1 :
          (2 / Real.sin θ) * (δ' / 2) ≤
            (2 / Real.sin θ) * (((Real.sin θ / 2) * (δ : ℝ)) / 2) := by gcongr
      have h2 :
          (2 / Real.sin θ) * (((Real.sin θ / 2) * (δ : ℝ)) / 2) = (δ : ℝ) / 2 := by
        field_simp [hsin_pos.ne']
      exact (ENNReal.ofReal_le_ofReal (by linarith [h1, h2, hδ_real])).trans_eq
        ENNReal.ofReal_coe_nnreal
    exact step.trans (hsplit_η.trans_le (add_le_add_right hterm_le _))
  refine Metric.hausdorffEDist_le_of_infEDist (hle_of_forall hΩ₁_open hΩ₁ hofReal_d.symm) ?_
  exact hle_of_forall hΩ₂_open hΩ₂ (Metric.hausdorffEDist_comm.trans hofReal_d.symm)

end ConvexConeAndHausdorff

section EuclideanFinTwoWitnesses

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: there exist a nonempty proper open
subset `Ω ⊆ EuclideanSpace ℝ (Fin 2)` with nonempty frontier and parameters `θ, ε` satisfying
`HasUniformConeProperty Ω θ ε` and `TopologicalSpace.IsRegularOpen Ω`. -/
theorem exists_hasUniformConeProperty_euclideanSpace_fin_two :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (θ ε : ℝ),
      IsOpen Ω ∧ Ω.Nonempty ∧ (frontier Ω).Nonempty ∧
        HasUniformConeProperty Ω θ ε ∧ TopologicalSpace.IsRegularOpen Ω := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hcone : HasUniformConeProperty Ω (Real.arctan (1 / 4)) (1 / 2) := by
    simpa [Ω] using
      hasUniformConeProperty_ball (0 : EuclideanSpace ℝ (Fin 2)) (r := 1) zero_lt_one
  have he₀_fr : EuclideanSpace.single 0 (1 : ℝ) ∈ frontier Ω := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right, PiLp.norm_single]
    norm_num
  exact ⟨Ω, Real.arctan (1 / 4), 1 / 2, Metric.isOpen_ball, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    ⟨EuclideanSpace.single 0 1, he₀_fr⟩, hcone,
    isRegularOpen_of_isOpen_of_hasUniformConeProperty Metric.isOpen_ball hcone⟩

/-- Negative non-tautology witness on `EuclideanSpace ℝ (Fin 2)`: there exists a nonempty open
subset `Ω ⊆ EuclideanSpace ℝ (Fin 2)` with nonempty frontier failing
`HasUniformConeProperty Ω θ ε` for all `θ, ε : ℝ`. -/
theorem exists_not_hasUniformConeProperty_euclideanSpace_fin_two :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen Ω ∧ Ω.Nonempty ∧ (frontier Ω).Nonempty ∧
        ∀ θ ε : ℝ, ¬ HasUniformConeProperty Ω θ ε :=
  ⟨quadraticCusp, isOpen_quadraticCusp, nonempty_quadraticCusp,
    ⟨0, zero_mem_frontier_quadraticCusp⟩, not_hasUniformConeProperty_quadraticCusp⟩

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` simultaneously satisfying all
hypotheses (with distinct domains, distinct frontiers, and strictly positive extended Hausdorff
distance) and the quantitative boundary bound of
`hausdorffEDist_frontier_le_of_hasUniformConeProperty`. -/
theorem exists_hausdorffEDist_frontier_witness_euclideanSpace_fin_two :
    ∃ (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) (θ ε : ℝ),
      IsOpen Ω₁ ∧ IsOpen Ω₂ ∧ frontier Ω₁ ≠ frontier Ω₂ ∧
        HasUniformConeProperty Ω₁ θ ε ∧ HasUniformConeProperty Ω₂ θ ε ∧
        0 < Metric.hausdorffEDist Ω₁ Ω₂ ∧
        Metric.hausdorffEDist Ω₁ Ω₂ < ENNReal.ofReal ((ε / 2) * Real.sin θ) ∧
        Metric.hausdorffEDist (frontier Ω₁) (frontier Ω₂) ≤
          ENNReal.ofReal (2 / Real.sin θ) * Metric.hausdorffEDist Ω₁ Ω₂ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let c : EuclideanSpace ℝ (Fin 2) := (1 / 20 : ℝ) • e₀
  let Ω₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball c 1
  let θ : ℝ := Real.arctan (1 / 4)
  let ε : ℝ := 1 / 2
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hc_norm : ‖c‖ = 1 / 20 := by rw [norm_smul, he₀_norm]; norm_num
  have hcone₁ : HasUniformConeProperty Ω₁ θ ε := by
    simpa [Ω₁, θ, ε] using
      hasUniformConeProperty_ball (0 : EuclideanSpace ℝ (Fin 2)) (r := 1) zero_lt_one
  have hcone₂ : HasUniformConeProperty Ω₂ θ ε := by
    simpa [Ω₂, θ, ε] using hasUniformConeProperty_ball c (r := 1) zero_lt_one
  have hfr_ne : frontier Ω₁ ≠ frontier Ω₂ := by
    have he₀_fr₁ : e₀ ∈ frontier Ω₁ := by
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
        dist_zero_right, he₀_norm]
    have he₀_not_fr₂ : e₀ ∉ frontier Ω₂ := by
      rw [frontier_ball c one_ne_zero, Metric.mem_sphere, dist_eq_norm]
      have hsub : e₀ - c = (19 / 20 : ℝ) • e₀ := by
        rw [← one_smul ℝ e₀, ← sub_smul, one_smul]; congr 1; norm_num
      rw [hsub, norm_smul, he₀_norm]; norm_num
    exact fun heq ↦ he₀_not_fr₂ (heq ▸ he₀_fr₁)
  have hhd_pos : 0 < Metric.hausdorffEDist Ω₁ Ω₂ := by
    rw [pos_iff_ne_zero]
    intro hzero
    rw [Metric.hausdorffEDist_zero_iff_closure_eq_closure,
      closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
      closure_ball c one_ne_zero] at hzero
    have hneg_mem : -e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simp [he₀_norm]
    rw [hzero, Metric.mem_closedBall, dist_eq_norm] at hneg_mem
    have hsub : -e₀ - c = (-21 / 20 : ℝ) • e₀ := by
      calc
        -e₀ - c = (-1 : ℝ) • e₀ - (1 / 20 : ℝ) • e₀ := by rw [neg_one_smul]
        _ = ((-1 : ℝ) - 1 / 20) • e₀ := (sub_smul (-1) (1 / 20) e₀).symm
        _ = (-21 / 20 : ℝ) • e₀ := by norm_num
    rw [hsub, norm_smul, he₀_norm] at hneg_mem
    norm_num at hneg_mem
  have hhd_le : Metric.hausdorffEDist Ω₁ Ω₂ ≤ ENNReal.ofReal (1 / 20) := by
    rw [← hc_norm]
    refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
    · intro x hx
      refine ⟨x + c, by simpa [Ω₁, Ω₂, Metric.mem_ball, dist_eq_norm] using hx, ?_⟩
      rw [edist_dist, dist_eq_norm, show x - (x + c) = -c by abel, norm_neg]
    · intro y hy
      refine ⟨y - c, by simpa [Ω₁, Ω₂, Metric.mem_ball, dist_eq_norm] using hy, ?_⟩
      rw [edist_dist, dist_eq_norm, show y - (y - c) = c by abel]
  have hthresh_real : (1 / 20 : ℝ) < (ε / 2) * Real.sin θ := by
    rw [show Real.sin θ = (1 / 4) / √(1 + (1 / 4 : ℝ) ^ 2) by dsimp [θ]; rw [Real.sin_arctan]]
    have hsqrt : √(1 + (1 / 4 : ℝ) ^ 2) < 5 / 4 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hdiv : (1 / 4 : ℝ) / (5 / 4) < (1 / 4) / √(1 + (1 / 4 : ℝ) ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hsqrt
    have heps : ε / 2 = 1 / 4 := by dsimp [ε]; norm_num
    rw [heps]; linarith
  have hhd_lt : Metric.hausdorffEDist Ω₁ Ω₂ < ENNReal.ofReal ((ε / 2) * Real.sin θ) :=
    lt_of_le_of_lt hhd_le
      ((ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) hthresh_real)).mpr hthresh_real)
  exact ⟨Ω₁, Ω₂, θ, ε, Metric.isOpen_ball, Metric.isOpen_ball, hfr_ne, hcone₁, hcone₂,
    hhd_pos, hhd_lt,
    hausdorffEDist_frontier_le_of_hasUniformConeProperty
      Metric.isOpen_ball Metric.isOpen_ball hcone₁ hcone₂ hhd_lt⟩

end EuclideanFinTwoWitnesses

end EuclideanGeometry
