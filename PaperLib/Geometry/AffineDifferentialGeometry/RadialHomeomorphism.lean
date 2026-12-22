module

public import PaperLib.Geometry.AffineDifferentialGeometry.SharpCone
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Minkowski Radial Homeomorphisms and Projectivized Cone Topology

Radial Minkowski-gauge homeomorphisms on bounded convex neighborhoods of the origin in real normed
vector spaces, together with affine cross-section homeomorphisms, Euclidean model identifications,
and contractibility of projectivized sharp open convex cones.

## Main definitions

- `radialGaugeMap`, `radialGaugeInv`, `radialGaugeHomeomorph`: global radial Minkowski-gauge
  homeomorphism `E ≃ₜ E` normalizing the Minkowski functional `gauge K` to the norm.
- `interiorHomeomorphUnitBall`, `interiorHomeomorphSpace`, `closureHomeomorphClosedUnitBall`,
  `frontierHomeomorphUnitSphere`: radial homeomorphisms identifying `interior K`, `closure K`, and
  `frontier K` with `Metric.ball 0 1`, `E`, `Metric.closedBall 0 1`, and `Metric.sphere 0 1`.
- `IsSharpConvexCone.coneCrossSectionHomeomorphProjectivizeCone`,
  `IsSharpConvexCone.closureConeCrossSectionHomeomorphProjectivizeClosureCone`,
  `IsSharpConvexCone.frontierConeCrossSectionHomeomorphProjectivizeFrontierCone`: radial
  projectivization homeomorphisms from affine hyperplane cross-sections onto `projectivizeCone C`,
  `projectivizeClosureCone C`, and `projectivizeFrontierCone C`.

## Main results

- `exists_gauge_bounds_of_isVonNBounded`, `lipschitzWith_gauge_of_ball_subset`,
  `exists_lipschitzWith_gauge`, `continuous_radialGaugeMap`, `continuous_radialGaugeInv`,
  `image_interior_radialGaugeHomeomorph`, `image_closure_radialGaugeHomeomorph`,
  `image_frontier_radialGaugeHomeomorph`.
- `IsSharpConvexCone.nonempty_projectivizeCone_homeomorph_euclideanSpace`,
  `IsSharpConvexCone.nonempty_projectivizeCone_homeomorph_unitBall`,
  `IsSharpConvexCone.nonempty_projectivizeClosureCone_homeomorph_closedUnitBall`,
  `IsSharpConvexCone.nonempty_closure_projectivizeCone_homeomorph_closedUnitBall`,
  `IsSharpConvexCone.nonempty_projectivizeFrontierCone_homeomorph_unitSphere`,
  `IsSharpConvexCone.nonempty_frontier_projectivizeCone_homeomorph_unitSphere`.
- `IsSharpConvexCone.contractibleSpace_projectivizeCone`,
  `IsSharpConvexCone.contractibleSpace_projectivizeClosureCone`,
  `IsSharpConvexCone.contractibleSpace_closure_projectivizeCone`.
-/

@[expose] public section

namespace TauCeti

/-! ### Minkowski gauge radial homeomorphisms -/

section GaugeRadialHomeomorphisms

open Bornology Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For any bounded neighborhood `K` of `0` in a real normed vector space `E`, there exist radii
`0 < r ≤ R` such that `R⁻¹ * ‖x‖ ≤ gauge K x ≤ r⁻¹ * ‖x‖` for all `x : E`. -/
theorem exists_gauge_bounds_of_isVonNBounded {K : Set E} (hb : IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ ∀ x : E, R⁻¹ * ‖x‖ ≤ gauge K x ∧ gauge K x ≤ r⁻¹ * ‖x‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h₀
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp
    ((NormedSpace.isVonNBounded_iff ℝ).mp hb)
  let R : ℝ := max r R₀
  have hR_pos : 0 < R := lt_of_lt_of_le hr (le_max_left r R₀)
  have hsubR : K ⊆ closedBall (0 : E) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_right r R₀))
  refine ⟨r, R, hr, le_max_left r R₀, fun x ↦ ⟨?_, ?_⟩⟩
  · have hle := le_gauge_of_subset_closedBall (absorbent_nhds_zero h₀) hR_pos.le hsubR (x := x)
    rwa [div_eq_inv_mul] at hle
  · have hle := mul_gauge_le_norm hball (x := x)
    exact (le_inv_mul_iff₀ hr).mpr hle

/-- If `K` is convex and contains `Metric.ball 0 r` with `0 < r`, then `gauge K` is globally
`r⁻¹`-Lipschitz on `E`. -/
theorem lipschitzWith_gauge_of_ball_subset {K : Set E} (hc : Convex ℝ K) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : E) r ⊆ K) :
    LipschitzWith ⟨r⁻¹, inv_nonneg.mpr hr.le⟩ (gauge K) := by
  have habs : Absorbent ℝ K := absorbent_nhds_zero (Metric.mem_nhds_iff.mpr ⟨r, hr, hball⟩)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hstep : ∀ u v : E, gauge K u - gauge K v ≤ r⁻¹ * ‖u - v‖ := fun u v ↦ by
    have hadd := gauge_add_le hc habs v (u - v)
    rw [add_sub_cancel] at hadd
    have hbd : gauge K (u - v) ≤ r⁻¹ * ‖u - v‖ := (le_inv_mul_iff₀ hr).mpr (mul_gauge_le_norm hball)
    linarith
  rw [Real.dist_eq, dist_eq_norm]
  change |gauge K x - gauge K y| ≤ r⁻¹ * ‖x - y‖
  rw [abs_le]
  exact ⟨by have := hstep y x; rw [norm_sub_rev] at this; linarith, hstep x y⟩

/-- The Minkowski gauge of any convex neighborhood `K` of `0` is globally Lipschitz continuous. -/
theorem exists_lipschitzWith_gauge {K : Set E} (hc : Convex ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) :
    ∃ L : NNReal, LipschitzWith L (gauge K) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h₀
  exact ⟨⟨r⁻¹, inv_nonneg.mpr hr.le⟩, lipschitzWith_gauge_of_ball_subset hc hr hball⟩

/-- Radial Minkowski-gauge map `x ↦ (gauge K x / ‖x‖) • x`, sending `0 ↦ 0` via `0 / 0 = 0` and
rescaling every nonzero ray so that its norm equals `gauge K x`. -/
noncomputable def radialGaugeMap (K : Set E) (x : E) : E :=
  (gauge K x / ‖x‖) • x

/-- Definitional unfolding of `radialGaugeMap K x`. -/
lemma radialGaugeMap_def (K : Set E) (x : E) :
    radialGaugeMap K x = (gauge K x / ‖x‖) • x :=
  rfl

/-- `radialGaugeMap K` sends `0` to `0`. -/
@[simp, grind =]
lemma radialGaugeMap_zero (K : Set E) : radialGaugeMap K 0 = 0 := by
  simp [radialGaugeMap]

/-- Inverse radial Minkowski-gauge map `y ↦ (‖y‖ / gauge K y) • y`, sending `0 ↦ 0` and rescaling
every nonzero vector `y` so that `gauge K` equals `‖y‖`. -/
noncomputable def radialGaugeInv (K : Set E) (y : E) : E :=
  (‖y‖ / gauge K y) • y

/-- Definitional unfolding of `radialGaugeInv K y`. -/
lemma radialGaugeInv_def (K : Set E) (y : E) :
    radialGaugeInv K y = (‖y‖ / gauge K y) • y :=
  rfl

/-- `radialGaugeInv K` sends `0` to `0`. -/
@[simp, grind =]
lemma radialGaugeInv_zero (K : Set E) : radialGaugeInv K 0 = 0 := by
  simp [radialGaugeInv]

/-- The radial Minkowski-gauge map satisfies `‖radialGaugeMap K x‖ = gauge K x` for all `x : E`. -/
@[simp, grind =]
lemma norm_radialGaugeMap (K : Set E) (x : E) :
    ‖radialGaugeMap K x‖ = gauge K x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [radialGaugeMap, norm_smul, Real.norm_of_nonneg (div_nonneg (gauge_nonneg _) hn.le),
      div_mul_cancel₀ _ hn.ne']

/-- On a bounded neighborhood `K` of `0`, `radialGaugeInv K` sends norm to Minkowski gauge. -/
lemma gauge_radialGaugeInv {K : Set E} (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) (y : E) :
    gauge K (radialGaugeInv K y) = ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · have hg_pos : 0 < gauge K y := (gauge_pos (absorbent_nhds_zero h₀) hb).mpr hy0
    rw [radialGaugeInv, gauge_smul_of_nonneg (div_nonneg (norm_nonneg _) hg_pos.le),
      smul_eq_mul, div_mul_cancel₀ _ hg_pos.ne']

/-- `radialGaugeInv K` is a left inverse to `radialGaugeMap K` on bounded neighborhoods of `0`. -/
lemma radialGaugeInv_radialGaugeMap {K : Set E} (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E))
    (x : E) :
    radialGaugeInv K (radialGaugeMap K x) = x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hg_pos : 0 < gauge K x := (gauge_pos (absorbent_nhds_zero h₀) hb).mpr hx0
    have hr_pos : 0 < gauge K x / ‖x‖ := div_pos hg_pos hn
    rw [radialGaugeInv, norm_radialGaugeMap, radialGaugeMap,
      gauge_smul_of_nonneg hr_pos.le, smul_eq_mul, smul_smul]
    have hmul : (gauge K x / (gauge K x / ‖x‖ * gauge K x)) * (gauge K x / ‖x‖) = 1 := by
      field_simp [hn.ne', hg_pos.ne']
    rw [hmul, one_smul]

/-- `radialGaugeInv K` is a right inverse to `radialGaugeMap K` on bounded neighborhoods of `0`. -/
lemma radialGaugeMap_radialGaugeInv {K : Set E} (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E))
    (y : E) :
    radialGaugeMap K (radialGaugeInv K y) = y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hg_pos : 0 < gauge K y := (gauge_pos (absorbent_nhds_zero h₀) hb).mpr hy0
    have hr_pos : 0 < ‖y‖ / gauge K y := div_pos hn hg_pos
    rw [radialGaugeMap, gauge_radialGaugeInv hb h₀, radialGaugeInv, norm_smul,
      Real.norm_of_nonneg hr_pos.le, smul_smul]
    have hmul : (‖y‖ / (‖y‖ / gauge K y * ‖y‖)) * (‖y‖ / gauge K y) = 1 := by
      field_simp [hn.ne', hg_pos.ne']
    rw [hmul, one_smul]

/-- For any convex neighborhood `K` of `0` in a real normed vector space `E`, `radialGaugeMap K` is
continuous on `E`. -/
theorem continuous_radialGaugeMap {K : Set E} (hc : Convex ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) :
    Continuous (radialGaugeMap K) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ContinuousAt, radialGaugeMap_zero]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_gauge_nhds_zero h₀).eventually (gt_mem_nhds hε)] with z hz
    rw [dist_zero_right, norm_radialGaugeMap]
    exact hz
  · exact ((continuousAt_gauge hc h₀).div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hx0)).smul continuousAt_id

/-- For any bounded convex neighborhood `K` of `0` in a real normed vector space `E`,
`radialGaugeInv K` is continuous on `E`. -/
theorem continuous_radialGaugeInv {K : Set E} (hc : Convex ℝ K) (hb : IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) :
    Continuous (radialGaugeInv K) := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [ContinuousAt, radialGaugeInv_zero]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hcomap : ball (0 : E) ε ∈ comap (gauge K) (𝓝 0) := by
      rw [comap_gauge_nhds_zero hb h₀]
      exact ball_mem_nhds 0 hε
    rcases ((nhds_basis_zero_abs_lt ℝ).comap (gauge K)).mem_iff.mp hcomap with ⟨δ, hδ, hsub⟩
    filter_upwards [ball_mem_nhds (0 : E) hδ] with z hz
    rw [dist_zero_right]
    have hg_lt : gauge K (radialGaugeInv K z) < δ := by
      rw [gauge_radialGaugeInv hb h₀]
      simpa [mem_ball_zero_iff] using hz
    have hmem := hsub (by simpa [abs_of_nonneg (gauge_nonneg _)] using hg_lt)
    simpa [mem_ball_zero_iff] using hmem
  · have hg_ne : gauge K y ≠ 0 := ((gauge_pos (absorbent_nhds_zero h₀) hb).mpr hy0).ne'
    exact (continuous_norm.continuousAt.div (continuousAt_gauge hc h₀) hg_ne).smul continuousAt_id

/-- Global radial Minkowski-gauge homeomorphism `E ≃ₜ E` mapping `interior K`, `closure K`, and
`frontier K` onto `Metric.ball 0 1`, `Metric.closedBall 0 1`, and `Metric.sphere 0 1` for any
bounded convex neighborhood `K` of `0`. -/
noncomputable def radialGaugeHomeomorph {K : Set E} (hc : Convex ℝ K) (hb : IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) :
    E ≃ₜ E where
  toFun := radialGaugeMap K
  invFun := radialGaugeInv K
  left_inv := radialGaugeInv_radialGaugeMap hb h₀
  right_inv := radialGaugeMap_radialGaugeInv hb h₀
  continuous_toFun := continuous_radialGaugeMap hc h₀
  continuous_invFun := continuous_radialGaugeInv hc hb h₀

/-- Definitional coercion formula for `radialGaugeHomeomorph`. -/
lemma radialGaugeHomeomorph_def {K : Set E} (hc : Convex ℝ K) (hb : IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) :
    (radialGaugeHomeomorph hc hb h₀ : E → E) = radialGaugeMap K :=
  rfl

/-- Evaluation formula for `radialGaugeHomeomorph`. -/
@[simp, grind =]
lemma radialGaugeHomeomorph_apply {K : Set E} (hc : Convex ℝ K) (hb : IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) (x : E) :
    radialGaugeHomeomorph hc hb h₀ x = radialGaugeMap K x :=
  rfl

/-- Inverse evaluation formula for `radialGaugeHomeomorph`. -/
@[simp, grind =]
lemma radialGaugeHomeomorph_symm_apply {K : Set E} (hc : Convex ℝ K) (hb : IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) (y : E) :
    (radialGaugeHomeomorph hc hb h₀).symm y = radialGaugeInv K y :=
  rfl

/-- `radialGaugeMap K x ∈ Metric.ball 0 1` if and only if `x ∈ interior K`. -/
lemma radialGaugeMap_mem_ball_iff {K : Set E} (hc : Convex ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) {x : E} :
    radialGaugeMap K x ∈ ball (0 : E) 1 ↔ x ∈ interior K := by
  rw [mem_ball_zero_iff, norm_radialGaugeMap, gauge_lt_one_iff_mem_interior hc h₀]

/-- `radialGaugeInv K y ∈ interior K` if and only if `y ∈ Metric.ball 0 1`. -/
lemma radialGaugeInv_mem_interior_iff {K : Set E} (hc : Convex ℝ K) (hb : IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) {y : E} :
    radialGaugeInv K y ∈ interior K ↔ y ∈ ball (0 : E) 1 := by
  rw [← gauge_lt_one_iff_mem_interior hc h₀, gauge_radialGaugeInv hb h₀, mem_ball_zero_iff]

/-- `radialGaugeMap K x ∈ Metric.closedBall 0 1` if and only if `x ∈ closure K`. -/
lemma radialGaugeMap_mem_closedBall_iff {K : Set E} (hc : Convex ℝ K) (h₀ : K ∈ 𝓝 (0 : E))
    {x : E} :
    radialGaugeMap K x ∈ closedBall (0 : E) 1 ↔ x ∈ closure K := by
  rw [mem_closedBall_zero_iff, norm_radialGaugeMap, gauge_le_one_iff_mem_closure hc h₀]

/-- `radialGaugeInv K y ∈ closure K` if and only if `y ∈ Metric.closedBall 0 1`. -/
lemma radialGaugeInv_mem_closure_iff {K : Set E} (hc : Convex ℝ K) (hb : IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) {y : E} :
    radialGaugeInv K y ∈ closure K ↔ y ∈ closedBall (0 : E) 1 := by
  rw [← gauge_le_one_iff_mem_closure hc h₀, gauge_radialGaugeInv hb h₀, mem_closedBall_zero_iff]

/-- `radialGaugeMap K x ∈ Metric.sphere 0 1` if and only if `x ∈ frontier K`. -/
lemma radialGaugeMap_mem_sphere_iff {K : Set E} (hc : Convex ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) {x : E} :
    radialGaugeMap K x ∈ sphere (0 : E) 1 ↔ x ∈ frontier K := by
  rw [mem_sphere_zero_iff_norm, norm_radialGaugeMap, gauge_eq_one_iff_mem_frontier hc h₀]

/-- `radialGaugeInv K y ∈ frontier K` if and only if `y ∈ Metric.sphere 0 1`. -/
lemma radialGaugeInv_mem_frontier_iff {K : Set E} (hc : Convex ℝ K) (hb : IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) {y : E} :
    radialGaugeInv K y ∈ frontier K ↔ y ∈ sphere (0 : E) 1 := by
  rw [← gauge_eq_one_iff_mem_frontier hc h₀, gauge_radialGaugeInv hb h₀, mem_sphere_zero_iff_norm]

/-- `radialGaugeHomeomorph` maps `interior K` onto the open unit ball `Metric.ball 0 1`. -/
theorem image_interior_radialGaugeHomeomorph {K : Set E} (hc : Convex ℝ K)
    (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) :
    radialGaugeHomeomorph hc hb h₀ '' interior K = ball (0 : E) 1 := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (radialGaugeMap_mem_ball_iff hc h₀).mpr hx, fun hy ↦ ?_⟩
  exact ⟨radialGaugeInv K y, (radialGaugeInv_mem_interior_iff hc hb h₀).mpr hy,
    radialGaugeMap_radialGaugeInv hb h₀ y⟩

/-- `radialGaugeHomeomorph` maps `closure K` onto the closed unit ball `Metric.closedBall 0 1`. -/
theorem image_closure_radialGaugeHomeomorph {K : Set E} (hc : Convex ℝ K)
    (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) :
    radialGaugeHomeomorph hc hb h₀ '' closure K = closedBall (0 : E) 1 := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (radialGaugeMap_mem_closedBall_iff hc h₀).mpr hx, fun hy ↦ ?_⟩
  exact ⟨radialGaugeInv K y, (radialGaugeInv_mem_closure_iff hc hb h₀).mpr hy,
    radialGaugeMap_radialGaugeInv hb h₀ y⟩

/-- `radialGaugeHomeomorph` maps `frontier K` onto the unit sphere `Metric.sphere 0 1`. -/
theorem image_frontier_radialGaugeHomeomorph {K : Set E} (hc : Convex ℝ K)
    (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) :
    radialGaugeHomeomorph hc hb h₀ '' frontier K = sphere (0 : E) 1 := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (radialGaugeMap_mem_sphere_iff hc h₀).mpr hx, fun hy ↦ ?_⟩
  exact ⟨radialGaugeInv K y, (radialGaugeInv_mem_frontier_iff hc hb h₀).mpr hy,
    radialGaugeMap_radialGaugeInv hb h₀ y⟩

/-- Explicit Minkowski-gauge radial homeomorphism `interior K ≃ₜ Metric.ball (0 : E) 1` for any
bounded convex neighborhood `K` of `0` in a real normed vector space `E`. -/
noncomputable def interiorHomeomorphUnitBall {K : Set E} (hc : Convex ℝ K)
    (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) :
    interior K ≃ₜ ball (0 : E) 1 where
  toFun x := ⟨radialGaugeMap K x.val, (radialGaugeMap_mem_ball_iff hc h₀).mpr x.property⟩
  invFun y := ⟨radialGaugeInv K y.val, (radialGaugeInv_mem_interior_iff hc hb h₀).mpr y.property⟩
  left_inv x := Subtype.ext (radialGaugeInv_radialGaugeMap hb h₀ x.val)
  right_inv y := Subtype.ext (radialGaugeMap_radialGaugeInv hb h₀ y.val)
  continuous_toFun := ((continuous_radialGaugeMap hc h₀).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((continuous_radialGaugeInv hc hb h₀).comp continuous_subtypeVal).subtype_mk _

/-- Definitional coercion formula for `interiorHomeomorphUnitBall`. -/
lemma interiorHomeomorphUnitBall_def {K : Set E} (hc : Convex ℝ K) (hb : IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) :
    (interiorHomeomorphUnitBall hc hb h₀ : interior K → ball (0 : E) 1) =
      fun x ↦ ⟨radialGaugeMap K x.val, (radialGaugeMap_mem_ball_iff hc h₀).mpr x.property⟩ :=
  rfl

/-- Ambient-space evaluation formula for `interiorHomeomorphUnitBall`. -/
@[simp, grind =]
lemma coe_interiorHomeomorphUnitBall_apply {K : Set E} (hc : Convex ℝ K)
    (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) (x : interior K) :
    (interiorHomeomorphUnitBall hc hb h₀ x : E) = radialGaugeMap K x.val :=
  rfl

/-- Ambient-space inverse evaluation formula for `interiorHomeomorphUnitBall`. -/
@[simp, grind =]
lemma coe_interiorHomeomorphUnitBall_symm_apply {K : Set E} (hc : Convex ℝ K)
    (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) (y : ball (0 : E) 1) :
    ((interiorHomeomorphUnitBall hc hb h₀).symm y : E) = radialGaugeInv K y.val :=
  rfl

/-- Explicit homeomorphism `interior K ≃ₜ E` between the interior of any bounded convex neighborhood
`K` of `0` in `E` and `E` itself, obtained by composing `interiorHomeomorphUnitBall` with
`Homeomorph.unitBall.symm`. -/
noncomputable def interiorHomeomorphSpace {K : Set E} (hc : Convex ℝ K)
    (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) :
    interior K ≃ₜ E :=
  (interiorHomeomorphUnitBall hc hb h₀).trans Homeomorph.unitBall.symm

/-- Definitional unfolding of `interiorHomeomorphSpace`. -/
lemma interiorHomeomorphSpace_def {K : Set E} (hc : Convex ℝ K) (hb : IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) :
    interiorHomeomorphSpace hc hb h₀ =
      (interiorHomeomorphUnitBall hc hb h₀).trans Homeomorph.unitBall.symm :=
  rfl

/-- Evaluation formula for `interiorHomeomorphSpace`. -/
@[simp, grind =]
lemma interiorHomeomorphSpace_apply {K : Set E} (hc : Convex ℝ K) (hb : IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) (x : interior K) :
    interiorHomeomorphSpace hc hb h₀ x =
      Homeomorph.unitBall.symm (interiorHomeomorphUnitBall hc hb h₀ x) :=
  rfl

/-- Ambient-space inverse evaluation formula for `interiorHomeomorphSpace`. -/
@[simp, grind =]
lemma coe_interiorHomeomorphSpace_symm_apply {K : Set E} (hc : Convex ℝ K)
    (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) (y : E) :
    ((interiorHomeomorphSpace hc hb h₀).symm y : E) =
      radialGaugeInv K (Homeomorph.unitBall y : E) :=
  rfl

/-- Explicit Minkowski-gauge radial homeomorphism `closure K ≃ₜ Metric.closedBall (0 : E) 1` for any
bounded convex neighborhood `K` of `0` in a real normed vector space `E`. -/
noncomputable def closureHomeomorphClosedUnitBall {K : Set E} (hc : Convex ℝ K)
    (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) :
    closure K ≃ₜ closedBall (0 : E) 1 where
  toFun x := ⟨radialGaugeMap K x.val, (radialGaugeMap_mem_closedBall_iff hc h₀).mpr x.property⟩
  invFun y := ⟨radialGaugeInv K y.val, (radialGaugeInv_mem_closure_iff hc hb h₀).mpr y.property⟩
  left_inv x := Subtype.ext (radialGaugeInv_radialGaugeMap hb h₀ x.val)
  right_inv y := Subtype.ext (radialGaugeMap_radialGaugeInv hb h₀ y.val)
  continuous_toFun := ((continuous_radialGaugeMap hc h₀).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((continuous_radialGaugeInv hc hb h₀).comp continuous_subtypeVal).subtype_mk _

/-- Definitional coercion formula for `closureHomeomorphClosedUnitBall`. -/
lemma closureHomeomorphClosedUnitBall_def {K : Set E} (hc : Convex ℝ K) (hb : IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) :
    (closureHomeomorphClosedUnitBall hc hb h₀ : closure K → closedBall (0 : E) 1) =
      fun x ↦ ⟨radialGaugeMap K x.val, (radialGaugeMap_mem_closedBall_iff hc h₀).mpr x.property⟩ :=
  rfl

/-- Ambient-space evaluation formula for `closureHomeomorphClosedUnitBall`. -/
@[simp, grind =]
lemma coe_closureHomeomorphClosedUnitBall_apply {K : Set E} (hc : Convex ℝ K)
    (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) (x : closure K) :
    (closureHomeomorphClosedUnitBall hc hb h₀ x : E) = radialGaugeMap K x.val :=
  rfl

/-- Ambient-space inverse evaluation formula for `closureHomeomorphClosedUnitBall`. -/
@[simp, grind =]
lemma coe_closureHomeomorphClosedUnitBall_symm_apply {K : Set E} (hc : Convex ℝ K)
    (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) (y : closedBall (0 : E) 1) :
    ((closureHomeomorphClosedUnitBall hc hb h₀).symm y : E) = radialGaugeInv K y.val :=
  rfl

/-- Explicit Minkowski-gauge radial homeomorphism `frontier K ≃ₜ Metric.sphere (0 : E) 1` for any
bounded convex neighborhood `K` of `0` in a real normed vector space `E`. -/
noncomputable def frontierHomeomorphUnitSphere {K : Set E} (hc : Convex ℝ K)
    (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) :
    frontier K ≃ₜ sphere (0 : E) 1 where
  toFun x := ⟨radialGaugeMap K x.val, (radialGaugeMap_mem_sphere_iff hc h₀).mpr x.property⟩
  invFun y := ⟨radialGaugeInv K y.val, (radialGaugeInv_mem_frontier_iff hc hb h₀).mpr y.property⟩
  left_inv x := Subtype.ext (radialGaugeInv_radialGaugeMap hb h₀ x.val)
  right_inv y := Subtype.ext (radialGaugeMap_radialGaugeInv hb h₀ y.val)
  continuous_toFun := ((continuous_radialGaugeMap hc h₀).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((continuous_radialGaugeInv hc hb h₀).comp continuous_subtypeVal).subtype_mk _

/-- Definitional coercion formula for `frontierHomeomorphUnitSphere`. -/
lemma frontierHomeomorphUnitSphere_def {K : Set E} (hc : Convex ℝ K) (hb : IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) :
    (frontierHomeomorphUnitSphere hc hb h₀ : frontier K → sphere (0 : E) 1) =
      fun x ↦ ⟨radialGaugeMap K x.val, (radialGaugeMap_mem_sphere_iff hc h₀).mpr x.property⟩ :=
  rfl

/-- Ambient-space evaluation formula for `frontierHomeomorphUnitSphere`. -/
@[simp, grind =]
lemma coe_frontierHomeomorphUnitSphere_apply {K : Set E} (hc : Convex ℝ K)
    (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) (x : frontier K) :
    (frontierHomeomorphUnitSphere hc hb h₀ x : E) = radialGaugeMap K x.val :=
  rfl

/-- Ambient-space inverse evaluation formula for `frontierHomeomorphUnitSphere`. -/
@[simp, grind =]
lemma coe_frontierHomeomorphUnitSphere_symm_apply {K : Set E} (hc : Convex ℝ K)
    (hb : IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E)) (y : sphere (0 : E) 1) :
    ((frontierHomeomorphUnitSphere hc hb h₀).symm y : E) = radialGaugeInv K y.val :=
  rfl

end GaugeRadialHomeomorphisms

/-! ### Cross-section to projectivized cone homeomorphisms -/

section CrossSectionProjectiveHomeomorphisms

open Bornology Filter Metric Set Topology
open scoped LinearAlgebra.Projectivization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def affineChartOpen (φ : StrongDual ℝ V) : Set (ℙ ℝ V) :=
  {p : ℙ ℝ V | ∃ (w : V) (hw : w ≠ 0), φ w ≠ 0 ∧ Projectivization.mk ℝ w hw = p}

/-- Any vector in an affine cross-section `coneCrossSection S φ` is nonzero. -/
lemma ne_zero_of_mem_coneCrossSection {S : Set V} {φ : StrongDual ℝ V} {x : V}
    (hx : x ∈ coneCrossSection S φ) : x ≠ 0 :=
  fun h0 ↦ one_ne_zero (hx.2.symm.trans (by rw [h0, map_zero]))

private lemma apply_ne_zero_of_mk_eq {φ : StrongDual ℝ V} {w₁ w₂ : V} (hw₁ : w₁ ≠ 0)
    (hw₂ : w₂ ≠ 0) (hmk : Projectivization.mk ℝ w₁ hw₁ = Projectivization.mk ℝ w₂ hw₂)
    (hφ₁ : φ w₁ ≠ 0) :
    φ w₂ ≠ 0 := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ w₁ w₂ hw₁ hw₂).mp hmk
  intro hφ₂
  exact hφ₁ (by rw [← ha, map_smul, hφ₂, smul_zero])

private lemma normalize_smul_eq (φ : StrongDual ℝ V) {w : V} {a : ℝ} (ha : a ≠ 0) :
    (φ (a • w))⁻¹ • (a • w) = (φ w)⁻¹ • w := by
  rw [map_smul, smul_eq_mul, mul_inv, smul_smul, mul_right_comm, inv_mul_cancel₀ ha, one_mul]

private lemma isOpen_affineChartOpen (φ : StrongDual ℝ V) : IsOpen (affineChartOpen φ) := by
  rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
  have hpre : (Projectivization.mk' ℝ : {w : V // w ≠ 0} → ℙ ℝ V) ⁻¹' affineChartOpen φ =
      Subtype.val ⁻¹' {w : V | φ w ≠ 0} := by
    ext ⟨w, hw⟩
    simp only [mem_preimage, Projectivization.mk'_eq_mk, affineChartOpen, mem_ofPred_eq]
    exact ⟨fun ⟨w', hw', hφw', hmk⟩ ↦ apply_ne_zero_of_mk_eq hw' hw hmk hφw',
      fun hφw ↦ ⟨w, hw, hφw, rfl⟩⟩
  rw [hpre]
  exact (isOpen_ne.preimage φ.continuous).preimage continuous_subtypeVal

private lemma continuous_normalize_affineChartOpen (φ : StrongDual ℝ V) :
    Continuous (fun p : affineChartOpen φ ↦ (φ p.val.rep)⁻¹ • p.val.rep) := by
  have hquot : IsQuotientMap
      ((affineChartOpen φ).restrictPreimage (Projectivization.mk' ℝ)) :=
    Projectivization.isQuotientMap_mk'.restrictPreimage_isOpen (isOpen_affineChartOpen φ)
  rw [hquot.continuous_iff]
  have hφz_ne : ∀ z : Projectivization.mk' ℝ ⁻¹' affineChartOpen φ, φ z.val.val ≠ 0 := by
    rintro ⟨⟨w, hw⟩, w', hw', hφw', hmk⟩
    exact apply_ne_zero_of_mk_eq hw' hw (hmk.trans (Projectivization.mk'_eq_mk ℝ ⟨w, hw⟩)) hφw'
  have hcomp_eq : (fun p : affineChartOpen φ ↦ (φ p.val.rep)⁻¹ • p.val.rep) ∘
      (affineChartOpen φ).restrictPreimage (Projectivization.mk' ℝ) =
      fun z ↦ (φ z.val.val)⁻¹ • z.val.val := by
    ext ⟨⟨w, hw⟩, _⟩
    dsimp only [Function.comp_apply, restrictPreimage]
    let q := Projectivization.mk' ℝ ⟨w, hw⟩
    have hmk_eq : Projectivization.mk ℝ w hw = Projectivization.mk ℝ q.rep q.rep_ne_zero :=
      (Projectivization.mk'_eq_mk ℝ ⟨w, hw⟩).symm.trans q.mk_rep.symm
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ w q.rep hw q.rep_ne_zero).mp hmk_eq
    have ha0 : a ≠ 0 := fun h0 ↦ hw (by rw [← ha, h0, zero_smul])
    change (φ q.rep)⁻¹ • q.rep = (φ w)⁻¹ • w
    rw [← ha, normalize_smul_eq φ ha0]
  rw [hcomp_eq]
  have hw_cont : Continuous (fun z : Projectivization.mk' ℝ ⁻¹' affineChartOpen φ ↦ z.val.val) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  exact ((φ.continuous.comp hw_cont).inv₀ hφz_ne).smul hw_cont

/-- Normalizing any representative of `p ∈ projectivizeCone S` by `φ` lands in
`coneCrossSection S φ` whenever `S` is positively homogeneous and `φ > 0` on `S \ {0}`. -/
lemma mem_coneCrossSection_normalize {S : Set V} {φ : StrongDual ℝ V}
    (hpos : ∀ ⦃w : V⦄, w ≠ 0 → w ∈ S → 0 < φ w)
    (hsmul : ∀ ⦃w : V⦄, w ∈ S → ∀ ⦃t : ℝ⦄, 0 < t → t • w ∈ S)
    {p : ℙ ℝ V} (hp : p ∈ projectivizeCone S) :
    (φ p.rep)⁻¹ • p.rep ∈ coneCrossSection S φ := by
  obtain ⟨w, hw0, hwS, hmk⟩ := hp
  have hφw : 0 < φ w := hpos hw0 hwS
  have hmk' : Projectivization.mk ℝ w hw0 = Projectivization.mk ℝ p.rep p.rep_ne_zero :=
    hmk.trans p.mk_rep.symm
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ w p.rep hw0 p.rep_ne_zero).mp hmk'
  have ha0 : a ≠ 0 := fun h0 ↦ hw0 (by rw [← ha, h0, zero_smul])
  have hscale : (φ p.rep)⁻¹ • p.rep = (φ w)⁻¹ • w := by
    rw [← ha, normalize_smul_eq φ ha0]
  rw [hscale, mem_coneCrossSection_iff]
  exact ⟨hsmul hwS (inv_pos.mpr hφw), by simp [inv_mul_cancel₀ hφw.ne']⟩

/-- Left-inverse identity for radial projectivization on `coneCrossSection S φ`. -/
lemma coneCrossSection_proj_left_inv {S : Set V} (φ : StrongDual ℝ V)
    (x : coneCrossSection S φ) (hx0 : x.val ≠ 0) :
    (φ (Projectivization.mk ℝ x.val hx0).rep)⁻¹ • (Projectivization.mk ℝ x.val hx0).rep =
        x.val := by
  let q : ℙ ℝ V := Projectivization.mk ℝ x.val hx0
  obtain ⟨a, ha⟩ :=
      (Projectivization.mk_eq_mk_iff' ℝ x.val q.rep hx0 q.rep_ne_zero).mp q.mk_rep.symm
  have ha0 : a ≠ 0 := fun h0 ↦ hx0 (by rw [← ha, h0, zero_smul])
  have hx1 : φ x.val = 1 := x.property.2
  calc (φ q.rep)⁻¹ • q.rep
      = (φ (a • q.rep))⁻¹ • (a • q.rep) := (normalize_smul_eq φ ha0).symm
    _ = (φ x.val)⁻¹ • x.val := by rw [ha]
    _ = x.val := by rw [hx1, inv_one, one_smul]

/-- Right-inverse identity for radial projectivization on `projectivizeCone S`. -/
lemma coneCrossSection_proj_right_inv {S : Set V} (φ : StrongDual ℝ V)
    (p : projectivizeCone S) (h_ne : (φ p.val.rep)⁻¹ • p.val.rep ≠ 0) :
    Projectivization.mk ℝ ((φ p.val.rep)⁻¹ • p.val.rep) h_ne = p.val := by
  refine Eq.trans ?_ p.val.mk_rep
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨(φ p.val.rep)⁻¹, rfl⟩

/-- Continuity of radial projectivization `coneCrossSection S φ → projectivizeCone S`. -/
lemma continuous_coneCrossSection_proj {S : Set V} (φ : StrongDual ℝ V) :
    Continuous (fun x : coneCrossSection S φ ↦
      (⟨Projectivization.mk ℝ x.val (ne_zero_of_mem_coneCrossSection x.property),
        mk_mem_projectivizeCone_of_mem (ne_zero_of_mem_coneCrossSection x.property) x.property.1⟩ :
        projectivizeCone S)) := by
  have h1 : Continuous (fun x : coneCrossSection S φ ↦
      (⟨x.val, ne_zero_of_mem_coneCrossSection x.property⟩ : {v : V // v ≠ 0})) :=
    continuous_subtypeVal.subtype_mk _
  have h2 : Continuous (fun x : coneCrossSection S φ ↦
      Projectivization.mk ℝ x.val (ne_zero_of_mem_coneCrossSection x.property)) := by
    have heq : (fun x : coneCrossSection S φ ↦
        Projectivization.mk ℝ x.val (ne_zero_of_mem_coneCrossSection x.property)) =
        Projectivization.mk' ℝ ∘ fun x ↦ ⟨x.val, ne_zero_of_mem_coneCrossSection x.property⟩ := by
      ext x; simp [Projectivization.mk'_eq_mk]
    rw [heq]
    exact (Projectivization.continuous_mk' (K := ℝ)).comp h1
  exact h2.subtype_mk _

/-- Continuity of the radial normalization map `projectivizeCone S → coneCrossSection S φ`. -/
lemma continuous_coneCrossSection_inv {S : Set V} (φ : StrongDual ℝ V)
    (hpos : ∀ ⦃w : V⦄, w ≠ 0 → w ∈ S → 0 < φ w)
    (hsmul : ∀ ⦃w : V⦄, w ∈ S → ∀ ⦃t : ℝ⦄, 0 < t → t • w ∈ S) :
    Continuous (fun p : projectivizeCone S ↦
      (⟨(φ p.val.rep)⁻¹ • p.val.rep, mem_coneCrossSection_normalize hpos hsmul p.property⟩ :
        coneCrossSection S φ)) := by
  have hincl : Continuous (fun p : projectivizeCone S ↦
      (⟨p.val, let ⟨w, hw0, hwS, hp⟩ := p.property; ⟨w, hw0, (hpos hw0 hwS).ne', hp⟩⟩ :
        affineChartOpen φ)) :=
    continuous_subtypeVal.subtype_mk _
  exact ((continuous_normalize_affineChartOpen φ).comp hincl).subtype_mk _

/-- Canonical radial homeomorphism `coneCrossSection C φ ≃ₜ projectivizeCone C` between the affine
cross-section `C ∩ {v | φ v = 1}` cut by any `φ ∈ openDualCone C` and the projectivized cone
`projectivizeCone C`. -/
noncomputable def IsSharpConvexCone.coneCrossSectionHomeomorphProjectivizeCone
    {C : Set V} (hC : IsSharpConvexCone C) {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C) :
    coneCrossSection C φ ≃ₜ projectivizeCone C where
  toFun x := ⟨Projectivization.mk ℝ x.val (hC.ne_zero x.property.1),
    mk_mem_projectivizeCone_of_mem (hC.ne_zero x.property.1) x.property.1⟩
  invFun p := ⟨(φ p.val.rep)⁻¹ • p.val.rep,
    mem_coneCrossSection_normalize (fun _w hw0 hw ↦ hφ hw0 (subset_closure hw))
      (fun _w hw _t ht ↦ hC.smul_mem hw ht) p.property⟩
  left_inv x := Subtype.ext (coneCrossSection_proj_left_inv φ x (hC.ne_zero x.property.1))
  right_inv p := Subtype.ext (coneCrossSection_proj_right_inv φ p _)
  continuous_toFun := continuous_coneCrossSection_proj φ
  continuous_invFun := continuous_coneCrossSection_inv φ
    (fun _w hw0 hw ↦ hφ hw0 (subset_closure hw)) (fun _w hw _t ht ↦ hC.smul_mem hw ht)

/-- Definitional coercion formula for `coneCrossSectionHomeomorphProjectivizeCone`. -/
lemma IsSharpConvexCone.coneCrossSectionHomeomorphProjectivizeCone_def
    {C : Set V} (hC : IsSharpConvexCone C) {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C) :
    (↑(hC.coneCrossSectionHomeomorphProjectivizeCone hφ) :
      coneCrossSection C φ → projectivizeCone C) =
      fun x ↦ ⟨Projectivization.mk ℝ x.val (hC.ne_zero x.property.1),
        mk_mem_projectivizeCone_of_mem (hC.ne_zero x.property.1) x.property.1⟩ :=
  rfl

/-- Projective-space evaluation formula for `coneCrossSectionHomeomorphProjectivizeCone`. -/
@[simp, grind =]
lemma IsSharpConvexCone.coe_coneCrossSectionHomeomorphProjectivizeCone_apply
    {C : Set V} (hC : IsSharpConvexCone C) {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C)
    (x : coneCrossSection C φ) :
    (hC.coneCrossSectionHomeomorphProjectivizeCone hφ x : ℙ ℝ V) =
      Projectivization.mk ℝ x.val (hC.ne_zero x.property.1) :=
  rfl

/-- Ambient-space inverse evaluation formula for `coneCrossSectionHomeomorphProjectivizeCone`. -/
@[simp, grind =]
lemma IsSharpConvexCone.coe_coneCrossSectionHomeomorphProjectivizeCone_symm_apply
    {C : Set V} (hC : IsSharpConvexCone C) {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C)
    (p : projectivizeCone C) :
    ((hC.coneCrossSectionHomeomorphProjectivizeCone hφ).symm p : V) =
      (φ p.val.rep)⁻¹ • p.val.rep :=
  rfl

/-- Canonical radial homeomorphism `coneCrossSection (closure C) φ ≃ₜ projectivizeClosureCone C`
between the closed affine cross-section `closure C ∩ {v | φ v = 1}` and `projectivizeClosureCone C`
for any `φ ∈ openDualCone C`. -/
noncomputable def IsSharpConvexCone.closureConeCrossSectionHomeomorphProjectivizeClosureCone
    {C : Set V} (hC : IsSharpConvexCone C) {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C) :
    coneCrossSection (closure C) φ ≃ₜ projectivizeClosureCone C where
  toFun x := ⟨Projectivization.mk ℝ x.val (ne_zero_of_mem_coneCrossSection x.property),
    mk_mem_projectivizeCone_of_mem (ne_zero_of_mem_coneCrossSection x.property) x.property.1⟩
  invFun p := ⟨(φ p.val.rep)⁻¹ • p.val.rep,
    mem_coneCrossSection_normalize (fun _w hw0 hw ↦ hφ hw0 hw)
      (fun _w hw _t ht ↦ hC.closure_smul_mem hw ht.le) p.property⟩
  left_inv x := Subtype.ext (coneCrossSection_proj_left_inv φ x
    (ne_zero_of_mem_coneCrossSection x.property))
  right_inv p := Subtype.ext (coneCrossSection_proj_right_inv φ p _)
  continuous_toFun := continuous_coneCrossSection_proj φ
  continuous_invFun := continuous_coneCrossSection_inv φ
    (fun _w hw0 hw ↦ hφ hw0 hw) (fun _w hw _t ht ↦ hC.closure_smul_mem hw ht.le)

/-- Definitional coercion formula for `closureConeCrossSectionHomeomorphProjectivizeClosureCone`. -/
lemma IsSharpConvexCone.closureConeCrossSectionHomeomorphProjectivizeClosureCone_def
    {C : Set V} (hC : IsSharpConvexCone C) {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C) :
    (↑(hC.closureConeCrossSectionHomeomorphProjectivizeClosureCone hφ) :
      coneCrossSection (closure C) φ → projectivizeClosureCone C) =
      fun x ↦ ⟨Projectivization.mk ℝ x.val (ne_zero_of_mem_coneCrossSection x.property),
        mk_mem_projectivizeCone_of_mem (ne_zero_of_mem_coneCrossSection x.property) x.property.1⟩ :=
  rfl

/-- Projective-space evaluation formula for
`closureConeCrossSectionHomeomorphProjectivizeClosureCone`. -/
@[simp, grind =]
lemma IsSharpConvexCone.coe_closureConeCrossSectionHomeomorphProjectivizeClosureCone_apply
    {C : Set V} (hC : IsSharpConvexCone C) {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C)
    (x : coneCrossSection (closure C) φ) :
    (hC.closureConeCrossSectionHomeomorphProjectivizeClosureCone hφ x : ℙ ℝ V) =
      Projectivization.mk ℝ x.val (ne_zero_of_mem_coneCrossSection x.property) :=
  rfl

/-- Ambient-space inverse evaluation formula for
`closureConeCrossSectionHomeomorphProjectivizeClosureCone`. -/
@[simp, grind =]
lemma IsSharpConvexCone.coe_closureConeCrossSectionHomeomorphProjectivizeClosureCone_symm_apply
    {C : Set V} (hC : IsSharpConvexCone C) {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C)
    (p : projectivizeClosureCone C) :
    ((hC.closureConeCrossSectionHomeomorphProjectivizeClosureCone hφ).symm p : V) =
      (φ p.val.rep)⁻¹ • p.val.rep :=
  rfl

/-- Canonical radial homeomorphism `coneCrossSection (frontier C) φ ≃ₜ projectivizeFrontierCone C`
between the boundary cross-section `frontier C ∩ {v | φ v = 1}` and `projectivizeFrontierCone C`
for any `φ ∈ openDualCone C`. -/
noncomputable def IsSharpConvexCone.frontierConeCrossSectionHomeomorphProjectivizeFrontierCone
    {C : Set V} (hC : IsSharpConvexCone C) {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C) :
    coneCrossSection (frontier C) φ ≃ₜ projectivizeFrontierCone C where
  toFun x := ⟨Projectivization.mk ℝ x.val (ne_zero_of_mem_coneCrossSection x.property),
    mk_mem_projectivizeCone_of_mem (ne_zero_of_mem_coneCrossSection x.property) x.property.1⟩
  invFun p := ⟨(φ p.val.rep)⁻¹ • p.val.rep,
    mem_coneCrossSection_normalize (fun _w hw0 hw ↦ hφ hw0 (frontier_subset_closure hw))
      (fun _w hw _t ht ↦ hC.frontier_smul_mem hw ht) p.property⟩
  left_inv x := Subtype.ext (coneCrossSection_proj_left_inv φ x
    (ne_zero_of_mem_coneCrossSection x.property))
  right_inv p := Subtype.ext (coneCrossSection_proj_right_inv φ p _)
  continuous_toFun := continuous_coneCrossSection_proj φ
  continuous_invFun := continuous_coneCrossSection_inv φ
    (fun _w hw0 hw ↦ hφ hw0 (frontier_subset_closure hw))
    (fun _w hw _t ht ↦ hC.frontier_smul_mem hw ht)

/-- Definitional coercion formula for
`frontierConeCrossSectionHomeomorphProjectivizeFrontierCone`. -/
lemma IsSharpConvexCone.frontierConeCrossSectionHomeomorphProjectivizeFrontierCone_def
    {C : Set V} (hC : IsSharpConvexCone C) {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C) :
    (↑(hC.frontierConeCrossSectionHomeomorphProjectivizeFrontierCone hφ) :
      coneCrossSection (frontier C) φ → projectivizeFrontierCone C) =
      fun x ↦ ⟨Projectivization.mk ℝ x.val (ne_zero_of_mem_coneCrossSection x.property),
        mk_mem_projectivizeCone_of_mem (ne_zero_of_mem_coneCrossSection x.property) x.property.1⟩ :=
  rfl

/-- Projective-space evaluation formula for
`frontierConeCrossSectionHomeomorphProjectivizeFrontierCone`. -/
@[simp, grind =]
lemma IsSharpConvexCone.coe_frontierConeCrossSectionHomeomorphProjectivizeFrontierCone_apply
    {C : Set V} (hC : IsSharpConvexCone C) {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C)
    (x : coneCrossSection (frontier C) φ) :
    (hC.frontierConeCrossSectionHomeomorphProjectivizeFrontierCone hφ x : ℙ ℝ V) =
      Projectivization.mk ℝ x.val (ne_zero_of_mem_coneCrossSection x.property) :=
  rfl

/-- Ambient-space inverse evaluation formula for
`frontierConeCrossSectionHomeomorphProjectivizeFrontierCone`. -/
@[simp, grind =]
lemma IsSharpConvexCone.coe_frontierConeCrossSectionHomeomorphProjectivizeFrontierCone_symm_apply
    {C : Set V} (hC : IsSharpConvexCone C) {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C)
    (p : projectivizeFrontierCone C) :
    ((hC.frontierConeCrossSectionHomeomorphProjectivizeFrontierCone hφ).symm p : V) =
      (φ p.val.rep)⁻¹ • p.val.rep :=
  rfl

end CrossSectionProjectiveHomeomorphisms

/-! ### Euclidean models and contractibility of projectivized sharp cones -/

section ProjectiveConeTopology

open Bornology Filter Metric Module Set Topology
open scoped LinearAlgebra.Projectivization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma ker_finrank_of_ne_zero [FiniteDimensional ℝ V] {n : ℕ}
    (hdim : finrank ℝ V = n + 1) {φ : StrongDual ℝ V} (hφ : φ ≠ 0) :
    finrank ℝ (LinearMap.ker φ.toLinearMap) = n := by
  have hsurj : Function.Surjective φ.toLinearMap := by
    obtain ⟨v₀, hv₀⟩ := ContinuousLinearMap.exists_ne_zero hφ
    intro r
    refine ⟨(r / φ v₀) • v₀, ?_⟩
    change φ ((r / φ v₀) • v₀) = r
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ.toLinearMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdim] at hrk
  omega

private lemma setHomeomorph_coneCrossSection_of_ker {φ : StrongDual ℝ V} {v₀ : V} (hv₀ : φ v₀ = 1)
    (S : Set V) :
    Nonempty ({x : LinearMap.ker φ.toLinearMap | v₀ + (x : V) ∈ S} ≃ₜ coneCrossSection S φ) := by
  let f : LinearMap.ker φ.toLinearMap → V := fun x ↦ v₀ + (x : V)
  have hf_iso : Isometry f := by
    intro x y
    change edist (v₀ + (x : V)) (v₀ + (y : V)) = edist (x : V) (y : V)
    exact edist_add_left v₀ (x : V) (y : V)
  let A : Set (LinearMap.ker φ.toLinearMap) := {x | v₀ + (x : V) ∈ S}
  have hemb : Topology.IsEmbedding (f ∘ (Subtype.val : A → LinearMap.ker φ.toLinearMap)) :=
    hf_iso.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hrange : range (f ∘ (Subtype.val : A → LinearMap.ker φ.toLinearMap)) =
      coneCrossSection S φ := by
    rw [range_comp, Subtype.range_coe]
    ext v
    refine ⟨fun ⟨x, hxS, hxv⟩ ↦ hxv ▸ ⟨hxS, by
      have hx0 : φ (x : V) = 0 := x.property
      change φ (v₀ + (x : V)) = 1
      rw [map_add, hv₀, hx0, add_zero]⟩, fun ⟨hvS, hv1⟩ ↦ ?_⟩
    refine ⟨⟨v - v₀, ?_⟩, ?_, add_sub_cancel v₀ v⟩
    · change φ (v - v₀) = 0
      rw [map_sub, hv1, hv₀, sub_self]
    · change v₀ + (v - v₀) ∈ S
      rwa [add_sub_cancel]
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩

private lemma exists_euclidean_slice_homeomorphs [FiniteDimensional ℝ V]
    {C : Set V} (hC : IsSharpConvexCone C) {n : ℕ} (hdim : finrank ℝ V = n + 1) :
    ∃ (K' : Set (EuclideanSpace ℝ (Fin n))),
      Convex ℝ K' ∧ IsVonNBounded ℝ K' ∧ K' ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) ∧
      Nonempty (projectivizeCone C ≃ₜ interior K') ∧
      Nonempty (projectivizeClosureCone C ≃ₜ closure K') ∧
      Nonempty (projectivizeFrontierCone C ≃ₜ frontier K') := by
  obtain ⟨φ₀, hφ₀⟩ := nonempty_openDualCone hC
  obtain ⟨v₀, hv₀C, hv₀1⟩ := hC.nonempty_coneCrossSection hφ₀
  have hv₀_one : φ₀ v₀ = 1 := hv₀1
  have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_one
  let W : Submodule ℝ V := LinearMap.ker φ₀.toLinearMap
  have hfinW : finrank ℝ W = n := ker_finrank_of_ne_zero hdim hφ₀_ne
  let τ : W ≃ₜ {v : V // φ₀ v = 1} :=
    { toFun := fun x ↦ ⟨v₀ + (x : V), by
        have hx : φ₀ (x : V) = 0 := x.property
        rw [map_add, hv₀_one, hx, add_zero]⟩
      invFun := fun v ↦ ⟨v.val - v₀, by
        change φ₀ (v.val - v₀) = 0
        rw [map_sub, v.property, hv₀_one, sub_self]⟩
      left_inv := fun x ↦ Subtype.ext (add_sub_cancel_left v₀ (x : V))
      right_inv := fun v ↦ Subtype.ext (add_sub_cancel v₀ v.val)
      continuous_toFun :=
        Continuous.subtype_mk (continuous_const.add continuous_subtypeVal) fun x ↦ by
          have hx : φ₀ (x : V) = 0 := x.property
          change φ₀ (v₀ + (x : V)) = 1
          rw [map_add, hv₀_one, hx, add_zero]
      continuous_invFun :=
        Continuous.subtype_mk (continuous_subtypeVal.sub continuous_const) fun v ↦ by
          change φ₀ (v.val - v₀) = 0
          rw [map_sub, v.property, hv₀_one, sub_self] }
  let K : Set W := {x : W | v₀ + (x : V) ∈ C}
  have hK_pre : K = τ ⁻¹' (Subtype.val ⁻¹' coneCrossSection C φ₀) := by
    ext x
    have hx0 : φ₀ (x : V) = 0 := x.property
    have h1 : φ₀ (v₀ + (x : V)) = 1 := by rw [map_add, hv₀_one, hx0, add_zero]
    simp [K, τ, h1]
  have hK_open : IsOpen K := hC.isOpen.preimage (continuous_const.add continuous_subtypeVal)
  have hK_nhds : K ∈ 𝓝 (0 : W) := hK_open.mem_nhds (by simpa [K] using hv₀C)
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    change v₀ + (a • (x : V) + b • (y : V)) ∈ C
    have hcomb : v₀ + (a • (x : V) + b • (y : V)) = a • (v₀ + (x : V)) + b • (v₀ + (y : V)) := by
      calc v₀ + (a • (x : V) + b • (y : V))
          = (a + b) • v₀ + (a • (x : V) + b • (y : V)) := by rw [hab, one_smul]
        _ = a • (v₀ + (x : V)) + b • (v₀ + (y : V)) := by rw [add_smul, smul_add, smul_add]; abel
    rw [hcomb]
    exact hC.convex hx hy ha hb hab
  have hK_bdd : IsVonNBounded ℝ K := by
    rw [NormedSpace.isVonNBounded_iff ℝ, Metric.isBounded_iff_subset_closedBall (0 : W)]
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp
      (hC.isBounded_coneCrossSection hφ₀)
    refine ⟨R + ‖v₀‖, fun x hx ↦ mem_closedBall_zero_iff.mpr ?_⟩
    have hmem : v₀ + (x : V) ∈ coneCrossSection C φ₀ := ⟨hx, by
      have hx0 : φ₀ (x : V) = 0 := x.property
      change φ₀ (v₀ + (x : V)) = 1
      rw [map_add, hv₀_one, hx0, add_zero]⟩
    have hvx : ‖v₀ + (x : V)‖ ≤ R := mem_closedBall_zero_iff.mp (hR hmem)
    calc ‖x‖ = ‖(v₀ + (x : V)) - v₀‖ := by change ‖(x : V)‖ = _; rw [add_sub_cancel_left]
      _ ≤ ‖v₀ + (x : V)‖ + ‖v₀‖ := norm_sub_le _ _
      _ ≤ R + ‖v₀‖ := by linarith
  have hclK : closure K = {x : W | v₀ + (x : V) ∈ closure C} := by
    rw [hK_pre, ← τ.preimage_closure, hC.closure_coneCrossSection_subtype hφ₀]
    rfl
  have hfrK : frontier K = {x : W | v₀ + (x : V) ∈ frontier C} := by
    rw [hK_pre, ← τ.preimage_frontier, hC.frontier_coneCrossSection_subtype hφ₀]
    rfl
  let eW : W ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofFinrankEq W (EuclideanSpace ℝ (Fin n))
      (hfinW.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).toContinuousLinearEquiv
  let K' : Set (EuclideanSpace ℝ (Fin n)) := eW '' K
  have hc' : Convex ℝ K' := hK_conv.linear_image eW.toLinearMap
  have hb' : IsVonNBounded ℝ K' := hK_bdd.image (eW : W →L[ℝ] EuclideanSpace ℝ (Fin n))
  have h₀' : K' ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := by
    rw [show (0 : EuclideanSpace ℝ (Fin n)) = eW 0 from (map_zero eW).symm]
    exact eW.toHomeomorph.isOpenMap.image_mem_nhds hK_nhds
  obtain ⟨hK_cs⟩ := setHomeomorph_coneCrossSection_of_ker hv₀_one C
  obtain ⟨hclK_cs⟩ := setHomeomorph_coneCrossSection_of_ker hv₀_one (closure C)
  obtain ⟨hfrK_cs⟩ := setHomeomorph_coneCrossSection_of_ker hv₀_one (frontier C)
  let hint_homeo : projectivizeCone C ≃ₜ interior K' :=
    (hC.coneCrossSectionHomeomorphProjectivizeCone hφ₀).symm.trans <|
      hK_cs.symm.trans <|
        (Homeomorph.setCongr hK_open.interior_eq.symm).trans <|
          (eW.toHomeomorph.image (interior K)).trans
            (Homeomorph.setCongr (eW.toHomeomorph.image_interior K))
  let hcl_homeo : projectivizeClosureCone C ≃ₜ closure K' :=
    (hC.closureConeCrossSectionHomeomorphProjectivizeClosureCone hφ₀).symm.trans <|
      hclK_cs.symm.trans <|
        (Homeomorph.setCongr hclK.symm).trans <|
          (eW.toHomeomorph.image (closure K)).trans
            (Homeomorph.setCongr (eW.toHomeomorph.image_closure K))
  let hfr_homeo : projectivizeFrontierCone C ≃ₜ frontier K' :=
    (hC.frontierConeCrossSectionHomeomorphProjectivizeFrontierCone hφ₀).symm.trans <|
      hfrK_cs.symm.trans <|
        (Homeomorph.setCongr hfrK.symm).trans <|
          (eW.toHomeomorph.image (frontier K)).trans
            (Homeomorph.setCongr (eW.toHomeomorph.image_frontier K))
  exact ⟨K', hc', hb', h₀', ⟨hint_homeo⟩, ⟨hcl_homeo⟩, ⟨hfr_homeo⟩⟩

/-- For any sharp open convex cone `C ⊆ V` in an `(n + 1)`-dimensional real normed vector space
`V`, its projectivization `projectivizeCone C` is homeomorphic to `EuclideanSpace ℝ (Fin n)`. -/
theorem IsSharpConvexCone.nonempty_projectivizeCone_homeomorph_euclideanSpace
    [FiniteDimensional ℝ V] {C : Set V} (hC : IsSharpConvexCone C) {n : ℕ}
    (hdim : finrank ℝ V = n + 1) :
    Nonempty (projectivizeCone C ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨K', hc', hb', h₀', ⟨hint⟩, -, -⟩ := exists_euclidean_slice_homeomorphs hC hdim
  exact ⟨hint.trans (interiorHomeomorphSpace hc' hb' h₀')⟩

/-- For any sharp open convex cone `C ⊆ V` in an `(n + 1)`-dimensional real normed vector space
`V`, its projectivization `projectivizeCone C` is homeomorphic to the open Euclidean unit ball
`Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
theorem IsSharpConvexCone.nonempty_projectivizeCone_homeomorph_unitBall
    [FiniteDimensional ℝ V] {C : Set V} (hC : IsSharpConvexCone C) {n : ℕ}
    (hdim : finrank ℝ V = n + 1) :
    Nonempty (projectivizeCone C ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨K', hc', hb', h₀', ⟨hint⟩, -, -⟩ := exists_euclidean_slice_homeomorphs hC hdim
  exact ⟨hint.trans (interiorHomeomorphUnitBall hc' hb' h₀')⟩

/-- For any sharp open convex cone `C ⊆ V` in an `(n + 1)`-dimensional real normed vector space
`V`, `projectivizeClosureCone C` is homeomorphic to the closed Euclidean unit ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
theorem IsSharpConvexCone.nonempty_projectivizeClosureCone_homeomorph_closedUnitBall
    [FiniteDimensional ℝ V] {C : Set V} (hC : IsSharpConvexCone C) {n : ℕ}
    (hdim : finrank ℝ V = n + 1) :
    Nonempty (projectivizeClosureCone C ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨K', hc', hb', h₀', -, ⟨hcl⟩, -⟩ := exists_euclidean_slice_homeomorphs hC hdim
  exact ⟨hcl.trans (closureHomeomorphClosedUnitBall hc' hb' h₀')⟩

/-- For any sharp open convex cone `C ⊆ V` in an `(n + 1)`-dimensional real normed vector space
`V`, `closure (projectivizeCone C)` is homeomorphic to the closed Euclidean unit ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
theorem IsSharpConvexCone.nonempty_closure_projectivizeCone_homeomorph_closedUnitBall
    [FiniteDimensional ℝ V] {C : Set V} (hC : IsSharpConvexCone C) {n : ℕ}
    (hdim : finrank ℝ V = n + 1) :
    Nonempty (closure (projectivizeCone C) ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨e⟩ := hC.nonempty_projectivizeClosureCone_homeomorph_closedUnitBall hdim
  exact ⟨(Homeomorph.setCongr hC.closure_projectivizeCone).trans e⟩

/-- For any sharp open convex cone `C ⊆ V` in an `(n + 1)`-dimensional real normed vector space
`V`, `projectivizeFrontierCone C` is homeomorphic to the Euclidean unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
theorem IsSharpConvexCone.nonempty_projectivizeFrontierCone_homeomorph_unitSphere
    [FiniteDimensional ℝ V] {C : Set V} (hC : IsSharpConvexCone C) {n : ℕ}
    (hdim : finrank ℝ V = n + 1) :
    Nonempty (projectivizeFrontierCone C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨K', hc', hb', h₀', -, -, ⟨hfr⟩⟩ := exists_euclidean_slice_homeomorphs hC hdim
  exact ⟨hfr.trans (frontierHomeomorphUnitSphere hc' hb' h₀')⟩

/-- For any sharp open convex cone `C ⊆ V` in an `(n + 1)`-dimensional real normed vector space
`V`, `frontier (projectivizeCone C)` is homeomorphic to the Euclidean unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
theorem IsSharpConvexCone.nonempty_frontier_projectivizeCone_homeomorph_unitSphere
    [FiniteDimensional ℝ V] {C : Set V} (hC : IsSharpConvexCone C) {n : ℕ}
    (hdim : finrank ℝ V = n + 1) :
    Nonempty (frontier (projectivizeCone C) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨e⟩ := hC.nonempty_projectivizeFrontierCone_homeomorph_unitSphere hdim
  exact ⟨(Homeomorph.setCongr hC.frontier_projectivizeCone).trans e⟩

/-- The projectivization `projectivizeCone C` of any sharp open convex cone `C` in a
finite-dimensional real normed vector space is contractible. -/
theorem IsSharpConvexCone.contractibleSpace_projectivizeCone
    [FiniteDimensional ℝ V] {C : Set V} (hC : IsSharpConvexCone C) :
    ContractibleSpace (projectivizeCone C) := by
  obtain ⟨φ, hφ⟩ := nonempty_openDualCone hC
  have _ : ContractibleSpace (coneCrossSection C φ) :=
    (hC.convex_coneCrossSection φ).contractibleSpace (hC.nonempty_coneCrossSection hφ)
  exact (hC.coneCrossSectionHomeomorphProjectivizeCone hφ).symm.contractibleSpace

/-- The projectivized closure `projectivizeClosureCone C` of any sharp open convex cone `C` in a
finite-dimensional real normed vector space is contractible. -/
theorem IsSharpConvexCone.contractibleSpace_projectivizeClosureCone
    [FiniteDimensional ℝ V] {C : Set V} (hC : IsSharpConvexCone C) :
    ContractibleSpace (projectivizeClosureCone C) := by
  obtain ⟨φ, hφ⟩ := nonempty_openDualCone hC
  have hconv : Convex ℝ (coneCrossSection (closure C) φ) :=
    hC.convex.closure.inter fun x hx y hy a b _ha _hb hab ↦ by
      simp only [mem_ofPred_eq] at hx hy ⊢
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy, mul_one, mul_one, hab]
  have hne : (coneCrossSection (closure C) φ).Nonempty :=
    let ⟨v, hvC, hv1⟩ := hC.nonempty_coneCrossSection hφ
    ⟨v, subset_closure hvC, hv1⟩
  have _ : ContractibleSpace (coneCrossSection (closure C) φ) := hconv.contractibleSpace hne
  exact (hC.closureConeCrossSectionHomeomorphProjectivizeClosureCone hφ).symm.contractibleSpace

/-- The projective closure `closure (projectivizeCone C)` of any sharp open convex cone `C` in a
finite-dimensional real normed vector space is contractible. -/
theorem IsSharpConvexCone.contractibleSpace_closure_projectivizeCone
    [FiniteDimensional ℝ V] {C : Set V} (hC : IsSharpConvexCone C) :
    ContractibleSpace (closure (projectivizeCone C)) := by
  have _ : ContractibleSpace (projectivizeClosureCone C) :=
    hC.contractibleSpace_projectivizeClosureCone
  exact (Homeomorph.setCongr hC.closure_projectivizeCone).contractibleSpace

end ProjectiveConeTopology

end TauCeti
