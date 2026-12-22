module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Optimization.Conic.FinitelyGenerated
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Conic Hausdorff Distance, Blaschke Selection, Polar Continuity, and Polyhedral Approximation

This module equips `ProperCone ℝ E` in finite-dimensional (and proper) real normed and inner
product spaces with the canonical unit-ball intersection body `ProperCone.ballBody`, the conic
Hausdorff metric `ProperCone.conicDist`, and the foundational compactness, duality, and polyhedral
approximation theorems:

1. **Cone-ball intersection (`ProperCone.ballBody`)**: for every `C : ProperCone ℝ E`,
   `C.ballBody : ConvexBody E` is the compact convex body `(C : Set E) ∩ Metric.closedBall 0 1`,
   injectively and order-isomorphically encoding `C` (`ProperCone.ballBody_injective`,
   `ProperCone.ballBody_le_ballBody_iff`).
2. **Conic Hausdorff distance (`ProperCone.conicDist`)**: `ProperCone.conicDist C₁ C₂` is defined
   as `dist C₁.ballBody C₂.ballBody`, satisfying all metric axioms, the sharp upper bound
   `ProperCone.conicDist_le_one`, and invariance under linear isometry equivalences
   (`ProperCone.conicDist_comap_linearIsometryEquiv`,
   `ProperCone.conicDist_map_linearIsometryEquiv`).
3. **Conic Blaschke selection**: the image `Set.range ProperCone.ballBody` is closed and compact
   in `ConvexBody E` (`ProperCone.isClosed_range_ballBody`, `ProperCone.isCompact_range_ballBody`),
   so every sequence of proper cones admits a `conicDist`-convergent subsequence
   (`ProperCone.blaschke_selection`).
4. **Continuity of metric projection and polarity**: `conicDist`-convergence of proper cones
   implies pointwise convergence of metric projections
   (`ProperCone.tendsto_proj_of_tendsto_conicDist`) and polar projections
   (`ProperCone.tendsto_polar_proj_of_tendsto_conicDist`), and hence `conicDist`-convergence of
   the polar cones (`ProperCone.tendsto_polar_of_tendsto_conicDist`).
5. **Density of finitely generated subcones**: in finite dimensions, every proper cone `C` admits
   arbitrarily close finitely generated subcones `ProperCone.fgSpan g ≤ C`
   (`ProperCone.exists_fgSpan_le_conicDist_lt`, `ProperCone.exists_seq_fgSpan_tendsto`).
6. **Concrete witnesses**: `ProperCone.conicDist ⊥ ⊤ = 1` in nontrivial spaces (and `0` in
   subsingleton spaces), separation `ProperCone.conicDist ProperCone.planarRay
   ProperCone.planarHalfspace = 1`, and an explicit converging planar polyhedral sequence.

## Main declarations

- `ProperCone.ballBody`, `ProperCone.ballBody_injective`, `ProperCone.ballBody_le_ballBody_iff`
- `ProperCone.conicDist`, `ProperCone.conicDist_eq_hausdorffDist`, `ProperCone.conicDist_le_one`,
  `ProperCone.exists_mem_ballBody_dist_le`, `ProperCone.conicDist_comap_linearIsometryEquiv`
- `ProperCone.isClosed_range_ballBody`, `ProperCone.isCompact_range_ballBody`,
  `ProperCone.blaschke_selection`
- `ProperCone.tendsto_proj_of_tendsto_conicDist`,
  `ProperCone.tendsto_polar_proj_of_tendsto_conicDist`,
  `ProperCone.tendsto_polar_of_tendsto_conicDist`
- `ProperCone.fgSpan_le_iff`, `ProperCone.fg_toPointedCone_fgSpan`,
  `ProperCone.exists_fgSpan_le_conicDist_lt`, `ProperCone.exists_seq_fgSpan_tendsto`
- `ProperCone.conicDist_bot_top`, `ProperCone.conicDist_planarRay_planarHalfspace`,
  `ProperCone.tendsto_conicDist_planarWedge_planarRay`

## References

* Houshan Fu, Suijie Wang, *Log-Concavity of Conic Intrinsic Volumes*, arXiv:2607.17278 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace ProperCone

/-! ### 1. Cone-ball intersection body -/

section BallBody

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]

/-- The unit-ball intersection `(C : Set E) ∩ Metric.closedBall 0 1` of a proper cone `C`,
packaged as a `ConvexBody E`. -/
def ballBody (C : ProperCone ℝ E) : ConvexBody E where
  carrier := (C : Set E) ∩ Metric.closedBall 0 1
  convex' := C.convex.inter (convex_closedBall 0 1)
  isCompact' := (isCompact_closedBall (0 : E) 1).inter_left C.isClosed
  nonempty' := ⟨0, C.zero_mem, mem_closedBall_self zero_le_one⟩

/-- Definitional unfolding of `ProperCone.ballBody`. -/
lemma ballBody_def (C : ProperCone ℝ E) :
    C.ballBody =
      ⟨(C : Set E) ∩ Metric.closedBall 0 1, C.convex.inter (convex_closedBall 0 1),
        (isCompact_closedBall (0 : E) 1).inter_left C.isClosed,
        ⟨0, C.zero_mem, mem_closedBall_self zero_le_one⟩⟩ :=
  rfl

/-- The underlying set of `C.ballBody` is `(C : Set E) ∩ Metric.closedBall 0 1`. -/
@[simp, grind =]
theorem coe_ballBody (C : ProperCone ℝ E) :
    (C.ballBody : Set E) = (C : Set E) ∩ Metric.closedBall 0 1 :=
  rfl

/-- Membership in `C.ballBody` holds if and only if `x ∈ C` and `‖x‖ ≤ 1`. -/
@[simp, grind =]
theorem mem_ballBody_iff {C : ProperCone ℝ E} {x : E} :
    x ∈ C.ballBody ↔ x ∈ C ∧ ‖x‖ ≤ 1 := by
  change x ∈ (C : Set E) ∩ Metric.closedBall 0 1 ↔ x ∈ C ∧ ‖x‖ ≤ 1
  rw [mem_inter_iff, SetLike.mem_coe, mem_closedBall_zero_iff]

/-- The origin `0` belongs to `C.ballBody` for every proper cone `C`. -/
theorem zero_mem_ballBody (C : ProperCone ℝ E) : (0 : E) ∈ C.ballBody :=
  mem_ballBody_iff.mpr ⟨C.zero_mem, by simp⟩

/-- `C.ballBody` is contained in the closed unit ball `Metric.closedBall 0 1`. -/
theorem ballBody_subset_closedBall (C : ProperCone ℝ E) :
    (C.ballBody : Set E) ⊆ Metric.closedBall 0 1 :=
  inter_subset_right

/-- Every element of `C.ballBody` has norm at most `1`. -/
theorem norm_le_one_of_mem_ballBody {C : ProperCone ℝ E} {x : E} (hx : x ∈ C.ballBody) :
    ‖x‖ ≤ 1 :=
  (mem_ballBody_iff.mp hx).2

/-- Every element of `C.ballBody` belongs to `C`. -/
theorem mem_cone_of_mem_ballBody {C : ProperCone ℝ E} {x : E} (hx : x ∈ C.ballBody) :
    x ∈ C :=
  (mem_ballBody_iff.mp hx).1

/-- Normalizing a nonzero element `x ∈ C` yields an element `‖x‖⁻¹ • x ∈ C.ballBody`. -/
theorem unit_smul_mem_ballBody {C : ProperCone ℝ E} {x : E} (hx : x ∈ C) (hx0 : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ C.ballBody := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine mem_ballBody_iff.mpr ⟨C.smul_mem hx (inv_nonneg.mpr hnorm.le), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']

/-- Taking unit-ball intersections is monotone under cone inclusion. -/
theorem ballBody_mono : Monotone (ballBody (E := E)) := by
  intro C₁ C₂ h x hx
  exact mem_ballBody_iff.mpr ⟨h (mem_ballBody_iff.mp hx).1, (mem_ballBody_iff.mp hx).2⟩

/-- Inclusion of unit-ball intersections `C₁.ballBody ≤ C₂.ballBody` is equivalent to `C₁ ≤ C₂`. -/
@[simp]
theorem ballBody_le_ballBody_iff {C₁ C₂ : ProperCone ℝ E} :
    C₁.ballBody ≤ C₂.ballBody ↔ C₁ ≤ C₂ := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ballBody_mono h⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact C₂.zero_mem
  · have hunit : ‖x‖⁻¹ • x ∈ C₂.ballBody := h (unit_smul_mem_ballBody hx hx0)
    have hcone : ‖x‖⁻¹ • x ∈ C₂ := mem_cone_of_mem_ballBody hunit
    have hsmul := C₂.smul_mem hcone (norm_nonneg x)
    rwa [smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0)] at hsmul

/-- `ProperCone.ballBody` is injective on `ProperCone ℝ E`. -/
theorem ballBody_injective : Function.Injective (ballBody (E := E)) := by
  intro C₁ C₂ h
  exact le_antisymm (ballBody_le_ballBody_iff.mp h.le) (ballBody_le_ballBody_iff.mp h.ge)

/-- Equality of unit-ball intersections `C₁.ballBody = C₂.ballBody` is equivalent to `C₁ = C₂`. -/
@[simp]
theorem ballBody_eq_ballBody_iff {C₁ C₂ : ProperCone ℝ E} :
    C₁.ballBody = C₂.ballBody ↔ C₁ = C₂ :=
  ballBody_injective.eq_iff

/-- The unit-ball intersection of the zero cone `⊥` is the zero convex body `0 = {0}`. -/
@[simp]
theorem ballBody_bot : (⊥ : ProperCone ℝ E).ballBody = 0 := by
  ext x
  simp

/-- The underlying set of `(⊤ : ProperCone ℝ E).ballBody` is `Metric.closedBall 0 1`. -/
theorem coe_ballBody_top :
    ((⊤ : ProperCone ℝ E).ballBody : Set E) = Metric.closedBall 0 1 := by
  ext x
  simp

/-- The image under a linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F` of `(C.comap e).ballBody`
equals `C.ballBody`. -/
theorem ballBody_comap_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (C : ProperCone ℝ F) :
    e '' ((C.comap (e : E →L[ℝ] F)).ballBody : Set E) = (C.ballBody : Set F) := by
  ext y
  simp only [mem_image, SetLike.mem_coe, mem_ballBody_iff, mem_comap]
  constructor
  · rintro ⟨x, ⟨hx, hnx⟩, rfl⟩
    refine ⟨hx, ?_⟩
    simpa [LinearIsometryEquiv.norm_map] using hnx
  · rintro ⟨hy, hny⟩
    refine ⟨e.symm y, ⟨by simpa using hy, ?_⟩, e.apply_symm_apply y⟩
    simpa [LinearIsometryEquiv.norm_map] using hny

/-- The image under a linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F` of `C.ballBody` equals
`(C.map e).ballBody`. -/
theorem ballBody_map_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (C : ProperCone ℝ E) :
    e '' (C.ballBody : Set E) = ((C.map (e : E →L[ℝ] F)).ballBody : Set F) := by
  have hcl : IsClosed (e '' (C : Set E)) :=
    e.toHomeomorph.isClosedEmbedding.isClosed_iff_image_isClosed.mp C.isClosed
  have hmap : (C.map (e : E →L[ℝ] F) : Set F) = e '' (C : Set E) := by
    have himg :
        (C.toPointedCone.map ((e : E →L[ℝ] F) : E →ₗ[ℝ] F) : Set F) = e '' (C : Set E) :=
      rfl
    ext y
    rw [SetLike.mem_coe, mem_map, PointedCone.mem_closure, himg, hcl.closure_eq]
  ext y
  simp only [mem_image, SetLike.mem_coe, mem_ballBody_iff, ← SetLike.mem_coe (p := C.map _), hmap]
  constructor
  · rintro ⟨x, ⟨hx, hnx⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by simpa [LinearIsometryEquiv.norm_map] using hnx⟩
  · rintro ⟨⟨x, hx, rfl⟩, hnx⟩
    exact ⟨x, ⟨hx, by simpa [LinearIsometryEquiv.norm_map] using hnx⟩, rfl⟩

end BallBody

/-! ### 2. Conic Hausdorff distance -/

section ConicDist

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]

/-- The conic Hausdorff distance between two proper cones `C₁, C₂ : ProperCone ℝ E`, defined as
the Hausdorff distance `dist C₁.ballBody C₂.ballBody` between their unit-ball intersections. -/
noncomputable def conicDist (C₁ C₂ : ProperCone ℝ E) : ℝ :=
  dist C₁.ballBody C₂.ballBody

/-- Definitional unfolding of `ProperCone.conicDist`. -/
lemma conicDist_def (C₁ C₂ : ProperCone ℝ E) :
    conicDist C₁ C₂ = dist C₁.ballBody C₂.ballBody :=
  rfl

/-- `ProperCone.conicDist C₁ C₂` equals the Hausdorff distance between `(C₁.ballBody : Set E)`
and `(C₂.ballBody : Set E)`. -/
theorem conicDist_eq_hausdorffDist (C₁ C₂ : ProperCone ℝ E) :
    conicDist C₁ C₂ = Metric.hausdorffDist (C₁.ballBody : Set E) C₂.ballBody :=
  rfl

/-- The conic Hausdorff distance from a proper cone to itself is `0`. -/
@[simp]
theorem conicDist_self (C : ProperCone ℝ E) : conicDist C C = 0 :=
  dist_self C.ballBody

/-- The conic Hausdorff distance is nonnegative. -/
theorem conicDist_nonneg (C₁ C₂ : ProperCone ℝ E) : 0 ≤ conicDist C₁ C₂ :=
  dist_nonneg

/-- The conic Hausdorff distance is symmetric. -/
theorem conicDist_comm (C₁ C₂ : ProperCone ℝ E) : conicDist C₁ C₂ = conicDist C₂ C₁ :=
  dist_comm C₁.ballBody C₂.ballBody

/-- The conic Hausdorff distance satisfies the triangle inequality. -/
theorem conicDist_triangle (C₁ C₂ C₃ : ProperCone ℝ E) :
    conicDist C₁ C₃ ≤ conicDist C₁ C₂ + conicDist C₂ C₃ :=
  dist_triangle C₁.ballBody C₂.ballBody C₃.ballBody

/-- Two proper cones have conic Hausdorff distance `0` if and only if they are equal. -/
@[simp]
theorem conicDist_eq_zero {C₁ C₂ : ProperCone ℝ E} : conicDist C₁ C₂ = 0 ↔ C₁ = C₂ := by
  rw [conicDist_def, dist_eq_zero, ballBody_eq_ballBody_iff]

/-- Two proper cones have strictly positive conic Hausdorff distance if and only if they are
distinct. -/
theorem conicDist_pos_iff {C₁ C₂ : ProperCone ℝ E} : 0 < conicDist C₁ C₂ ↔ C₁ ≠ C₂ := by
  rw [conicDist_def, dist_pos, ne_eq, ballBody_eq_ballBody_iff]

/-- Every pair of proper cones has conic Hausdorff distance at most `1`, because `0` lies in every
unit-ball intersection `C.ballBody ⊆ Metric.closedBall 0 1`. -/
theorem conicDist_le_one (C₁ C₂ : ProperCone ℝ E) : conicDist C₁ C₂ ≤ 1 := by
  rw [conicDist_eq_hausdorffDist]
  refine Metric.hausdorffDist_le_of_mem_dist zero_le_one ?_ ?_
  · intro x hx
    exact ⟨0, C₂.zero_mem_ballBody, by simpa [dist_zero_right] using norm_le_one_of_mem_ballBody hx⟩
  · intro y hy
    exact ⟨0, C₁.zero_mem_ballBody, by simpa [dist_zero_right] using norm_le_one_of_mem_ballBody hy⟩

/-- Every pair of proper cones has conic Hausdorff distance at most `2`. -/
theorem conicDist_le_two (C₁ C₂ : ProperCone ℝ E) : conicDist C₁ C₂ ≤ 2 :=
  (conicDist_le_one C₁ C₂).trans one_le_two

/-- Every point `x ∈ C₁.ballBody` lies within distance `conicDist C₁ C₂` of some point
`y ∈ C₂.ballBody`. -/
theorem exists_mem_ballBody_dist_le {C₁ C₂ : ProperCone ℝ E} {x : E} (hx : x ∈ C₁.ballBody) :
    ∃ y ∈ C₂.ballBody, dist x y ≤ conicDist C₁ C₂ := by
  obtain ⟨y, hy, hxy⟩ :=
    C₂.ballBody.isCompact.exists_infDist_eq_dist C₂.ballBody.nonempty x
  refine ⟨y, hy, ?_⟩
  rw [← hxy, conicDist_eq_hausdorffDist]
  exact Metric.infDist_le_hausdorffDist_of_mem hx C₁.ballBody.hausdorffEDist_ne_top

/-- If `conicDist C₁ C₂ < r`, every point `x ∈ C₁.ballBody` lies at distance strictly less than `r`
from some point `y ∈ C₂.ballBody`. -/
theorem exists_mem_ballBody_dist_lt {C₁ C₂ : ProperCone ℝ E} {x : E} {r : ℝ}
    (hx : x ∈ C₁.ballBody) (hr : conicDist C₁ C₂ < r) :
    ∃ y ∈ C₂.ballBody, dist x y < r := by
  obtain ⟨y, hy, hxy⟩ := exists_mem_ballBody_dist_le hx
  exact ⟨y, hy, hxy.trans_lt hr⟩

/-- Convergence in `conicDist` to `C₀` is equivalent to convergence of `ballBody` in
`ConvexBody E`. -/
theorem conicDist_tendsto_iff_tendsto_ballBody {ι : Type*} {l : Filter ι}
    {C : ι → ProperCone ℝ E} {C₀ : ProperCone ℝ E} :
    Tendsto (fun i ↦ conicDist (C i) C₀) l (nhds 0) ↔
      Tendsto (fun i ↦ (C i).ballBody) l (nhds C₀.ballBody) := by
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  rfl

/-- `ProperCone.conicDist` is invariant under pulling back by a linear isometry equivalence
`e : E ≃ₗᵢ[ℝ] F`. -/
theorem conicDist_comap_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (C₁ C₂ : ProperCone ℝ F) :
    conicDist (C₁.comap (e : E →L[ℝ] F)) (C₂.comap (e : E →L[ℝ] F)) = conicDist C₁ C₂ := by
  rw [conicDist_eq_hausdorffDist, conicDist_eq_hausdorffDist,
    ← ballBody_comap_linearIsometryEquiv e C₁, ← ballBody_comap_linearIsometryEquiv e C₂,
    Metric.hausdorffDist_image e.isometry]

/-- `ProperCone.conicDist` is invariant under pushing forward by a linear isometry equivalence
`e : E ≃ₗᵢ[ℝ] F`. -/
theorem conicDist_map_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (C₁ C₂ : ProperCone ℝ E) :
    conicDist (C₁.map (e : E →L[ℝ] F)) (C₂.map (e : E →L[ℝ] F)) = conicDist C₁ C₂ := by
  rw [conicDist_eq_hausdorffDist, conicDist_eq_hausdorffDist,
    ← ballBody_map_linearIsometryEquiv e C₁, ← ballBody_map_linearIsometryEquiv e C₂,
    Metric.hausdorffDist_image e.isometry]

end ConicDist

/-! ### 3. Blaschke selection theorem for proper cones -/

section BlaschkeSelection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

private lemma mem_ballBody_of_tendsto {C : ℕ → ProperCone ℝ E} {L : ConvexBody E}
    (hlim : Tendsto (fun m ↦ (C m).ballBody) atTop (nhds L)) {u : ℕ → E} {u₀ : E}
    (hu : ∀ m, u m ∈ (C m).ballBody) (hulim : Tendsto u atTop (nhds u₀)) :
    u₀ ∈ L := by
  change u₀ ∈ (L : Set E)
  rw [L.isClosed.mem_iff_infDist_zero L.nonempty]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) infDist_nonneg
  rw [zero_add]
  obtain ⟨m, h1, h2⟩ := ((Metric.tendsto_nhds.mp hulim (ε / 2) (half_pos hε)).and
    (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε))).exists
  obtain ⟨y, hy, hdy⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt (hu m) h2 ConvexBody.hausdorffEDist_ne_top
  refine (Metric.infDist_le_dist_of_mem hy).trans ?_
  calc
    dist u₀ y ≤ dist u₀ (u m) + dist (u m) y := dist_triangle _ _ _
    _ = dist (u m) u₀ + dist (u m) y := by rw [dist_comm u₀ (u m)]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1.le hdy.le
    _ = ε := add_halves ε

omit [ProperSpace E] in
private lemma continuousAt_inv_norm_smul {x : E} (hx : x ≠ 0) :
    ContinuousAt (fun y : E ↦ ‖y‖⁻¹ • y) x :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

private lemma exists_ballBody_eq_of_ballCone {L : ConvexBody E}
    (h0 : (0 : E) ∈ L) (hball : (L : Set E) ⊆ Metric.closedBall 0 1)
    (hunit : ∀ x ∈ L, x ≠ 0 → ‖x‖⁻¹ • x ∈ L) :
    ∃ C : ProperCone ℝ E, C.ballBody = L := by
  let K : Set E := {y : E | ‖y‖⁻¹ • y ∈ L}
  have h0K : (0 : E) ∈ K := by
    change ‖(0 : E)‖⁻¹ • (0 : E) ∈ L
    simpa [smul_zero] using h0
  have hsmulK : ∀ (c : ℝ) (y : E), 0 ≤ c → y ∈ K → c • y ∈ K := by
    intro c y hc hy
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simpa using h0K
    · rcases eq_or_ne y 0 with rfl | hy0
      · simpa using h0K
      · change ‖c • y‖⁻¹ • (c • y) ∈ L
        have hmul : (c * ‖y‖)⁻¹ * c = ‖y‖⁻¹ := by
          have hy_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
          field_simp [hc_pos.ne', hy_ne]
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le, smul_smul, hmul]
        exact hy
  have haddK : ∀ y₁ y₂ : E, y₁ ∈ K → y₂ ∈ K → y₁ + y₂ ∈ K := by
    intro y₁ y₂ hy₁ hy₂
    rcases eq_or_ne y₁ 0 with rfl | hy₁0
    · simpa using hy₂
    rcases eq_or_ne y₂ 0 with rfl | hy₂0
    · simpa using hy₁
    rcases eq_or_ne (y₁ + y₂) 0 with hsum0 | hsum0
    · simpa [hsum0] using h0K
    have hr₁ : 0 < ‖y₁‖ := norm_pos_iff.mpr hy₁0
    have hr₂ : 0 < ‖y₂‖ := norm_pos_iff.mpr hy₂0
    have hr12 : 0 < ‖y₁‖ + ‖y₂‖ := add_pos hr₁ hr₂
    let a : ℝ := ‖y₁‖ / (‖y₁‖ + ‖y₂‖)
    let b : ℝ := ‖y₂‖ / (‖y₁‖ + ‖y₂‖)
    have ha : 0 ≤ a := div_nonneg hr₁.le hr12.le
    have hb : 0 ≤ b := div_nonneg hr₂.le hr12.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, div_self hr12.ne']
    let z : E := a • (‖y₁‖⁻¹ • y₁) + b • (‖y₂‖⁻¹ • y₂)
    have hzL : z ∈ L := L.convex hy₁ hy₂ ha hb hab
    have hz_eq : z = (‖y₁‖ + ‖y₂‖)⁻¹ • (y₁ + y₂) := by
      have ha' : a * ‖y₁‖⁻¹ = (‖y₁‖ + ‖y₂‖)⁻¹ := by
        dsimp [a]; field_simp [hr₁.ne', hr12.ne']
      have hb' : b * ‖y₂‖⁻¹ = (‖y₁‖ + ‖y₂‖)⁻¹ := by
        dsimp [b]; field_simp [hr₂.ne', hr12.ne']
      dsimp [z]
      rw [smul_smul, smul_smul, ha', hb', ← smul_add]
    have hz0 : z ≠ 0 := by
      rw [hz_eq]
      exact smul_ne_zero (inv_ne_zero hr12.ne') hsum0
    have hzunit : ‖z‖⁻¹ • z ∈ L := hunit z hzL hz0
    have hunit_eq : ‖z‖⁻¹ • z = ‖y₁ + y₂‖⁻¹ • (y₁ + y₂) := by
      have hnorm_z : ‖z‖ = (‖y₁‖ + ‖y₂‖)⁻¹ * ‖y₁ + y₂‖ := by
        rw [hz_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr12.le)]
      have hcoeff : ‖z‖⁻¹ * (‖y₁‖ + ‖y₂‖)⁻¹ = ‖y₁ + y₂‖⁻¹ := by
        have hsum_ne : ‖y₁ + y₂‖ ≠ 0 := norm_ne_zero_iff.mpr hsum0
        rw [hnorm_z]
        field_simp [hr12.ne', hsum_ne]
      calc
        ‖z‖⁻¹ • z = ‖z‖⁻¹ • ((‖y₁‖ + ‖y₂‖)⁻¹ • (y₁ + y₂)) := by rw [hz_eq]
        _ = (‖z‖⁻¹ * (‖y₁‖ + ‖y₂‖)⁻¹) • (y₁ + y₂) := by rw [smul_smul]
        _ = ‖y₁ + y₂‖⁻¹ • (y₁ + y₂) := by rw [hcoeff]
    change ‖y₁ + y₂‖⁻¹ • (y₁ + y₂) ∈ L
    rwa [← hunit_eq]
  have hclK : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq x hseq hlim
    rcases eq_or_ne x 0 with rfl | hx0
    · exact h0K
    · have hcont : ContinuousAt (fun y : E ↦ ‖y‖⁻¹ • y) x := continuousAt_inv_norm_smul hx0
      have hseq_lim : Tendsto (fun n ↦ ‖seq n‖⁻¹ • seq n) atTop (nhds (‖x‖⁻¹ • x)) :=
        hcont.tendsto.comp hlim
      exact L.isClosed.mem_of_tendsto hseq_lim (Eventually.of_forall hseq)
  let C : ProperCone ℝ E :=
    { carrier := K
      add_mem' := fun ha hb ↦ haddK _ _ ha hb
      zero_mem' := h0K
      smul_mem' := fun c _ ha ↦ hsmulK c.val _ c.val_nonneg ha
      isClosed' := hclK }
  refine ⟨C, ?_⟩
  ext x
  change x ∈ C.ballBody ↔ x ∈ L
  rw [mem_ballBody_iff]
  constructor
  · rintro ⟨hxK, hnx⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · exact h0
    · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hconv : (1 - ‖x‖) • (0 : E) + ‖x‖ • (‖x‖⁻¹ • x) ∈ L :=
        L.convex h0 hxK (sub_nonneg.mpr hnx) hxnorm.le (by ring)
      simpa [smul_zero, zero_add, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0)] using hconv
  · intro hxL
    have hnx : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hball hxL)
    refine ⟨?_, hnx⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · exact h0K
    · exact hunit x hxL hx0

/-- In a proper real normed space `E`, the range of `ProperCone.ballBody` inside `ConvexBody E`
is closed under the Hausdorff metric. -/
theorem isClosed_range_ballBody :
    IsClosed (Set.range (ballBody (E := E))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro Kseq L hKseq hlim
  choose C hC using hKseq
  have hlimC : Tendsto (fun m ↦ (C m).ballBody) atTop (nhds L) := by
    simpa [hC] using hlim
  have h0 : (0 : E) ∈ L :=
    mem_ballBody_of_tendsto hlimC (fun m ↦ (C m).zero_mem_ballBody) tendsto_const_nhds
  have hball : (L : Set E) ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp hlimC ε hε).exists
    rw [dist_comm] at hm
    obtain ⟨y, hy, hxy⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hx hm ConvexBody.hausdorffEDist_ne_top
    have hy1 : ‖y‖ ≤ 1 := norm_le_one_of_mem_ballBody hy
    calc
      ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ = dist x y + ‖y‖ := by rw [dist_eq_norm]
      _ ≤ ε + 1 := add_le_add hxy.le hy1
      _ = 1 + ε := add_comm ε 1
  have hunit : ∀ x ∈ L, x ≠ 0 → ‖x‖⁻¹ • x ∈ L := by
    intro x hx hx0
    change ‖x‖⁻¹ • x ∈ (L : Set E)
    rw [L.isClosed.mem_iff_infDist_zero L.nonempty]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) infDist_nonneg
    rw [zero_add]
    have hcont : ContinuousAt (fun y : E ↦ ‖y‖⁻¹ • y) x := continuousAt_inv_norm_smul hx0
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    let η := min (min δ ‖x‖) (ε / 2)
    have hη_pos : 0 < η := lt_min (lt_min hδ_pos (norm_pos_iff.mpr hx0)) (half_pos hε)
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp hlimC η hη_pos).exists
    have hm1 : dist L (C m).ballBody < min δ ‖x‖ := by
      rw [dist_comm]
      exact hm.trans_le (min_le_left _ _)
    obtain ⟨y, hy, hxy⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hx hm1 ConvexBody.hausdorffEDist_ne_top
    have hy_ne : y ≠ 0 := by
      intro hy0
      rw [hy0, dist_zero_right] at hxy
      exact (lt_of_lt_of_le hxy (min_le_right _ _)).ne rfl
    have hy_unit : ‖y‖⁻¹ • y ∈ (C m).ballBody :=
      unit_smul_mem_ballBody (mem_cone_of_mem_ballBody hy) hy_ne
    have hm2 : dist (C m).ballBody L < ε / 2 := hm.trans_le (min_le_right _ _)
    obtain ⟨z, hz, hyz⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hy_unit hm2 ConvexBody.hausdorffEDist_ne_top
    have hxy_inv : dist (‖y‖⁻¹ • y) (‖x‖⁻¹ • x) < ε / 2 := by
      rw [dist_comm] at hxy
      exact hδ (hxy.trans_le (min_le_left _ _))
    refine (Metric.infDist_le_dist_of_mem hz).trans ?_
    calc
      dist (‖x‖⁻¹ • x) z ≤ dist (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) + dist (‖y‖⁻¹ • y) z :=
        dist_triangle _ _ _
      _ = dist (‖y‖⁻¹ • y) (‖x‖⁻¹ • x) + dist (‖y‖⁻¹ • y) z := by rw [dist_comm]
      _ ≤ ε / 2 + ε / 2 := add_le_add hxy_inv.le hyz.le
      _ = ε := add_halves ε
  exact exists_ballBody_eq_of_ballCone h0 hball hunit

/-- In a proper real normed space `E`, the range of `ProperCone.ballBody` inside `ConvexBody E`
is compact under the Hausdorff metric. -/
theorem isCompact_range_ballBody :
    IsCompact (Set.range (ballBody (E := E))) := by
  have hcomp : IsCompact {K : ConvexBody E | (K : Set E) ⊆ Metric.closedBall 0 1} :=
    ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : E) 1)
  refine hcomp.of_isClosed_subset isClosed_range_ballBody ?_
  rintro _ ⟨C, rfl⟩
  exact ballBody_subset_closedBall C

/-- **Conic Blaschke Selection Theorem**: every sequence `C : ℕ → ProperCone ℝ E` in a proper real
normed space `E` admits a subsequence `C ∘ φ` converging in `ProperCone.conicDist` to a proper cone
`C₀ : ProperCone ℝ E`. -/
theorem blaschke_selection (C : ℕ → ProperCone ℝ E) :
    ∃ (C₀ : ProperCone ℝ E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun m ↦ conicDist (C (φ m)) C₀) atTop (nhds 0) := by
  obtain ⟨L, ⟨C₀, rfl⟩, φ, hφ, hlim⟩ :=
    (isCompact_range_ballBody (E := E)).tendsto_subseq fun m ↦ ⟨C m, rfl⟩
  refine ⟨C₀, φ, hφ, ?_⟩
  rwa [conicDist_tendsto_iff_tendsto_ballBody]

end BlaschkeSelection

/-! ### 4. Continuity of metric projection and polarity -/

section PolarAndProjContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- The distance from `z` to its metric projection `K.proj z` is at most the distance from `z` to
any vector `y ∈ K`. -/
theorem norm_sub_proj_le_norm_sub {K : ProperCone ℝ E} {z y : E} (hy : y ∈ K) :
    ‖z - K.proj z‖ ≤ ‖z - y‖ := by
  rw [K.norm_sub_proj_eq_iInf z]
  have hbdd : BddBelow (Set.range fun w : ↥(K : Set E) ↦ ‖z - w.val‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  exact ciInf_le hbdd ⟨y, hy⟩

/-- Two proper cones are equal if their metric projections agree pointwise. -/
theorem ext_of_proj_eq {C₁ C₂ : ProperCone ℝ E} (h : ∀ z : E, C₁.proj z = C₂.proj z) :
    C₁ = C₂ := by
  ext z
  rw [← proj_eq_self_iff (K := C₁), ← proj_eq_self_iff (K := C₂), h z]

private lemma proj_eq_of_mem_of_norm_le {K : ProperCone ℝ E} {z p : E}
    (hp : p ∈ K) (hle : ‖z - p‖ ≤ ‖z - K.proj z‖) :
    p = K.proj z := by
  let x₀ := K.proj z
  have hinner : ⟪z - x₀, p - x₀⟫ ≤ 0 := K.inner_sub_proj_le_zero hp
  have hsq : ‖z - p‖ ^ 2 ≤ ‖z - x₀‖ ^ 2 := by
    nlinarith [norm_nonneg (z - p), norm_nonneg (z - x₀)]
  have hexpand : ‖z - p‖ ^ 2 = ‖z - x₀‖ ^ 2 - 2 * ⟪z - x₀, p - x₀⟫ + ‖p - x₀‖ ^ 2 := by
    rw [show z - p = (z - x₀) - (p - x₀) by abel, norm_sub_sq_real]
  have hnorm_sq : ‖p - x₀‖ ^ 2 ≤ 0 := by linarith
  have hzero : ‖p - x₀‖ = 0 := by nlinarith [norm_nonneg (p - x₀)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- If `C m → C₀` in `conicDist` and `u m ∈ (C m).ballBody` converges to `u₀`, then
`u₀ ∈ C₀.ballBody`. -/
theorem mem_ballBody_of_tendsto_conicDist {C : ℕ → ProperCone ℝ E} {C₀ : ProperCone ℝ E}
    (hlim : Tendsto (fun m ↦ conicDist (C m) C₀) atTop (nhds 0)) {u : ℕ → E} {u₀ : E}
    (hu : ∀ m, u m ∈ (C m).ballBody) (hulim : Tendsto u atTop (nhds u₀)) :
    u₀ ∈ C₀.ballBody := by
  have hlim' : Tendsto (fun m ↦ (C m).ballBody) atTop (nhds C₀.ballBody) :=
    conicDist_tendsto_iff_tendsto_ballBody.mp hlim
  exact mem_ballBody_of_tendsto hlim' hu hulim

private lemma tendsto_proj_seq_of_tendsto_conicDist {C : ℕ → ProperCone ℝ E} {C₀ : ProperCone ℝ E}
    (hlim : Tendsto (fun m ↦ conicDist (C m) C₀) atTop (nhds 0)) (z : E) :
    Tendsto (fun m ↦ (C m).proj z) atTop (nhds (C₀.proj z)) := by
  have hbdd : ∀ m, (C m).proj z ∈ Metric.closedBall (0 : E) ‖z‖ := fun m ↦ by
    rw [mem_closedBall_zero_iff, ← dist_zero_right, ← (C m).proj_zero]
    simpa [NNReal.coe_one, one_mul, dist_zero_right] using
      (C m).lipschitzWith_one_proj.dist_le_mul z 0
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨p, _, θ, hθ, hp_lim⟩ :=
    (isCompact_closedBall (0 : E) ‖z‖).tendsto_subseq fun k ↦ hbdd (ns k)
  let φ : ℕ → ℕ := fun k ↦ ns (θ k)
  have hφ_lim : Tendsto φ atTop atTop := hns.comp hθ.tendsto_atTop
  have hCφ : Tendsto (fun k ↦ conicDist (C (φ k)) C₀) atTop (nhds 0) :=
    hlim.comp hφ_lim
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  have hp_mem : p ∈ C₀ := by
    let u : ℕ → E := fun k ↦ R⁻¹ • (C (φ k)).proj z
    have hu : ∀ k, u k ∈ (C (φ k)).ballBody := fun k ↦ by
      refine mem_ballBody_iff.mpr
        ⟨(C (φ k)).smul_mem ((C (φ k)).proj_mem z) (inv_pos.mpr hR).le, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le]
      have hproj_norm : ‖(C (φ k)).proj z‖ ≤ ‖z‖ := mem_closedBall_zero_iff.mp (hbdd (φ k))
      calc
        R⁻¹ * ‖(C (φ k)).proj z‖ ≤ R⁻¹ * R :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hR).le
        _ = 1 := inv_mul_cancel₀ hR.ne'
    have hu_lim : Tendsto u atTop (nhds (R⁻¹ • p)) := (tendsto_const_nhds (x := R⁻¹)).smul hp_lim
    have hmem_unit : R⁻¹ • p ∈ C₀.ballBody := mem_ballBody_of_tendsto_conicDist hCφ hu hu_lim
    have hsmul := C₀.smul_mem (mem_cone_of_mem_ballBody hmem_unit) hR.le
    rwa [smul_inv_smul₀ hR.ne'] at hsmul
  have hp_norm_le : ‖z - p‖ ≤ ‖z - C₀.proj z‖ := by
    let x₀ : E := C₀.proj z
    let M : ℝ := ‖x₀‖ + 1
    have hM : 0 < M := by positivity
    have hx₀_unit : M⁻¹ • x₀ ∈ C₀.ballBody := by
      refine mem_ballBody_iff.mpr ⟨C₀.smul_mem (C₀.proj_mem z) (inv_pos.mpr hM).le, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hM).le]
      calc
        M⁻¹ * ‖x₀‖ ≤ M⁻¹ * M :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hM).le
        _ = 1 := inv_mul_cancel₀ hM.ne'
    choose v hv hdist using
      fun k ↦ exists_mem_ballBody_dist_le (C₁ := C₀) (C₂ := C (φ k)) hx₀_unit
    have hv_lim : Tendsto v atTop (nhds (M⁻¹ • x₀)) := by
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) ?_ hCφ)
      intro k
      rw [dist_comm, ← conicDist_comm C₀ (C (φ k))]
      exact hdist k
    let x : ℕ → E := fun k ↦ M • v k
    have hx_mem : ∀ k, x k ∈ C (φ k) := fun k ↦
      (C (φ k)).smul_mem (mem_cone_of_mem_ballBody (hv k)) hM.le
    have hx_lim : Tendsto x atTop (nhds x₀) := by
      simpa [x, smul_inv_smul₀ hM.ne'] using (tendsto_const_nhds (x := M)).smul hv_lim
    have hle : ∀ k, ‖z - (C (φ k)).proj z‖ ≤ ‖z - x k‖ := fun k ↦
      norm_sub_proj_le_norm_sub (hx_mem k)
    exact le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub hp_lim).norm (tendsto_const_nhds.sub hx_lim).norm hle
  have hp_eq : p = C₀.proj z := proj_eq_of_mem_of_norm_le hp_mem hp_norm_le
  exact ⟨θ, hp_eq ▸ hp_lim⟩

private lemma tendsto_polar_seq_of_tendsto_conicDist {C : ℕ → ProperCone ℝ E} {C₀ : ProperCone ℝ E}
    (hlim : Tendsto (fun m ↦ conicDist (C m) C₀) atTop (nhds 0)) :
    Tendsto (fun m ↦ conicDist (C m).polar C₀.polar) atTop (nhds 0) := by
  rw [conicDist_tendsto_iff_tendsto_ballBody]
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨D, ms, hms, hD_lim⟩ := blaschke_selection fun k ↦ (C (ns k)).polar
  let φ : ℕ → ℕ := fun k ↦ ns (ms k)
  have hφ_lim : Tendsto φ atTop atTop := hns.comp hms.tendsto_atTop
  have hCD : Tendsto (fun k ↦ conicDist (C (φ k)).polar D) atTop (nhds 0) := hD_lim
  have hCC₀ : Tendsto (fun k ↦ conicDist (C (φ k)) C₀) atTop (nhds 0) := hlim.comp hφ_lim
  have hD_eq : D = C₀.polar := by
    refine ext_of_proj_eq fun z ↦ ?_
    have h1 : Tendsto (fun k ↦ (C (φ k)).polar.proj z) atTop (nhds (D.proj z)) :=
      tendsto_proj_seq_of_tendsto_conicDist hCD z
    have h2 : Tendsto (fun k ↦ (C (φ k)).polar.proj z) atTop (nhds (C₀.polar.proj z)) := by
      have hproj : Tendsto (fun k ↦ (C (φ k)).proj z) atTop (nhds (C₀.proj z)) :=
        tendsto_proj_seq_of_tendsto_conicDist hCC₀ z
      have hsub := tendsto_const_nhds (x := z).sub hproj
      have hfun : (fun k ↦ z - (C (φ k)).proj z) = fun k ↦ (C (φ k)).polar.proj z :=
        funext fun k ↦ (eq_sub_of_add_eq' ((C (φ k)).add_polar_proj_eq_self z)).symm
      rw [hfun, ← eq_sub_of_add_eq' (C₀.add_polar_proj_eq_self z)] at hsub
      exact hsub
    exact tendsto_nhds_unique h1 h2
  refine ⟨ms, ?_⟩
  simpa [φ, hD_eq] using conicDist_tendsto_iff_tendsto_ballBody.mp hCD

private noncomputable def coneOfBall (K : Set.range (ballBody (E := E))) : ProperCone ℝ E :=
  K.property.choose

private lemma ballBody_coneOfBall (K : Set.range (ballBody (E := E))) :
    (coneOfBall K).ballBody = K.val :=
  K.property.choose_spec

private lemma coneOfBall_ballBody (C : ProperCone ℝ E) :
    coneOfBall ⟨C.ballBody, C, rfl⟩ = C :=
  ballBody_injective (ballBody_coneOfBall ⟨C.ballBody, C, rfl⟩)

/-- If `C i → C₀` in `ProperCone.conicDist`, then `(C i).proj z → C₀.proj z` for every
`z : E`. -/
theorem tendsto_proj_of_tendsto_conicDist {ι : Type*} {l : Filter ι}
    {C : ι → ProperCone ℝ E} {C₀ : ProperCone ℝ E}
    (h : Tendsto (fun i ↦ conicDist (C i) C₀) l (nhds 0)) (z : E) :
    Tendsto (fun i ↦ (C i).proj z) l (nhds (C₀.proj z)) := by
  let S := Set.range (ballBody (E := E))
  let K₀ : S := ⟨C₀.ballBody, C₀, rfl⟩
  have hcont : ContinuousAt (fun K : S ↦ (coneOfBall K).proj z) K₀ := by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hns_val : Tendsto (fun m ↦ (ns m).val) atTop (nhds C₀.ballBody) :=
      (continuous_subtypeVal.tendsto K₀).comp hns
    have hns_dist : Tendsto (fun m ↦ conicDist (coneOfBall (ns m)) C₀) atTop (nhds 0) := by
      rw [conicDist_tendsto_iff_tendsto_ballBody]
      simpa [ballBody_coneOfBall] using hns_val
    refine ⟨id, ?_⟩
    simpa [K₀, coneOfBall_ballBody] using tendsto_proj_seq_of_tendsto_conicDist hns_dist z
  have hS : Tendsto (fun i ↦ (⟨(C i).ballBody, C i, rfl⟩ : S)) l (nhds K₀) :=
    tendsto_subtype_rng.mpr (conicDist_tendsto_iff_tendsto_ballBody.mp h)
  have hcomp :
      ((fun K : S ↦ (coneOfBall K).proj z) ∘ fun i ↦ (⟨(C i).ballBody, C i, rfl⟩ : S)) =
        fun i ↦ (C i).proj z :=
    funext fun i ↦ by dsimp; rw [coneOfBall_ballBody]
  simpa only [hcomp, K₀, coneOfBall_ballBody] using hcont.tendsto.comp hS

/-- If `C i → C₀` in `ProperCone.conicDist`, then `(C i).polar.proj z → C₀.polar.proj z` for
every `z : E`. -/
theorem tendsto_polar_proj_of_tendsto_conicDist {ι : Type*} {l : Filter ι}
    {C : ι → ProperCone ℝ E} {C₀ : ProperCone ℝ E}
    (h : Tendsto (fun i ↦ conicDist (C i) C₀) l (nhds 0)) (z : E) :
    Tendsto (fun i ↦ (C i).polar.proj z) l (nhds (C₀.polar.proj z)) := by
  have hsub := tendsto_const_nhds (x := z).sub (tendsto_proj_of_tendsto_conicDist h z)
  have hfun : (fun i ↦ z - (C i).proj z) = fun i ↦ (C i).polar.proj z :=
    funext fun i ↦ (eq_sub_of_add_eq' ((C i).add_polar_proj_eq_self z)).symm
  rw [hfun, ← eq_sub_of_add_eq' (C₀.add_polar_proj_eq_self z)] at hsub
  exact hsub

/-- **Continuity of polarity**: if `C i → C₀` in `ProperCone.conicDist`, then
`(C i).polar → C₀.polar` in `ProperCone.conicDist`. -/
theorem tendsto_polar_of_tendsto_conicDist {ι : Type*} {l : Filter ι}
    {C : ι → ProperCone ℝ E} {C₀ : ProperCone ℝ E}
    (h : Tendsto (fun i ↦ conicDist (C i) C₀) l (nhds 0)) :
    Tendsto (fun i ↦ conicDist (C i).polar C₀.polar) l (nhds 0) := by
  let S := Set.range (ballBody (E := E))
  let K₀ : S := ⟨C₀.ballBody, C₀, rfl⟩
  have hcont : ContinuousAt (fun K : S ↦ (coneOfBall K).polar.ballBody) K₀ := by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hns_val : Tendsto (fun m ↦ (ns m).val) atTop (nhds C₀.ballBody) :=
      (continuous_subtypeVal.tendsto K₀).comp hns
    have hns_dist : Tendsto (fun m ↦ conicDist (coneOfBall (ns m)) C₀) atTop (nhds 0) := by
      rw [conicDist_tendsto_iff_tendsto_ballBody]
      simpa [ballBody_coneOfBall] using hns_val
    refine ⟨id, ?_⟩
    simpa [K₀, coneOfBall_ballBody, conicDist_tendsto_iff_tendsto_ballBody] using
      tendsto_polar_seq_of_tendsto_conicDist hns_dist
  have hS : Tendsto (fun i ↦ (⟨(C i).ballBody, C i, rfl⟩ : S)) l (nhds K₀) :=
    tendsto_subtype_rng.mpr (conicDist_tendsto_iff_tendsto_ballBody.mp h)
  have hcomp :
      ((fun K : S ↦ (coneOfBall K).polar.ballBody) ∘
          fun i ↦ (⟨(C i).ballBody, C i, rfl⟩ : S)) =
        fun i ↦ (C i).polar.ballBody :=
    funext fun i ↦ by dsimp; rw [coneOfBall_ballBody]
  rw [conicDist_tendsto_iff_tendsto_ballBody]
  simpa only [hcomp, K₀, coneOfBall_ballBody] using hcont.tendsto.comp hS

/-- Polarity is a homeomorphism for `ProperCone.conicDist` convergence: `(C i).polar → C₀.polar`
if and only if `C i → C₀`. -/
theorem tendsto_conicDist_polar_iff {ι : Type*} {l : Filter ι}
    {C : ι → ProperCone ℝ E} {C₀ : ProperCone ℝ E} :
    Tendsto (fun i ↦ conicDist (C i).polar C₀.polar) l (nhds 0) ↔
      Tendsto (fun i ↦ conicDist (C i) C₀) l (nhds 0) := by
  refine ⟨fun h ↦ ?_, tendsto_polar_of_tendsto_conicDist⟩
  simpa [polar_polar] using tendsto_polar_of_tendsto_conicDist h

end PolarAndProjContinuity

/-! ### 5. Density of polyhedral (`fgSpan`) subcones -/

section PolyhedralApproximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `ProperCone.fgSpan g ≤ C` holds if and only if every generator `g i` belongs to `C`. -/
theorem fgSpan_le_iff {ι : Type*} [Fintype ι] {g : ι → E} {C : ProperCone ℝ E} :
    fgSpan g ≤ C ↔ ∀ i, g i ∈ C := by
  refine ⟨fun h i ↦ h (gen_mem_fgSpan g i), fun h z hz ↦ ?_⟩
  obtain ⟨lam, hlam, rfl⟩ := mem_fgSpan_iff.mp hz
  exact C.toPointedCone.sum_mem fun i _ ↦ C.smul_mem (h i) (hlam i)

/-- The underlying `PointedCone` of `ProperCone.fgSpan g` is finitely generated. -/
theorem fg_toPointedCone_fgSpan {ι : Type*} [Fintype ι] (g : ι → E) :
    (fgSpan g).toPointedCone.FG :=
  Submodule.fg_span (Set.finite_range g)

/-- Every proper cone `C` in a finite-dimensional real normed space admits an inscribed finitely
generated subcone `ProperCone.fgSpan g ≤ C` within any prescribed `ε > 0` in `conicDist`. -/
theorem exists_fgSpan_le_conicDist_lt (C : ProperCone ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (g : Fin m → E), (∀ i, g i ∈ C) ∧ conicDist (fgSpan g) C < ε := by
  classical
  obtain ⟨S, hScov⟩ := C.ballBody.isCompact.elim_finite_subcover
    (fun x : (C.ballBody : Set E) ↦ Metric.ball (x : E) (ε / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos hε)⟩)
  let m : ℕ := Fintype.card S
  let e : Fin m ≃ S := (Fintype.equivFin S).symm
  let g : Fin m → E := fun i ↦ ((e i : (C.ballBody : Set E)) : E)
  have hg_ball : ∀ i, g i ∈ C.ballBody := fun i ↦ (e i).val.property
  have hg_mem : ∀ i, g i ∈ C := fun i ↦ mem_cone_of_mem_ballBody (hg_ball i)
  have hle : fgSpan g ≤ C := fgSpan_le_iff.mpr hg_mem
  have hball_le : (fgSpan g).ballBody ≤ C.ballBody := ballBody_mono hle
  have hdist_le : conicDist (fgSpan g) C ≤ ε / 2 := by
    rw [conicDist_eq_hausdorffDist]
    refine Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_
    · intro x hx
      exact ⟨x, hball_le hx, by simp [(half_pos hε).le]⟩
    · intro y hy
      obtain ⟨s, hsS, hys⟩ := Set.mem_iUnion₂.mp (hScov hy)
      let i : Fin m := e.symm ⟨s, hsS⟩
      have hgi_eq : g i = (s : E) :=
        congrArg (fun p : S ↦ ((p : (C.ballBody : Set E)) : E)) (e.apply_symm_apply ⟨s, hsS⟩)
      have hgi_ball : g i ∈ (fgSpan g).ballBody :=
        mem_ballBody_iff.mpr ⟨gen_mem_fgSpan g i, norm_le_one_of_mem_ballBody (hg_ball i)⟩
      refine ⟨g i, hgi_ball, ?_⟩
      rw [hgi_eq]
      exact (Metric.mem_ball.mp hys).le
  exact ⟨m, g, hg_mem, hdist_le.trans_lt (half_lt_self hε)⟩

/-- Every proper cone `C` in a finite-dimensional real normed space is the `conicDist`-limit of a
sequence of inscribed finitely generated subcones `ProperCone.fgSpan (g k) ≤ C`. -/
theorem exists_seq_fgSpan_tendsto (C : ProperCone ℝ E) :
    ∃ (m : ℕ → ℕ) (g : ∀ k, Fin (m k) → E),
      (∀ k i, g k i ∈ C) ∧ Tendsto (fun k ↦ conicDist (fgSpan (g k)) C) atTop (nhds 0) := by
  have happrox : ∀ k : ℕ, ∃ (m : ℕ) (g : Fin m → E),
      (∀ i, g i ∈ C) ∧ conicDist (fgSpan g) C < ((k : ℝ) + 1)⁻¹ :=
    fun k ↦ C.exists_fgSpan_le_conicDist_lt (by positivity)
  choose m g hg_mem hdist using happrox
  refine ⟨m, g, hg_mem, squeeze_zero (fun k ↦ conicDist_nonneg _ _) (fun k ↦ (hdist k).le) ?_⟩
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0))

end PolyhedralApproximation

/-! ### 6. Concrete witnesses -/

section Witnesses

/-- In any subsingleton proper real normed space, every pair of proper cones has `conicDist` equal
to `0` (in particular `conicDist ⊥ ⊤ = 0`). -/
theorem conicDist_eq_zero_of_subsingleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Subsingleton E] (C₁ C₂ : ProperCone ℝ E) :
    conicDist C₁ C₂ = 0 := by
  rw [conicDist_eq_zero]
  ext x
  simp [Subsingleton.elim x 0]

/-- In any nontrivial proper real normed space, `conicDist ⊥ ⊤ = 1`. -/
@[simp]
theorem conicDist_bot_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] :
    conicDist (⊥ : ProperCone ℝ E) ⊤ = 1 := by
  refine le_antisymm (conicDist_le_one ⊥ ⊤) ?_
  obtain ⟨x, hx0⟩ := exists_ne (0 : E)
  let u : E := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  have hu_top : u ∈ (⊤ : ProperCone ℝ E).ballBody :=
    mem_ballBody_iff.mpr ⟨trivial, hu_norm.le⟩
  have hinf : Metric.infDist u ((⊥ : ProperCone ℝ E).ballBody : Set E) = 1 := by
    rw [ballBody_bot, ConvexBody.coe_zero, show (0 : Set E) = {0} from rfl,
      Metric.infDist_singleton, dist_zero_right, hu_norm]
  rw [conicDist_comm, conicDist_eq_hausdorffDist, ← hinf]
  exact Metric.infDist_le_hausdorffDist_of_mem hu_top ConvexBody.hausdorffEDist_ne_top

/-- In `EuclideanSpace ℝ (Fin 2)`, the ray `ProperCone.planarRay` and the half-plane
`ProperCone.planarHalfspace` lie at conic Hausdorff distance `1`. -/
theorem conicDist_planarRay_planarHalfspace :
    conicDist planarRay planarHalfspace = 1 := by
  refine le_antisymm (conicDist_le_one planarRay planarHalfspace) ?_
  let u : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hu_norm : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u, Fin.sum_univ_two]
  have hu_half : u ∈ planarHalfspace.ballBody := by
    refine mem_ballBody_iff.mpr ⟨?_, hu_norm.le⟩
    change (0 : ℝ) ≤ u.ofLp 0
    simp [u]
  have hinf : 1 ≤ Metric.infDist u (planarRay.ballBody : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine (Metric.le_infDist planarRay.ballBody.nonempty).mpr fun y hy ↦ ?_
    have hy1 : y.ofLp 1 = 0 := (mem_planarRay_iff.mp (mem_cone_of_mem_ballBody hy)).2
    have hcomp : ‖(u - y).ofLp 1‖ ≤ ‖u - y‖ := PiLp.norm_apply_le (u - y) 1
    have hu1 : (u - y).ofLp 1 = 1 := by simp [u, hy1]
    rw [dist_eq_norm]
    calc
      (1 : ℝ) = ‖(u - y).ofLp 1‖ := by simp [hu1]
      _ ≤ ‖u - y‖ := hcomp
  refine hinf.trans ?_
  rw [conicDist_comm, conicDist_eq_hausdorffDist]
  exact Metric.infDist_le_hausdorffDist_of_mem hu_half ConvexBody.hausdorffEDist_ne_top

/-- Separation witness: `0 < conicDist ProperCone.planarRay ProperCone.planarHalfspace`. -/
theorem conicDist_pos_planarRay_planarHalfspace :
    0 < conicDist planarRay planarHalfspace := by
  rw [conicDist_planarRay_planarHalfspace]
  exact zero_lt_one

/-- Explicit planar polyhedral convergence witness: the wedges generated by `!₂[1, 0]` and
`!₂[1, (m + 1 : ℝ)⁻¹]` strictly contain `ProperCone.planarRay` and converge to it in
`ProperCone.conicDist`. -/
theorem tendsto_conicDist_planarWedge_planarRay :
    let W : ℕ → ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun m ↦ fgSpan (![!₂[1, 0], !₂[1, ((m : ℝ) + 1)⁻¹]] : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (∀ m, planarRay < W m) ∧
      Tendsto (fun m ↦ conicDist (W m) planarRay) atTop (nhds 0) := by
  intro W
  have hray_le : ∀ m, planarRay ≤ W m := fun m x hx ↦ by
    obtain ⟨hx0, hx1⟩ := mem_planarRay_iff.mp hx
    refine mem_fgSpan_iff.mpr ⟨![x.ofLp 0, 0], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [hx0]
    · ext i
      fin_cases i
      · simp [Fin.sum_univ_two]
      · simp [Fin.sum_univ_two, hx1]
  have hray_lt : ∀ m, planarRay < W m := fun m ↦ by
    refine lt_of_le_of_ne (hray_le m) fun h ↦ ?_
    have hmem : (!₂[1, ((m : ℝ) + 1)⁻¹] : EuclideanSpace ℝ (Fin 2)) ∈ planarRay := by
      rw [h]
      exact gen_mem_fgSpan _ 1
    have h1 : (((!₂[(1 : ℝ), ((m : ℝ) + 1)⁻¹] : EuclideanSpace ℝ (Fin 2))).ofLp 1) = 0 :=
      (mem_planarRay_iff.mp hmem).2
    have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact hpos.ne' h1
  have hbound : ∀ m, conicDist (W m) planarRay ≤ ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    rw [conicDist_eq_hausdorffDist]
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · intro y hy
      obtain ⟨hyW, hy_norm⟩ := mem_ballBody_iff.mp hy
      obtain ⟨lam, hlam, hsum⟩ := mem_fgSpan_iff.mp hyW
      have hy0 : y.ofLp 0 = lam 0 + lam 1 := by
        have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hsum.symm
        simpa [Fin.sum_univ_two] using hc
      have hy1 : y.ofLp 1 = lam 1 * ((m : ℝ) + 1)⁻¹ := by
        have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hsum.symm
        simpa [Fin.sum_univ_two, mul_comm] using hc
      have hy0_le : ‖y.ofLp 0‖ ≤ 1 := (PiLp.norm_apply_le y 0).trans hy_norm
      have hy0_nn : 0 ≤ y.ofLp 0 := by
        rw [hy0]
        exact add_nonneg (hlam 0) (hlam 1)
      have hlam1_le : lam 1 ≤ 1 := by
        have h1 : lam 1 ≤ y.ofLp 0 := by linarith [hlam 0]
        have h2 : y.ofLp 0 ≤ 1 := by simpa [Real.norm_of_nonneg hy0_nn] using hy0_le
        exact h1.trans h2
      let x : EuclideanSpace ℝ (Fin 2) := !₂[y.ofLp 0, 0]
      have hx_norm : ‖x‖ ≤ 1 := by
        have hx_eq : ‖x‖ = ‖y.ofLp 0‖ := by
          rw [EuclideanSpace.norm_eq]
          simp [x, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
        exact hx_eq.symm ▸ hy0_le
      have hx_ray : x ∈ planarRay.ballBody :=
        mem_ballBody_iff.mpr ⟨mem_planarRay_iff.mpr ⟨hy0_nn, by simp [x]⟩, hx_norm⟩
      refine ⟨x, hx_ray, ?_⟩
      rw [dist_eq_norm]
      have hsub_norm : ‖y - x‖ = |y.ofLp 1| := by
        rw [EuclideanSpace.norm_eq]
        simp [x, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
      rw [hsub_norm, hy1, abs_mul, abs_of_nonneg (hlam 1),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹)]
      exact mul_le_of_le_one_left (by positivity) hlam1_le
    · intro x hx
      exact ⟨x, ballBody_mono (hray_le m) hx, by rw [dist_self]; positivity⟩
  refine ⟨hray_lt, squeeze_zero (fun m ↦ conicDist_nonneg _ _) hbound ?_⟩
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0))

/-- Polarity consequence on the planar wedge sequence: `(W m).polar → planarRay.polar` in
`ProperCone.conicDist`. -/
theorem tendsto_conicDist_polar_planarWedge_planarRay :
    let W : ℕ → ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun m ↦ fgSpan (![!₂[1, 0], !₂[1, ((m : ℝ) + 1)⁻¹]] : Fin 2 → EuclideanSpace ℝ (Fin 2))
    Tendsto (fun m ↦ conicDist (W m).polar planarRay.polar) atTop (nhds 0) :=
  tendsto_polar_of_tendsto_conicDist tendsto_conicDist_planarWedge_planarRay.2

end Witnesses

end ProperCone

end
