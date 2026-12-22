module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Analysis.TwoEndsFurstenberg.FurstenbergSet
import Mathlib.Data.Int.Log

/-!
# Euclidean Radial Projections, Cone Dimension Bounds, and Sharpness Witnesses

This module develops the foundational metric and Hausdorff-dimension theory of nonlinear radial
projections $\pi^y(x) = \|x - y\|^{-1}(x - y)$ in finite-dimensional Euclidean spaces
`EuclideanSpace ℝ (Fin d)` and their induced spherical direction shadows
`EuclideanSpace.radialProjSet y E ⊆ S(0, 1)`. We establish translation covariance, isometric
equality between spherical and ambient Hausdorff measures and dimensions, universal upper and lower
Hausdorff dimension bounds (`dimH (radialProjSet y E) ≤ dimH E` via outer-shell Lipschitz
exhaustion and `dimH (E \ {y}) ≤ dimH (radialProjSet y E) + 1` via a general metric product bound
`dimH (K ×ˢ [0, 1]) ≤ dimH K + 1` and dyadic radial cone parametrization), unconditional emptiness
criteria for radial projection exceptional sets in boundary regimes, and explicit coordinate
subspace and planar Borel sharpness/counterexample witnesses.

## Main declarations

- `EuclideanSpace.radialProj`, `EuclideanSpace.radialProj_def`, `EuclideanSpace.radialProj_self`,
  `EuclideanSpace.norm_radialProj_of_ne`, `EuclideanSpace.radialProj_mem_sphere_of_ne`,
  `EuclideanSpace.radialProj_add_right`: ambient Euclidean radial projection map centered at `y`.
- `EuclideanSpace.radialProjSet`, `EuclideanSpace.radialProjSet_def`,
  `EuclideanSpace.mem_radialProjSet_iff`, `EuclideanSpace.radialProjSet_empty`,
  `EuclideanSpace.radialProjSet_singleton_self`, `EuclideanSpace.radialProjSet_mono`,
  `EuclideanSpace.image_coe_radialProjSet`, `EuclideanSpace.radialProjSet_image_add_right`:
  unit-sphere radial projection set of `E \ {y}` and its basic functorial and translation API.
- `MeasureTheory.dimH_image_coe_radialProjSet`,
  `MeasureTheory.hausdorffMeasure_image_coe_radialProjSet`,
  `MeasureTheory.dimH_euclidean_le`, `MeasureTheory.dimH_euclidean_lt_top`,
  `MeasureTheory.dimH_radialProjSet_le_sub_one`, `MeasureTheory.dimH_radialProjSet_lt_top`,
  `MeasureTheory.dimH_radialProjSet_lt_ofReal_iff`: isometric comparison with ambient images and
  finiteness/sphere-dimension bounds.
- `MeasureTheory.dimH_radialProjSet_le`, `MeasureTheory.dimH_prod_Icc_le_add_one`,
  `MeasureTheory.dimH_diff_singleton_le_dimH_radialProjSet_add_one`,
  `MeasureTheory.dimH_le_dimH_radialProjSet_add_one`: universal Lipschitz shell upper bound,
  extended-metric unit-interval product bound, and radial cone dimension bound.
- `MeasureTheory.radialProj_large_exceptional_eq_empty_of_nonpos`,
  `MeasureTheory.radialProj_lt_self_eq_empty_of_dimH_eq_zero`,
  `MeasureTheory.dimH_radialProj_lt_self_eq_zero_of_dimH_eq_zero`,
  `MeasureTheory.radialProj_hausdorffMeasure_zero_eq_empty_of_dimH_pos`,
  `MeasureTheory.radialProj_hausdorffMeasure_zero_eq_empty_fin_one`: unconditional emptiness of
  exceptional center sets in nonpositive-exponent, zero-dimensional, and one-dimensional regimes.
- `MeasureTheory.le_dimH_radialProj_exceptional_coordSubspace`,
  `MeasureTheory.exists_measurableSet_dimH_radialProj_lt_self_gt_zero`,
  `MeasureTheory.exists_measurableSet_dimH_radialProj_lt_half_gt`: sharpness on $k$-dimensional
  coordinate subspaces and planar Borel counterexamples showing necessity of the dimension-range
  hypotheses in small-set and large-set radial projection theorems.

## Source correspondence

- `EuclideanSpace.radialProj`, `EuclideanSpace.radialProjSet`,
  `MeasureTheory.dimH_radialProjSet_le`, `MeasureTheory.dimH_prod_Icc_le_add_one`,
  `MeasureTheory.dimH_diff_singleton_le_dimH_radialProjSet_add_one`,
  `MeasureTheory.le_dimH_radialProj_exceptional_coordSubspace`
- `EuclideanSpace.radialProj`, `EuclideanSpace.radialProj_def`,
  `EuclideanSpace.radialProj_self`, `EuclideanSpace.norm_radialProj_of_ne`,
  `EuclideanSpace.radialProj_mem_sphere_of_ne`, `EuclideanSpace.radialProjSet`,
  `EuclideanSpace.radialProjSet_def`, `EuclideanSpace.mem_radialProjSet_iff`,
  `EuclideanSpace.radialProjSet_empty`, `EuclideanSpace.radialProjSet_singleton_self`,
  `EuclideanSpace.radialProjSet_mono`, `EuclideanSpace.image_coe_radialProjSet`
- `EuclideanSpace.radialProj_add_right`,
  `EuclideanSpace.radialProjSet_image_add_right`, `MeasureTheory.dimH_image_coe_radialProjSet`,
  `MeasureTheory.hausdorffMeasure_image_coe_radialProjSet`, `MeasureTheory.dimH_euclidean_le`,
  `MeasureTheory.dimH_euclidean_lt_top`, `MeasureTheory.dimH_radialProjSet_le_sub_one`,
  `MeasureTheory.dimH_radialProjSet_lt_top`, `MeasureTheory.dimH_radialProjSet_lt_ofReal_iff`,
  `MeasureTheory.dimH_radialProjSet_le`, `MeasureTheory.dimH_prod_Icc_le_add_one`,
  `MeasureTheory.dimH_diff_singleton_le_dimH_radialProjSet_add_one`,
  `MeasureTheory.dimH_le_dimH_radialProjSet_add_one`
-
  `MeasureTheory.radialProj_large_exceptional_eq_empty_of_nonpos`,
  `MeasureTheory.radialProj_lt_self_eq_empty_of_dimH_eq_zero`,
  `MeasureTheory.dimH_radialProj_lt_self_eq_zero_of_dimH_eq_zero`,
  `MeasureTheory.radialProj_hausdorffMeasure_zero_eq_empty_of_dimH_pos`,
  `MeasureTheory.radialProj_hausdorffMeasure_zero_eq_empty_fin_one`
-
  `MeasureTheory.le_dimH_radialProj_exceptional_coordSubspace`,
  `MeasureTheory.exists_measurableSet_dimH_radialProj_lt_self_gt_zero`,
  `MeasureTheory.exists_measurableSet_dimH_radialProj_lt_half_gt`

## References

* Paige Bright, Ben Lund, Thang Pham, *On a radial projection conjecture and pinned directions
  in finite spaces*, arXiv:2311.05127 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped ENNReal NNReal Topology

namespace EuclideanSpace

/-! ### Point-level and set-level Euclidean radial projections -/

/-- The Euclidean radial projection $\pi^y(x) := \|x - y\|^{-1}(x - y)$ on $\mathbb{R}^d$ centered
at $y$, taking value $0$ at $x = y$ and projecting every $x \neq y$ onto the unit sphere
$S^{d - 1}$. -/
noncomputable def radialProj {d : ℕ} (y x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖x - y‖⁻¹ • (x - y)

/-- Definitional unfolding of `EuclideanSpace.radialProj`. -/
lemma radialProj_def {d : ℕ} (y x : EuclideanSpace ℝ (Fin d)) :
    radialProj y x = ‖x - y‖⁻¹ • (x - y) :=
  rfl

@[simp, grind =]
lemma radialProj_self {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    radialProj y y = 0 := by
  simp [radialProj_def]

/-- For every point `x ≠ y` in `EuclideanSpace ℝ (Fin d)`, `radialProj y x` has unit Euclidean
norm. -/
theorem norm_radialProj_of_ne {d : ℕ} {y x : EuclideanSpace ℝ (Fin d)} (h : x ≠ y) :
    ‖radialProj y x‖ = 1 := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [radialProj_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- For every point `x ≠ y` in `EuclideanSpace ℝ (Fin d)`, `radialProj y x` belongs to the Euclidean
unit sphere `Metric.sphere 0 1`. -/
theorem radialProj_mem_sphere_of_ne {d : ℕ} {y x : EuclideanSpace ℝ (Fin d)} (h : x ≠ y) :
    radialProj y x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact norm_radialProj_of_ne h

/-- Simultaneous translation of the center `y` and target `x` by `v` leaves `radialProj`
unchanged. -/
@[simp, grind =]
theorem radialProj_add_right {d : ℕ} (y x v : EuclideanSpace ℝ (Fin d)) :
    radialProj (y + v) (x + v) = radialProj y x := by
  rw [radialProj_def, radialProj_def, add_sub_add_right_eq_sub]

/-- The spherical radial projection image $\pi^y(E) \subseteq S^{d - 1}$ of a subset
$E \subseteq \mathbb{R}^d$ from center $y \in \mathbb{R}^d$, consisting of all unit directions
$\pi^y(x)$ for $x \in E \setminus \{y\}$. -/
def radialProjSet {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
    ∃ x ∈ E \ {y}, (u : EuclideanSpace ℝ (Fin d)) = radialProj y x}

/-- Definitional unfolding of `EuclideanSpace.radialProjSet`. -/
lemma radialProjSet_def {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    radialProjSet y E =
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ∃ x ∈ E \ {y}, (u : EuclideanSpace ℝ (Fin d)) = radialProj y x} :=
  rfl

@[simp, grind =]
lemma mem_radialProjSet_iff {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    u ∈ radialProjSet y E ↔
      ∃ x ∈ E \ {y}, (u : EuclideanSpace ℝ (Fin d)) = radialProj y x :=
  Iff.rfl

@[simp, grind =]
lemma radialProjSet_empty {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    radialProjSet y (∅ : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
  ext u
  simp

@[simp, grind =]
lemma radialProjSet_singleton_self {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    radialProjSet y ({y} : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
  ext u
  simp

/-- Monotonicity of `EuclideanSpace.radialProjSet` with respect to set inclusion. -/
@[gcongr, mono]
theorem radialProjSet_mono {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    {E F : Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ F) :
    radialProjSet y E ⊆ radialProjSet y F := by
  intro u hu
  rcases mem_radialProjSet_iff.mp hu with ⟨x, hx, hux⟩
  exact mem_radialProjSet_iff.mpr ⟨x, ⟨hEF hx.1, hx.2⟩, hux⟩

/-- Under the canonical inclusion of the unit sphere into `EuclideanSpace ℝ (Fin d)`, the image of
`radialProjSet y E` equals `radialProj y '' (E \ {y})`. -/
theorem image_coe_radialProjSet {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    Subtype.val '' radialProjSet y E = radialProj y '' (E \ {y}) := by
  ext v
  simp only [mem_image, mem_radialProjSet_iff]
  constructor
  · rintro ⟨u, ⟨x, hx, hux⟩, rfl⟩
    exact ⟨x, hx, hux.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨radialProj y x, radialProj_mem_sphere_of_ne hx.2⟩, ⟨x, hx, rfl⟩, rfl⟩

/-- Translation covariance of `EuclideanSpace.radialProjSet`: translating both the center `y` and
the set `E` by `v` preserves the spherical radial projection set. -/
@[grind =]
theorem radialProjSet_image_add_right {d : ℕ} (y v : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    radialProjSet (y + v) ((· + v) '' E) = radialProjSet y E := by
  ext u
  simp only [mem_radialProjSet_iff, mem_sdiff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨⟨x, hxE, rfl⟩, hne⟩, hux⟩
    have hxy : x ≠ y := fun h ↦ hne (congrArg (· + v) h)
    rw [radialProj_add_right] at hux
    exact ⟨x, ⟨hxE, hxy⟩, hux⟩
  · rintro ⟨x, ⟨hxE, hxy⟩, hux⟩
    refine ⟨x + v, ⟨⟨x, hxE, rfl⟩, fun h ↦ hxy (add_right_cancel h)⟩, ?_⟩
    rwa [radialProj_add_right]

end EuclideanSpace

namespace MeasureTheory

/-! ### Isometric ambient comparison and universal range bounds -/

/-- Isometric invariance of Hausdorff dimension under the subtype inclusion of
`EuclideanSpace.radialProjSet y E` into `EuclideanSpace ℝ (Fin d)`. -/
@[simp]
theorem dimH_image_coe_radialProjSet {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    dimH (Subtype.val '' EuclideanSpace.radialProjSet y E) =
      dimH (EuclideanSpace.radialProjSet y E) :=
  isometry_subtypeVal.dimH_image _

/-- Isometric invariance of the `s`-dimensional Hausdorff measure (`0 ≤ s`) under the subtype
inclusion of `EuclideanSpace.radialProjSet y E` into `EuclideanSpace ℝ (Fin d)`. -/
theorem hausdorffMeasure_image_coe_radialProjSet {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (y : EuclideanSpace ℝ (Fin d)) (E : Set (EuclideanSpace ℝ (Fin d))) :
    μH[s] (Subtype.val '' EuclideanSpace.radialProjSet y E) =
      μH[s] (EuclideanSpace.radialProjSet y E) :=
  isometry_subtypeVal.hausdorffMeasure_image (Or.inl hs) _

/-- Every subset `E` of `EuclideanSpace ℝ (Fin d)` has Hausdorff dimension at most `d`. -/
theorem dimH_euclidean_le {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    dimH E ≤ d := by
  calc dimH E ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin d))) := dimH_mono (subset_univ E)
    _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Real.dimH_univ_eq_finrank _
    _ = d := by rw [finrank_euclideanSpace_fin]

/-- Every subset `E` of `EuclideanSpace ℝ (Fin d)` has finite Hausdorff dimension. -/
theorem dimH_euclidean_lt_top {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    dimH E < ⊤ :=
  (dimH_euclidean_le E).trans_lt (ENNReal.natCast_lt_top d)

/-- When `1 ≤ d`, the radial projection set `EuclideanSpace.radialProjSet y E` inside the unit
sphere $S^{d - 1}$ has Hausdorff dimension at most `d - 1`. -/
theorem dimH_radialProjSet_le_sub_one {d : ℕ} (hd : 1 ≤ d)
    (y : EuclideanSpace ℝ (Fin d)) (E : Set (EuclideanSpace ℝ (Fin d))) :
    dimH (EuclideanSpace.radialProjSet y E) ≤ (d : ℝ≥0∞) - 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hsub : Subtype.val '' EuclideanSpace.radialProjSet y E ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rintro _ ⟨u, _, rfl⟩
    exact u.property
  calc dimH (EuclideanSpace.radialProjSet y E)
      = dimH (Subtype.val '' EuclideanSpace.radialProjSet y E) :=
        (dimH_image_coe_radialProjSet y E).symm
    _ ≤ dimH (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := dimH_mono hsub
    _ = (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 : ℕ) := dimH_sphere_eq 0 zero_lt_one
    _ = (d - 1 : ℕ) := by rw [finrank_euclideanSpace_fin]
    _ = (d : ℝ≥0∞) - 1 := by rw [ENNReal.natCast_sub, Nat.cast_one]

/-- For every ambient dimension `d : ℕ`, `EuclideanSpace.radialProjSet y E` has finite Hausdorff
dimension. -/
theorem dimH_radialProjSet_lt_top {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    dimH (EuclideanSpace.radialProjSet y E) < ⊤ := by
  rw [← dimH_image_coe_radialProjSet]
  exact dimH_euclidean_lt_top _

/-- Comparing `dimH (EuclideanSpace.radialProjSet y E)` against `ENNReal.ofReal s` is equivalent to
comparing its finite real Hausdorff dimension against `s : ℝ`. -/
@[simp, grind =]
theorem dimH_radialProjSet_lt_ofReal_iff {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ) :
    dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal s ↔
      (dimH (EuclideanSpace.radialProjSet y E)).toReal < s :=
  ENNReal.lt_ofReal_iff_toReal_lt (dimH_radialProjSet_lt_top y E).ne

/-! ### Universal Lipschitz shell bound and radial cone product bound -/

private lemma lipschitzOnWith_radialProj_shell {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    LipschitzOnWith ⟨2 / r, by positivity⟩ (EuclideanSpace.radialProj y)
      {x : EuclideanSpace ℝ (Fin d) | r ≤ ‖x - y‖} := by
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  set z₁ : EuclideanSpace ℝ (Fin d) := x₁ - y
  set z₂ : EuclideanSpace ℝ (Fin d) := x₂ - y
  have hz₁_pos : 0 < ‖z₁‖ := hr.trans_le hx₁
  have hz₂_pos : 0 < ‖z₂‖ := hr.trans_le hx₂
  change dist (‖z₁‖⁻¹ • z₁) (‖z₂‖⁻¹ • z₂) ≤ (2 / r) * dist x₁ x₂
  rw [dist_eq_norm, dist_eq_norm, show x₁ - x₂ = z₁ - z₂ by simp [z₁, z₂]]
  have hdecomp : ‖z₁‖⁻¹ • z₁ - ‖z₂‖⁻¹ • z₂ = ‖z₁‖⁻¹ • (z₁ - z₂) + (‖z₁‖⁻¹ - ‖z₂‖⁻¹) • z₂ := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hterm₁ : ‖‖z₁‖⁻¹ • (z₁ - z₂)‖ = ‖z₁ - z₂‖ / ‖z₁‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz₁_pos), inv_mul_eq_div]
  have hterm₂ : ‖(‖z₁‖⁻¹ - ‖z₂‖⁻¹) • z₂‖ ≤ ‖z₁ - z₂‖ / ‖z₁‖ := by
    have hcalc : |‖z₁‖⁻¹ - ‖z₂‖⁻¹| * ‖z₂‖ = |‖z₁‖ - ‖z₂‖| / ‖z₁‖ := by
      rw [inv_sub_inv hz₁_pos.ne' hz₂_pos.ne', abs_div, abs_mul,
        abs_of_pos hz₁_pos, abs_of_pos hz₂_pos, abs_sub_comm]
      have hz₂_ne := hz₂_pos.ne'
      field_simp
    rw [norm_smul, Real.norm_eq_abs, hcalc]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le z₁ z₂) hz₁_pos.le
  calc ‖‖z₁‖⁻¹ • z₁ - ‖z₂‖⁻¹ • z₂‖
      ≤ ‖‖z₁‖⁻¹ • (z₁ - z₂)‖ + ‖(‖z₁‖⁻¹ - ‖z₂‖⁻¹) • z₂‖ :=
        hdecomp ▸ norm_add_le _ _
    _ ≤ ‖z₁ - z₂‖ / ‖z₁‖ + ‖z₁ - z₂‖ / ‖z₁‖ := add_le_add hterm₁.le hterm₂
    _ = (2 / ‖z₁‖) * ‖z₁ - z₂‖ := by ring
    _ ≤ (2 / r) * ‖z₁ - z₂‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two hr hx₁) (norm_nonneg _)

/-- **Universal Lipschitz radial projection bound.** For every center `y` and subset `E` in
`EuclideanSpace ℝ (Fin d)`, the spherical radial projection satisfies
`dimH (EuclideanSpace.radialProjSet y E) ≤ dimH E`. -/
theorem dimH_radialProjSet_le {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    dimH (EuclideanSpace.radialProjSet y E) ≤ dimH E := by
  rw [← dimH_image_coe_radialProjSet, EuclideanSpace.image_coe_radialProjSet]
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ {x : EuclideanSpace ℝ (Fin d) | ((n : ℝ) + 1)⁻¹ ≤ ‖x - y‖}
  have hcov : E \ {y} ⊆ ⋃ n : ℕ, E ∩ S n := by
    rintro x ⟨hxE, hxy⟩
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x - y‖⁻¹
    refine mem_iUnion.mpr ⟨n, hxE, ?_⟩
    exact inv_le_of_inv_le₀ hpos (hn.le.trans (by linarith))
  calc dimH (EuclideanSpace.radialProj y '' (E \ {y}))
      ≤ dimH (⋃ n : ℕ, EuclideanSpace.radialProj y '' (E ∩ S n)) :=
        dimH_mono ((image_mono hcov).trans image_iUnion.le)
    _ = ⨆ n : ℕ, dimH (EuclideanSpace.radialProj y '' (E ∩ S n)) := dimH_iUnion _
    _ ≤ dimH E := iSup_le fun n ↦ by
        have hr : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        have hsub : E ∩ S n ⊆ S n := inter_subset_right
        have hlip := (lipschitzOnWith_radialProj_shell y hr).mono hsub
        exact hlip.dimH_image_le.trans (dimH_mono inter_subset_left)

private lemma ediam_prod_Icc_le {X : Type*} [PseudoEMetricSpace X] {U : Set X} {a r : ℝ}
    (hU : Metric.ediam U ≤ ENNReal.ofReal r) :
    Metric.ediam (U ×ˢ Icc a (a + r)) ≤ ENNReal.ofReal r := by
  refine Metric.ediam_le fun p hp q hq ↦ ?_
  rw [Prod.edist_eq]
  refine max_le ((Metric.edist_le_ediam_of_mem hp.1 hq.1).trans hU) ?_
  have hsub : Metric.ediam (Icc a (a + r)) = ENNReal.ofReal r := by
    rw [Real.ediam_Icc, add_sub_cancel_left]
  exact (Metric.edist_le_ediam_of_mem hp.2 hq.2).trans_eq hsub

private lemma subset_iUnion_Icc_subdiv {r : ℝ} (hr : 0 < r) :
    Icc (0 : ℝ) 1 ⊆ ⋃ m ∈ Finset.range (⌊1 / r⌋₊ + 1), Icc ((m : ℝ) * r) (((m : ℝ) + 1) * r) := by
  intro t ht
  have hdiv_nonneg : 0 ≤ t / r := div_nonneg ht.1 hr.le
  have hdiv_le : t / r ≤ 1 / r := div_le_div_of_nonneg_right ht.2 hr.le
  let m : ℕ := ⌊t / r⌋₊
  have hm_lt : m < ⌊1 / r⌋₊ + 1 := Nat.lt_succ_of_le (Nat.floor_mono hdiv_le)
  refine mem_biUnion (Finset.mem_range.mpr hm_lt) ⟨?_, ?_⟩
  · exact (le_div_iff₀ hr).mp (Nat.floor_le hdiv_nonneg)
  · exact ((div_le_iff₀ hr).mp (Nat.lt_floor_add_one (t / r)).le)

private lemma hausdorffMeasure_prod_Icc_eq_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {K : Set X} {s : ℝ} (hs_pos : 0 < s)
    (hK_zero : μH[s] K = 0) :
    μH[s + 1] (K ×ˢ Icc (0 : ℝ) 1) = 0 := by
  classical
  rw [← nonpos_iff_eq_zero, Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun R hR ↦ le_of_forall_pos_le_add fun ε hε_pos ↦ ?_
  rw [zero_add]
  by_cases hε_top : ε = ⊤
  · exact hε_top ▸ le_top
  have hε4_pos : (0 : ℝ≥0∞) < ε / 4 := ENNReal.div_pos hε_pos.ne' (by norm_num)
  set δ : ℝ≥0∞ := min R (1 / 2)
  have hδ_pos : 0 < δ := lt_min hR (by norm_num)
  have hδ_le_R : δ ≤ R := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ2_pos : 0 < δ / 2 := ENNReal.div_pos hδ_pos.ne' (by norm_num)
  have hδ2_le_δ : δ / 2 ≤ δ :=
    ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le one_le_two)
  have hex_cov : ∃ U : ℕ → Set X, K ⊆ ⋃ n, U n ∧ (∀ n, Metric.ediam (U n) ≤ δ / 2) ∧
      (∑' n, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s) < ε / 4 := by
    have hiInf_le :
        (⨅ (U : ℕ → Set X) (_ : K ⊆ ⋃ n, U n) (_ : ∀ n, Metric.ediam (U n) ≤ δ / 2),
          ∑' n, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s) < ε / 4 := by
      refine (le_of_le_of_eq ?_ hK_zero).trans_lt hε4_pos
      rw [Measure.hausdorffMeasure_apply]
      exact le_iSup₂_of_le (δ / 2) hδ2_pos le_rfl
    simpa only [iInf_lt_iff, exists_prop] using hiInf_le
  rcases hex_cov with ⟨U, hU_cov, hU_diam, hU_sum⟩
  let η : ℕ → ℝ≥0∞ := fun n ↦
    min (δ / 2) ((ε / 4 / (2 : ℝ≥0∞) ^ (n + 1)) ^ (1 / s))
  let ρ : ℕ → ℝ≥0∞ := fun n ↦ max (Metric.ediam (U n)) (η n)
  have hρ_pos : ∀ n, 0 < ρ n := fun n ↦ by
    refine lt_of_lt_of_le (lt_min hδ2_pos (ENNReal.rpow_pos ?_ ?_)) (le_max_right _ _)
    · exact ENNReal.div_pos hε4_pos.ne' (ENNReal.pow_ne_top (by norm_num))
    · exact ENNReal.div_ne_top (ENNReal.div_ne_top hε_top (by norm_num)) (by positivity)
  have hρ_le_δ2 : ∀ n, ρ n ≤ δ / 2 := fun n ↦ max_le (hU_diam n) (min_le_left _ _)
  have hρ_lt_top : ∀ n, ρ n < ⊤ := fun n ↦
    (hρ_le_δ2 n).trans_lt (hδ2_le_δ.trans_lt (hδ_le_half.trans_lt (by norm_num)))
  let r : ℕ → ℝ := fun n ↦ (ρ n).toReal
  have hr_pos : ∀ n, 0 < r n := fun n ↦ ENNReal.toReal_pos (hρ_pos n).ne' (hρ_lt_top n).ne
  have hofReal_r : ∀ n, ENNReal.ofReal (r n) = ρ n := fun n ↦ ENNReal.ofReal_toReal (hρ_lt_top n).ne
  have hr_le_one : ∀ n, r n ≤ 1 := fun n ↦ by
    have hle : ρ n ≤ 1 := (hρ_le_δ2 n).trans (hδ2_le_δ.trans (hδ_le_half.trans (by norm_num)))
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  let M : ℕ → ℕ := fun n ↦ ⌊1 / r n⌋₊ + 1
  let cell : ℕ × ℕ → Set (X × ℝ) := fun p ↦
    if (U p.1).Nonempty ∧ p.2 < M p.1 then
      U p.1 ×ˢ Icc ((p.2 : ℝ) * r p.1) (((p.2 : ℝ) + 1) * r p.1)
    else ∅
  let T : ℕ → Set (X × ℝ) := fun k ↦ cell (Nat.unpair k)
  have hT_cov : K ×ˢ Icc (0 : ℝ) 1 ⊆ ⋃ k, T k := by
    rintro ⟨x, t⟩ ⟨hxK, ht⟩
    rcases mem_iUnion.mp (hU_cov hxK) with ⟨n, hxU⟩
    have hUne : (U n).Nonempty := ⟨x, hxU⟩
    rcases mem_iUnion₂.mp (subset_iUnion_Icc_subdiv (hr_pos n) ht) with ⟨m, hm_mem, htm⟩
    have hm_lt : m < M n := Finset.mem_range.mp hm_mem
    refine mem_iUnion.mpr ⟨Nat.pair n m, ?_⟩
    simp only [T, Nat.unpair_pair, cell, hUne, hm_lt, and_self, ↓reduceIte]
    exact ⟨hxU, htm⟩
  have hT_diam : ∀ k, Metric.ediam (T k) ≤ R := fun k ↦ by
    dsimp only [T, cell]
    split_ifs with h
    · set n := (Nat.unpair k).1
      set m := (Nat.unpair k).2
      have h1 : Metric.ediam (U n) ≤ ENNReal.ofReal (r n) :=
        (hofReal_r n).symm ▸ le_max_left _ _
      rw [show ((m : ℝ) + 1) * r n = (m : ℝ) * r n + r n by ring]
      exact (ediam_prod_Icc_le h1).trans
        ((hofReal_r n).le.trans ((hρ_le_δ2 n).trans (hδ2_le_δ.trans hδ_le_R)))
    · simp
  refine iInf₂_le_of_le T hT_cov (iInf_le_of_le hT_diam ?_)
  let g : ℕ × ℕ → ℝ≥0∞ := fun p ↦
    ⨆ _ : (cell p).Nonempty, Metric.ediam (cell p) ^ (s + 1)
  have htsum_pair : (∑' k : ℕ, ⨆ _ : (T k).Nonempty, Metric.ediam (T k) ^ (s + 1)) =
      ∑' n : ℕ, ∑' m : ℕ, g (n, m) :=
    (Equiv.tsum_eq Nat.pairEquiv.symm g).trans (tsum_prod (f := fun n m ↦ g (n, m)))
  rw [htsum_pair]
  have hinner : ∀ n : ℕ, (∑' m : ℕ, g (n, m)) ≤
      2 * (⨆ _ : (U n).Nonempty, ρ n ^ s) := fun n ↦ by
    by_cases hUne : (U n).Nonempty
    · simp only [hUne, ciSup_pos]
      have hfin : (∑' m : ℕ, g (n, m)) = ∑ m ∈ Finset.range (M n), g (n, m) :=
        tsum_eq_sum fun m hm ↦ by simp [g, cell, Finset.mem_range.not.mp hm]
      rw [hfin]
      have hterm_le : ∀ m ∈ Finset.range (M n),
          g (n, m) ≤ ENNReal.ofReal (r n ^ (s + 1)) := by
        intro m hm
        have hm_lt : m < M n := Finset.mem_range.mp hm
        refine iSup_le fun _ ↦ ?_
        have hcell_diam : Metric.ediam (cell (n, m)) ≤ ENNReal.ofReal (r n) := by
          simp only [cell, hUne, hm_lt, and_self, ↓reduceIte]
          rw [show ((m : ℝ) + 1) * r n = (m : ℝ) * r n + r n by ring]
          exact ediam_prod_Icc_le ((hofReal_r n).symm ▸ le_max_left _ _)
        exact (ENNReal.rpow_le_rpow hcell_diam (by positivity)).trans_eq
          (ENNReal.ofReal_rpow_of_pos (hr_pos n))
      calc (∑ m ∈ Finset.range (M n), g (n, m))
          ≤ ∑ _m ∈ Finset.range (M n), ENNReal.ofReal (r n ^ (s + 1)) :=
            Finset.sum_le_sum hterm_le
        _ = ENNReal.ofReal ((M n : ℝ) * r n ^ (s + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (2 * r n ^ s) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hM_le : (M n : ℝ) ≤ 2 / r n := by
              have hfl : (⌊1 / r n⌋₊ : ℝ) ≤ 1 / r n := Nat.floor_le (by positivity)
              have hone : 1 ≤ 1 / r n := (one_le_div (hr_pos n)).mpr (hr_le_one n)
              change ((⌊1 / r n⌋₊ + 1 : ℕ) : ℝ) ≤ 2 / r n
              push_cast
              exact (add_le_add hfl hone).trans_eq (by ring)
            calc (M n : ℝ) * r n ^ (s + 1)
                ≤ (2 / r n) * (r n ^ s * r n) := by
                  rw [Real.rpow_add (hr_pos n), Real.rpow_one]
                  exact mul_le_mul_of_nonneg_right hM_le (by positivity)
              _ = 2 * r n ^ s := by
                  have hr_ne := (hr_pos n).ne'
                  field_simp
        _ = 2 * ρ n ^ s := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
              ← ENNReal.ofReal_rpow_of_pos (hr_pos n), hofReal_r n]
    · simp [g, cell, hUne]
  have hρ_rpow_le : ∀ n : ℕ, (⨆ _ : (U n).Nonempty, ρ n ^ s) ≤
      (⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s) +
        ε / 4 / (2 : ℝ≥0∞) ^ (n + 1) := fun n ↦ by
    by_cases hUne : (U n).Nonempty
    · simp only [hUne, ciSup_pos]
      have hmax : ρ n ^ s = max (Metric.ediam (U n) ^ s) (η n ^ s) := by
        rcases le_total (Metric.ediam (U n)) (η n) with hle | hle
        · rw [show ρ n = η n from max_eq_right hle,
            max_eq_right (ENNReal.rpow_le_rpow hle hs_pos.le)]
        · rw [show ρ n = Metric.ediam (U n) from max_eq_left hle,
            max_eq_left (ENNReal.rpow_le_rpow hle hs_pos.le)]
      have hη_le : η n ^ s ≤ ε / 4 / (2 : ℝ≥0∞) ^ (n + 1) := by
        calc η n ^ s
            ≤ ((ε / 4 / (2 : ℝ≥0∞) ^ (n + 1)) ^ (1 / s)) ^ s :=
              ENNReal.rpow_le_rpow (min_le_right _ _) hs_pos.le
          _ = ε / 4 / (2 : ℝ≥0∞) ^ (n + 1) := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one]
      rw [hmax]
      exact (max_le le_self_add le_add_self).trans (add_le_add le_rfl hη_le)
    · simp [hUne]
  have hgeom : (∑' n : ℕ, ε / 4 / (2 : ℝ≥0∞) ^ (n + 1)) = ε / 4 := by
    have hrew : (fun n : ℕ ↦ ε / 4 / (2 : ℝ≥0∞) ^ (n + 1)) =
        fun n : ℕ ↦ (ε / 4) * ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) :=
      funext fun n ↦ by rw [div_eq_mul_inv, ENNReal.inv_pow]
    have hsum_inv : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)) = 1 := by
      have h1 : (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1)) =
          fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n :=
        funext fun n ↦ by rw [pow_succ']
      rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
        show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    rw [hrew, ENNReal.tsum_mul_left, hsum_inv, mul_one]
  calc (∑' n : ℕ, ∑' m : ℕ, g (n, m))
      ≤ ∑' n : ℕ, 2 * (⨆ _ : (U n).Nonempty, ρ n ^ s) := tsum_le_tsum hinner
    _ = 2 * ∑' n : ℕ, ⨆ _ : (U n).Nonempty, ρ n ^ s := ENNReal.tsum_mul_left
    _ ≤ 2 * ∑' n : ℕ, ((⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s) +
          ε / 4 / (2 : ℝ≥0∞) ^ (n + 1)) := by
        gcongr with n
        exact hρ_rpow_le n
    _ = 2 * ((∑' n : ℕ, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s) +
          ε / 4) := by rw [tsum_add, hgeom]
    _ ≤ 2 * (ε / 4 + ε / 4) := by gcongr
    _ ≤ ε := by
        have hcalc : (2 : ℝ≥0∞) * (ε / 4 + ε / 4) = ε := by
          rw [← two_mul, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num,
            ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
        exact hcalc.le

/-- **Unit-interval product Hausdorff dimension bound.** For every extended metric space `X` and
subset `K : Set X`, the product `K ×ˢ [0, 1]` in `X × ℝ` satisfies
`dimH (K ×ˢ Set.Icc (0 : ℝ) 1) ≤ dimH K + 1`. -/
theorem dimH_prod_Icc_le_add_one {X : Type*} [EMetricSpace X] (K : Set X) :
    dimH (K ×ˢ Icc (0 : ℝ) 1) ≤ dimH K + 1 := by
  borelize X
  refine dimH_le fun q hq ↦ ?_
  by_contra! hlt
  have hq_gt_one : (1 : ℝ≥0∞) < q := le_add_self.trans_lt hlt
  have hq_one_lt : (1 : ℝ≥0) < q := by exact_mod_cast hq_gt_one
  have hK_lt_sub : dimH K < ((q - 1 : ℝ≥0) : ℝ≥0∞) := by
    have h1 : ((q - 1 : ℝ≥0) : ℝ≥0∞) + 1 = q := by
      rw [ENNReal.coe_sub, ENNReal.coe_one, tsub_add_cancel_of_le hq_gt_one.le]
    exact (ENNReal.add_lt_add_iff_right ENNReal.one_ne_top).mp (hlt.trans_eq h1.symm)
  obtain ⟨s, hs_gt, hs_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hK_lt_sub
  have hs_pos_nn : (0 : ℝ≥0) < s := by exact_mod_cast (zero_le : 0 ≤ dimH K).trans_lt hs_gt
  have hs_add_le_q : (s : ℝ) + 1 ≤ q := by
    have hlt_nn : s < q - 1 := by exact_mod_cast hs_lt
    exact_mod_cast (le_tsub_iff_right hq_one_lt.le).mp hlt_nn.le
  have hprod_zero : μH[(s : ℝ) + 1] (K ×ˢ Icc (0 : ℝ) 1) = 0 :=
    hausdorffMeasure_prod_Icc_eq_zero hs_pos_nn (hausdorffMeasure_of_dimH_lt hs_gt)
  have hq_zero : μH[(q : ℝ)] (K ×ˢ Icc (0 : ℝ) 1) = 0 :=
    le_antisymm ((Measure.hausdorffMeasure_mono hs_add_le_q _).trans_eq hprod_zero) zero_le
  exact ENNReal.zero_ne_top (hq_zero.symm.trans hq)

/-- **Universal radial cone Hausdorff dimension bound (punctured form).** For every center `y` and
subset `E` in `EuclideanSpace ℝ (Fin d)`,
`dimH (E \ {y}) ≤ dimH (EuclideanSpace.radialProjSet y E) + 1`. -/
theorem dimH_diff_singleton_le_dimH_radialProjSet_add_one {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) (E : Set (EuclideanSpace ℝ (Fin d))) :
    dimH (E \ {y}) ≤ dimH (EuclideanSpace.radialProjSet y E) + 1 := by
  set K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    EuclideanSpace.radialProjSet y E
  let Φ : ℤ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ → EuclideanSpace ℝ (Fin d) :=
    fun k p ↦ y + ((2 : ℝ) ^ k * (1 + p.2)) • (p.1 : EuclideanSpace ℝ (Fin d))
  have hlip : ∀ k : ℤ, LipschitzOnWith ⟨3 * (2 : ℝ) ^ k, by positivity⟩ (Φ k)
      (K ×ˢ Icc (0 : ℝ) 1) := fun k ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_
    simp only [dist_eq_norm, Φ, add_sub_add_left_eq_sub]
    have hdecomp : ((2 : ℝ) ^ k * (1 + p₁.2)) • (p₁.1 : EuclideanSpace ℝ (Fin d)) -
        ((2 : ℝ) ^ k * (1 + p₂.2)) • (p₂.1 : EuclideanSpace ℝ (Fin d)) =
        (2 : ℝ) ^ k • ((1 + p₁.2) • ((p₁.1 : EuclideanSpace ℝ (Fin d)) - p₂.1) +
          (p₁.2 - p₂.2) • (p₂.1 : EuclideanSpace ℝ (Fin d))) := by
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have ht₁_pos : 0 ≤ 1 + p₁.2 := by linarith [hp₁.2.1]
    have ht₁_le : 1 + p₁.2 ≤ 2 := by linarith [hp₁.2.2]
    have hp₂_norm : ‖(p₂.1 : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    have hfst_le : ‖(p₁.1 : EuclideanSpace ℝ (Fin d)) - p₂.1‖ ≤ dist p₁ p₂ := by
      rw [← dist_eq_norm, ← Subtype.dist_eq, Prod.dist_eq]
      exact le_max_left _ _
    have hsnd_le : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_right _ _
    calc ‖((2 : ℝ) ^ k * (1 + p₁.2)) • (p₁.1 : EuclideanSpace ℝ (Fin d)) -
          ((2 : ℝ) ^ k * (1 + p₂.2)) • (p₂.1 : EuclideanSpace ℝ (Fin d))‖
        = (2 : ℝ) ^ k * ‖(1 + p₁.2) • ((p₁.1 : EuclideanSpace ℝ (Fin d)) - p₂.1) +
            (p₁.2 - p₂.2) • (p₂.1 : EuclideanSpace ℝ (Fin d))‖ := by
          rw [hdecomp, norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos zero_lt_two k)]
      _ ≤ (2 : ℝ) ^ k * ((1 + p₁.2) * ‖(p₁.1 : EuclideanSpace ℝ (Fin d)) - p₂.1‖ +
            |p₁.2 - p₂.2|) := by
          refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg zero_le_two k)
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₁_pos,
            norm_smul, Real.norm_eq_abs, hp₂_norm, mul_one]
      _ ≤ (2 : ℝ) ^ k * (2 * dist p₁ p₂ + dist p₁ p₂) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hsnd_le) (zpow_nonneg zero_le_two k)
          exact mul_le_mul ht₁_le hfst_le (norm_nonneg _) zero_le_two
      _ = 3 * (2 : ℝ) ^ k * dist p₁ p₂ := by ring
  have hcov : E \ {y} ⊆ ⋃ k : ℤ, Φ k '' (K ×ˢ Icc (0 : ℝ) 1) := by
    rintro x ⟨hxE, hxy⟩
    have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let k : ℤ := Int.log 2 ‖x - y‖
    have hk_low : (2 : ℝ) ^ k ≤ ‖x - y‖ := Int.zpow_log_le_self (by norm_num) hr_pos
    have hk_high : ‖x - y‖ ≤ (2 : ℝ) ^ (k + 1) :=
      (Int.lt_zpow_succ_log_self (by norm_num) ‖x - y‖).le
    have hk_pos : 0 < (2 : ℝ) ^ k := zpow_pos zero_lt_two k
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨EuclideanSpace.radialProj y x, EuclideanSpace.radialProj_mem_sphere_of_ne hxy⟩
    have huK : u ∈ K := EuclideanSpace.mem_radialProjSet_iff.mpr ⟨x, ⟨hxE, hxy⟩, rfl⟩
    let t : ℝ := ‖x - y‖ / (2 : ℝ) ^ k - 1
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨sub_nonneg.mpr ((one_le_div hk_pos).mpr hk_low), ?_⟩
      rw [sub_le_iff_le_add, one_add_one_eq_two, div_le_iff₀ hk_pos, mul_comm,
        ← zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      exact hk_high
    refine mem_iUnion.mpr ⟨k, (u, t), ⟨huK, ht_Icc⟩, ?_⟩
    simp only [Φ, u, t, add_sub_cancel, EuclideanSpace.radialProj_def, smul_smul]
    have h2_ne : (2 : ℝ) ^ k ≠ 0 := hk_pos.ne'
    have hr_ne : ‖x - y‖ ≠ 0 := hr_pos.ne'
    have hmul : (2 : ℝ) ^ k * (‖x - y‖ / (2 : ℝ) ^ k) * ‖x - y‖⁻¹ = 1 := by field_simp
    rw [hmul, one_smul, add_sub_cancel]
  calc dimH (E \ {y})
      ≤ dimH (⋃ k : ℤ, Φ k '' (K ×ˢ Icc (0 : ℝ) 1)) := dimH_mono hcov
    _ = ⨆ k : ℤ, dimH (Φ k '' (K ×ˢ Icc (0 : ℝ) 1)) := dimH_iUnion _
    _ ≤ dimH K + 1 :=
        iSup_le fun k ↦ (hlip k).dimH_image_le.trans (dimH_prod_Icc_le_add_one K)

/-- **Universal radial cone Hausdorff dimension bound.** For every center `y` and subset `E` in
`EuclideanSpace ℝ (Fin d)`, `dimH E ≤ dimH (EuclideanSpace.radialProjSet y E) + 1`. -/
theorem dimH_le_dimH_radialProjSet_add_one {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) (E : Set (EuclideanSpace ℝ (Fin d))) :
    dimH E ≤ dimH (EuclideanSpace.radialProjSet y E) + 1 := by
  have hsub : E ⊆ E \ {y} ∪ {y} := fun x hx ↦ by
    by_cases hxy : x = y
    · exact Or.inr (mem_singleton_iff.mpr hxy)
    · exact Or.inl ⟨hx, hxy⟩
  calc dimH E ≤ dimH (E \ {y} ∪ {y}) := dimH_mono hsub
    _ = dimH (E \ {y}) := by rw [dimH_union, dimH_singleton, max_eq_left zero_le]
    _ ≤ dimH (EuclideanSpace.radialProjSet y E) + 1 :=
        dimH_diff_singleton_le_dimH_radialProjSet_add_one y E

/-! ### Elementary unconditional regimes for exceptional center sets -/

/-- When `s ≤ d - 1` and `(d : ℝ) - 1 + s - (dimH E).toReal ≤ 0`, no center `y` in
`EuclideanSpace ℝ (Fin d)` satisfies
`dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal s`. -/
theorem radialProj_large_exceptional_eq_empty_of_nonpos {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : s ≤ (d : ℝ) - 1)
    (hnonpos : (d : ℝ) - 1 + s - (dimH E).toReal ≤ 0) :
    {y : EuclideanSpace ℝ (Fin d) |
      dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal s} = ∅ := by
  ext y
  simp only [mem_ofPred_eq, dimH_radialProjSet_lt_ofReal_iff, mem_empty_iff_false, iff_false,
    not_lt]
  by_cases hd : d ≤ 1
  · have hd_real : (d : ℝ) ≤ 1 := by exact_mod_cast hd
    have hs_nonpos : s ≤ 0 := by linarith
    exact hs_nonpos.trans ENNReal.toReal_nonneg
  · have hd2 : 2 ≤ d := by omega
    have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hcone := dimH_le_dimH_radialProjSet_add_one y E
    have hcone_real : (dimH E).toReal ≤ (dimH (EuclideanSpace.radialProjSet y E)).toReal + 1 := by
      have hne : dimH (EuclideanSpace.radialProjSet y E) + 1 ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨(dimH_radialProjSet_lt_top y E).ne, ENNReal.one_ne_top⟩
      have hmono := ENNReal.toReal_mono hne hcone
      rwa [ENNReal.toReal_add (dimH_radialProjSet_lt_top y E).ne ENNReal.one_ne_top,
        ENNReal.toReal_one] at hmono
    linarith

/-- If `dimH E = 0`, the strict dimension-drop exceptional set
`{y | dimH (EuclideanSpace.radialProjSet y E) < dimH E}` is empty. -/
theorem radialProj_lt_self_eq_empty_of_dimH_eq_zero {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : dimH E = 0) :
    {y : EuclideanSpace ℝ (Fin d) | dimH (EuclideanSpace.radialProjSet y E) < dimH E} = ∅ := by
  ext y
  simp [hE]

/-- If `dimH E = 0`, the strict dimension-drop exceptional set
`{y | dimH (EuclideanSpace.radialProjSet y E) < dimH E}` has Hausdorff dimension `0`. -/
theorem dimH_radialProj_lt_self_eq_zero_of_dimH_eq_zero {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : dimH E = 0) :
    dimH {y : EuclideanSpace ℝ (Fin d) | dimH (EuclideanSpace.radialProjSet y E) < dimH E} =
      0 := by
  rw [radialProj_lt_self_eq_empty_of_dimH_eq_zero hE, dimH_empty]

/-- Whenever `0 < dimH E`, `EuclideanSpace.radialProjSet y E` is nonempty for every center `y`, so
the `0`-dimensional Hausdorff visibility exceptional set is empty. -/
theorem radialProj_hausdorffMeasure_zero_eq_empty_of_dimH_pos {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : 0 < dimH E) :
    {y : EuclideanSpace ℝ (Fin d) |
      μH[(0 : ℝ)] (EuclideanSpace.radialProjSet y E) = 0} = ∅ := by
  ext y
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  have hdiff_ne : (E \ {y}).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
    exact (hE.trans_le ((dimH_mono hempty).trans_eq (dimH_singleton y))).false
  rcases hdiff_ne with ⟨x, hxE, hxy⟩
  have hne : (EuclideanSpace.radialProjSet y E).Nonempty :=
    ⟨⟨EuclideanSpace.radialProj y x, EuclideanSpace.radialProj_mem_sphere_of_ne hxy⟩,
      EuclideanSpace.mem_radialProjSet_iff.mpr ⟨x, ⟨hxE, hxy⟩, rfl⟩⟩
  have hge := Measure.one_le_hausdorffMeasure_zero_of_nonempty hne
  exact ne_of_gt (zero_lt_one.trans_le hge)

/-- In `EuclideanSpace ℝ (Fin 1)`, every subset `E` with `0 < dimH E` is radially visible in at
least one unit direction from every center `y`, so `{y | μH[0] (radialProjSet y E) = 0} = ∅`. -/
theorem radialProj_hausdorffMeasure_zero_eq_empty_fin_one
    {E : Set (EuclideanSpace ℝ (Fin 1))} (hE : 0 < dimH E) :
    {y : EuclideanSpace ℝ (Fin 1) |
      μH[(0 : ℝ)] (EuclideanSpace.radialProjSet y E) = 0} = ∅ :=
  radialProj_hausdorffMeasure_zero_eq_empty_of_dimH_pos hE

/-! ### Coordinate-subspace sharpness and planar Borel counterexamples -/

private noncomputable def coordExtendLinearIsometry {d k : ℕ} (hkd : k ≤ d) :
    EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap :=
    { toFun := fun w ↦ WithLp.toLp 2 (fun i : Fin d ↦ if h : i.val < k then w ⟨i.val, h⟩ else 0)
      map_add' := fun w₁ w₂ ↦ by
        ext i
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c w ↦ by
        ext i
        simp only [PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  norm_map' := fun w ↦ by
    set u : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d ↦ if h : i.val < k then w ⟨i.val, h⟩ else 0)
    change ‖u‖ = ‖w‖
    have hsq : ‖u‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let emb : Fin k ↪ Fin d := Fin.castLEEmb hkd
      have hsub : (Finset.univ : Finset (Fin d)).sum (fun i ↦ ‖u.ofLp i‖ ^ 2) =
          (Finset.univ.map emb).sum (fun i ↦ ‖u.ofLp i‖ ^ 2) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
        have hnot : ¬ i.val < k := fun hlt ↦
          hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [u, hnot]
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [u, emb]
    exact (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg w)).mp hsq

private lemma range_coordExtendLinearIsometry {d k : ℕ} (hkd : k ≤ d) :
    range (coordExtendLinearIsometry hkd) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, k ≤ i.val → x i = 0} := by
  ext x
  simp only [mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨w, rfl⟩ i hi
    have hnot : ¬ i.val < k := not_lt.mpr hi
    change (if h : i.val < k then w ⟨i.val, h⟩ else 0) = 0
    simp [hnot]
  · intro hx
    refine ⟨WithLp.toLp 2 (fun j : Fin k ↦ x ⟨j.val, j.isLt.trans_le hkd⟩), ?_⟩
    ext i
    change (if h : i.val < k then x ⟨i.val, h.trans_le hkd⟩ else 0) = x i
    split_ifs with h
    · rfl
    · exact (hx i (not_lt.mp h)).symm

/-- **Coordinate subspace sharpness witness.** For integers `1 ≤ k` and `k < d`, the
`k`-dimensional coordinate subspace `E = {x | ∀ i, k ≤ i.val → x i = 0}` in
`EuclideanSpace ℝ (Fin d)` is Borel measurable with `dimH E = k`, and every point `y ∈ E` belongs
to the exceptional set `{y | dimH (radialProjSet y E) < dimH E}`, yielding the lower bound
`(k : ℝ≥0∞) ≤ dimH {y | dimH (radialProjSet y E) < dimH E}`. -/
theorem le_dimH_radialProj_exceptional_coordSubspace {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d) :
    let E : Set (EuclideanSpace ℝ (Fin d)) :=
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, k ≤ i.val → x i = 0}
    MeasurableSet E ∧ dimH E = k ∧
      (k : ℝ≥0∞) ≤ dimH {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < dimH E} := by
  intro E
  have hclosed : IsClosed E := by
    have hE_eq : E = ⋂ (i : Fin d) (_ : k ≤ i.val), {x : EuclideanSpace ℝ (Fin d) | x i = 0} := by
      ext x
      simp [E]
    rw [hE_eq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const
  let L := coordExtendLinearIsometry hkd.le
  have hrange : range L = E := range_coordExtendLinearIsometry hkd.le
  have hdimE : dimH E = k := by
    rw [← hrange, ← image_univ, L.isometry.dimH_image, Real.dimH_univ_eq_finrank,
      finrank_euclideanSpace_fin]
  have hsub_exc : E ⊆ {y : EuclideanSpace ℝ (Fin d) |
      dimH (EuclideanSpace.radialProjSet y E) < dimH E} := by
    intro y hy
    rw [mem_ofPred_eq, hdimE]
    rcases hrange.symm.subset hy with ⟨y₀, rfl⟩
    have hsub_sph : Subtype.val '' EuclideanSpace.radialProjSet (L y₀) E ⊆
        L '' Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
      rw [EuclideanSpace.image_coe_radialProjSet]
      rintro _ ⟨x, ⟨hxE, hxy⟩, rfl⟩
      rcases hrange.symm.subset hxE with ⟨x₀, rfl⟩
      have hx₀_ne : x₀ ≠ y₀ := fun h ↦ hxy (congrArg L h)
      refine ⟨EuclideanSpace.radialProj y₀ x₀,
        EuclideanSpace.radialProj_mem_sphere_of_ne hx₀_ne, ?_⟩
      simp only [EuclideanSpace.radialProj_def, map_smul, map_sub]
      rw [← map_sub, L.norm_map, map_sub]
    calc dimH (EuclideanSpace.radialProjSet (L y₀) E)
        = dimH (Subtype.val '' EuclideanSpace.radialProjSet (L y₀) E) :=
          (dimH_image_coe_radialProjSet _ E).symm
      _ ≤ dimH (L '' Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) := dimH_mono hsub_sph
      _ = dimH (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) := L.isometry.dimH_image _
      _ ≤ (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) - 1 : ℕ) := dimH_unitSphere_le
      _ = (k - 1 : ℕ) := by rw [finrank_euclideanSpace_fin]
      _ < (k : ℝ≥0∞) := by exact_mod_cast Nat.sub_lt hk zero_lt_one
  refine ⟨hclosed.measurableSet, hdimE, ?_⟩
  exact hdimE.symm.trans_le (dimH_mono hsub_exc)

/-- **Planar counterexample without the upper bound `(dimH E).toReal ≤ k`.** On
`EuclideanSpace ℝ (Fin 2)`, the horizontal axis `E = {x | x 1 = 0}` is Borel measurable with
`dimH E = 1` (hence `(-1 : ℝ) < (dimH E).toReal`, satisfying the lower bound for `k = 0`), yet its
strict dimension-drop exceptional set equals `E` itself and has Hausdorff dimension `1 > 0`. -/
theorem exists_measurableSet_dimH_radialProj_lt_self_gt_zero :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      MeasurableSet E ∧ (-1 : ℝ) < (dimH E).toReal ∧ dimH E = 1 ∧
        dimH {y : EuclideanSpace ℝ (Fin 2) |
          dimH (EuclideanSpace.radialProjSet y E) < dimH E} = 1 ∧
        0 < dimH {y : EuclideanSpace ℝ (Fin 2) |
          dimH (EuclideanSpace.radialProjSet y E) < dimH E} := by
  obtain ⟨hmeas, hdim, hle⟩ :=
    le_dimH_radialProj_exceptional_coordSubspace (d := 2) (k := 1) le_rfl one_lt_two
  set E : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 1 ≤ i.val → x i = 0}
  have hgt_neg_one : (-1 : ℝ) < (dimH E).toReal := by
    rw [hdim, Nat.cast_one, ENNReal.toReal_one]
    norm_num
  have hsub_E : {y : EuclideanSpace ℝ (Fin 2) |
      dimH (EuclideanSpace.radialProjSet y E) < dimH E} ⊆ E := by
    intro y hy
    rw [mem_ofPred_eq] at hy
    by_contra hyE
    have hy1_ne : y 1 ≠ 0 := by
      intro hy1
      apply hyE
      intro i hi
      have hi1 : i = 1 := Fin.ext (by omega)
      rw [hi1, hy1]
    have hy1_abs_pos : 0 < |y 1| := abs_pos.mpr hy1_ne
    set c : ℝ := |y 1| / (1 + |y 1|)
    have hc_pos : 0 < c := by positivity
    let B : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z : EuclideanSpace ℝ (Fin 2) | ‖z‖ = 1 ∧ c ≤ |z 1|}
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ -(y 1) * z 0 / z 1
    have hlip_ψ : LipschitzOnWith ⟨2 * |y 1| / c ^ 2, by positivity⟩ ψ B := by
      refine LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_
      rw [Real.dist_eq, dist_eq_norm]
      change |-(y 1) * z 0 / z 1 - -(y 1) * w 0 / w 1| ≤ (2 * |y 1| / c ^ 2) * ‖z - w‖
      have hz1_pos : 0 < |z 1| := hc_pos.trans_le hz.2
      have hw1_pos : 0 < |w 1| := hc_pos.trans_le hw.2
      have hz1_ne : z 1 ≠ 0 := abs_pos.mp hz1_pos
      have hw1_ne : w 1 ≠ 0 := abs_pos.mp hw1_pos
      have hw0_le : |w 0| ≤ 1 := by
        simpa [Real.norm_eq_abs, hw.1] using (PiLp.norm_apply_le w 0)
      have hw1_le : |w 1| ≤ 1 := by
        simpa [Real.norm_eq_abs, hw.1] using (PiLp.norm_apply_le w 1)
      have hdiff0 : |z 0 - w 0| ≤ ‖z - w‖ := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (z - w) 0)
      have hdiff1 : |z 1 - w 1| ≤ ‖z - w‖ := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (z - w) 1)
      have hfrac : -(y 1) * z 0 / z 1 - -(y 1) * w 0 / w 1 =
          -(y 1) * ((z 0 - w 0) * w 1 + w 0 * (w 1 - z 1)) / (z 1 * w 1) := by
        field_simp
        ring
      rw [hfrac, abs_div, abs_mul, abs_neg, abs_mul]
      have hnum : |(z 0 - w 0) * w 1 + w 0 * (w 1 - z 1)| ≤ 2 * ‖z - w‖ := by
        calc |(z 0 - w 0) * w 1 + w 0 * (w 1 - z 1)|
            ≤ |(z 0 - w 0) * w 1| + |w 0 * (w 1 - z 1)| := abs_add_le _ _
          _ = |z 0 - w 0| * |w 1| + |w 0| * |z 1 - w 1| := by
              rw [abs_mul, abs_mul, abs_sub_comm (w 1) (z 1)]
          _ ≤ ‖z - w‖ * 1 + 1 * ‖z - w‖ :=
              add_le_add (mul_le_mul hdiff0 hw1_le (abs_nonneg _) (norm_nonneg _))
                (mul_le_mul hw0_le hdiff1 (abs_nonneg _) zero_le_one)
          _ = 2 * ‖z - w‖ := by ring
      have hden : c ^ 2 ≤ |z 1| * |w 1| := by
        rw [sq]
        exact mul_le_mul hz.2 hw.2 hc_pos.le (abs_nonneg _)
      calc |y 1| * |(z 0 - w 0) * w 1 + w 0 * (w 1 - z 1)| / (|z 1| * |w 1|)
          ≤ |y 1| * (2 * ‖z - w‖) / c ^ 2 := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hnum (abs_nonneg _)) (sq_pos_of_pos hc_pos) hden
        _ = (2 * |y 1| / c ^ 2) * ‖z - w‖ := by ring
    have hIcc_sub : Icc (0 : ℝ) 1 ⊆
        ψ '' ((Subtype.val '' EuclideanSpace.radialProjSet y E) ∩ B) := by
      intro t ht
      let x : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then y 0 + t else 0)
      have hxE : x ∈ E := by
        intro i hi
        have hi1 : i = 1 := Fin.ext (by omega)
        simp [x, hi1]
      have hxy : x ≠ y := fun h ↦ hy1_ne (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h).symm
      set r : ℝ := ‖x - y‖
      have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hsub0 : (x - y) 0 = t := by simp [x]
      have hsub1 : (x - y) 1 = -(y 1) := by simp [x]
      have hr_le : r ≤ 1 + |y 1| := by
        have hsq : r ^ 2 ≤ (1 + |y 1|) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, hsub0, hsub1, sq_abs, abs_neg]
          have ht0 := ht.1
          have ht1 := ht.2
          nlinarith [abs_nonneg (y 1), sq_abs (y 1)]
        nlinarith [hr_pos.le, abs_nonneg (y 1)]
      set z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.radialProj y x
      have hz_mem_img : z ∈ Subtype.val '' EuclideanSpace.radialProjSet y E := by
        rw [EuclideanSpace.image_coe_radialProjSet]
        exact ⟨x, ⟨hxE, hxy⟩, rfl⟩
      have hz_norm : ‖z‖ = 1 := EuclideanSpace.norm_radialProj_of_ne hxy
      have hz0 : z 0 = r⁻¹ * t := by
        change (r⁻¹ • (x - y)) 0 = r⁻¹ * t
        rw [PiLp.smul_apply, smul_eq_mul, hsub0]
      have hz1 : z 1 = r⁻¹ * -(y 1) := by
        change (r⁻¹ • (x - y)) 1 = r⁻¹ * -(y 1)
        rw [PiLp.smul_apply, smul_eq_mul, hsub1]
      have hz_B : z ∈ B := by
        refine ⟨hz_norm, ?_⟩
        rw [hz1, abs_mul, abs_of_pos (inv_pos.mpr hr_pos), abs_neg, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left hy1_abs_pos.le hr_pos hr_le
      refine ⟨z, ⟨hz_mem_img, hz_B⟩, ?_⟩
      simp only [ψ, hz0, hz1]
      have hr_ne := hr_pos.ne'
      field_simp
    have hIcc_dim : dimH (Icc (0 : ℝ) 1) = 1 := by
      have hne : (interior (Icc (0 : ℝ) 1)).Nonempty := by
        rw [interior_Icc]
        exact ⟨1 / 2, by norm_num⟩
      rw [Real.dimH_of_nonempty_interior hne, Module.finrank_self, Nat.cast_one]
    have h1_le : (1 : ℝ≥0∞) ≤ dimH (EuclideanSpace.radialProjSet y E) := by
      calc (1 : ℝ≥0∞) = dimH (Icc (0 : ℝ) 1) := hIcc_dim.symm
        _ ≤ dimH (ψ '' ((Subtype.val '' EuclideanSpace.radialProjSet y E) ∩ B)) :=
            dimH_mono hIcc_sub
        _ ≤ dimH ((Subtype.val '' EuclideanSpace.radialProjSet y E) ∩ B) :=
            (hlip_ψ.mono inter_subset_right).dimH_image_le
        _ ≤ dimH (Subtype.val '' EuclideanSpace.radialProjSet y E) :=
            dimH_mono inter_subset_left
        _ = dimH (EuclideanSpace.radialProjSet y E) := dimH_image_coe_radialProjSet y E
    rw [hdim, Nat.cast_one] at hy
    exact (h1_le.trans_lt hy).false
  have hdim_exc : dimH {y : EuclideanSpace ℝ (Fin 2) |
      dimH (EuclideanSpace.radialProjSet y E) < dimH E} = 1 :=
    le_antisymm ((dimH_mono hsub_E).trans_eq (by rw [hdim, Nat.cast_one]))
      (by simpa using hle)
  exact ⟨E, hmeas, hgt_neg_one, by simpa using hdim, hdim_exc, by simp [hdim_exc]⟩

/-- **Planar counterexample without the large-set hypothesis `d - 1 < dimH E`.** On
`EuclideanSpace ℝ (Fin 2)`, the singleton `E = {0}` is Borel measurable and `s = 1 / 2 ≤ 2 - 1`,
yet `{y | dimH (radialProjSet y E) < ENNReal.ofReal (1 / 2)} = univ` has Hausdorff dimension `2`,
strictly exceeding `ENNReal.ofReal (2 - 1 + 1 / 2 - (dimH E).toReal) = ENNReal.ofReal (3 / 2)`. -/
theorem exists_measurableSet_dimH_radialProj_lt_half_gt :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      MeasurableSet E ∧ ((1 / 2 : ℝ) ≤ (2 : ℝ) - 1) ∧
        ENNReal.ofReal ((2 : ℝ) - 1 + (1 / 2 : ℝ) - (dimH E).toReal) <
          dimH {y : EuclideanSpace ℝ (Fin 2) |
            dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal (1 / 2 : ℝ)} := by
  refine ⟨{(0 : EuclideanSpace ℝ (Fin 2))}, measurableSet_singleton 0, by norm_num, ?_⟩
  have hexc_univ : {y : EuclideanSpace ℝ (Fin 2) |
      dimH (EuclideanSpace.radialProjSet y {(0 : EuclideanSpace ℝ (Fin 2))}) <
        ENNReal.ofReal (1 / 2 : ℝ)} = univ := by
    ext y
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    have hsub : (EuclideanSpace.radialProjSet y {(0 : EuclideanSpace ℝ (Fin 2))}).Subsingleton := by
      rintro u₁ hu₁ u₂ hu₂
      rcases EuclideanSpace.mem_radialProjSet_iff.mp hu₁ with ⟨x₁, hx₁, hux₁⟩
      rcases EuclideanSpace.mem_radialProjSet_iff.mp hu₂ with ⟨x₂, hx₂, hux₂⟩
      rw [mem_singleton_iff.mp hx₁.1] at hux₁
      rw [mem_singleton_iff.mp hx₂.1] at hux₂
      exact Subtype.ext (hux₁.trans hux₂.symm)
    rw [hsub.dimH_zero]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  rw [dimH_singleton, ENNReal.toReal_zero, hexc_univ, Real.dimH_univ_eq_finrank,
    finrank_euclideanSpace_fin, show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)

end MeasureTheory
