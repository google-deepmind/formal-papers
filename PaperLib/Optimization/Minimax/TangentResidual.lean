/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.Minimax.SaddleOperator
public import PaperLib.Optimization.Minimax.StrongSaddle
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Normal-Cone Tangent Residual, Duality-Gap Bounds, and Projected-Gradient Steps

Hilbert-space geometry of the constrained tangent residual for monotone variational inequalities
and smooth convex--concave saddle-point problems, proved under standard Lean axioms on top of
`Optimization.normalCone`, `Optimization.metricProj`, `Optimization.prodSetLp`,
`Optimization.saddleGradOp`, `Optimization.dualityGapOn`, and
`GameTheory.IsVariationalInequalitySol`:

1. **Product-set normal cones, projections, and diameters on `WithLp 2 (E₁ × E₂)`**:
   coordinatewise splitting of `Optimization.normalCone` (`Optimization.normalCone_prodSetLp`,
   `Optimization.mem_normalCone_prodSetLp_iff`) and `Optimization.metricProj`
   (`Optimization.metricProj_prodSetLp`, `Optimization.metricProj_prodSetLp_fst`,
   `Optimization.metricProj_prodSetLp_snd`), together with boundedness and diameter formulas
   (`Optimization.isBounded_prodSetLp`, `Optimization.norm_sub_le_diam_of_mem`,
   `Optimization.diam_prodSetLp_sq`).
2. **Tangent residual (`Optimization.tangentResidual`)**:
   defined as `sInf ((fun c ↦ ‖F z + c‖) '' normalCone Z z)`, with nonnegativity, upper and lower
   infimum characterizations, attainment by `metricProj (normalCone Z z) (-F z)` in complete spaces
   (`Optimization.tangentResidual_eq_norm_add_metricProj`,
   `Optimization.exists_mem_normalCone_norm_add_eq_tangentResidual`), and exact zero-residual
   characterizations via normal-cone inclusion, variational-inequality solutions, and fixed points
   of projected gradient steps (`Optimization.tangentResidual_eq_zero_iff_neg_mem_normalCone`,
   `Optimization.tangentResidual_eq_zero_iff_isVariationalInequalitySol`,
   `Optimization.tangentResidual_eq_zero_iff_metricProj_eq`).
3. **Duality-gap control by diameter and tangent residual**:
   `Optimization.dualityGapOn_le_diam_mul_tangentResidual`, bounding `dualityGapOn f X Y z.fst
   z.snd` by `Metric.diam (prodSetLp X Y) * tangentResidual (prodSetLp X Y) (saddleGradOp gx gy) z`.
4. **Projected-gradient step residual bounds**:
   normal-cone optimality of a projected gradient step
   (`Optimization.projectedGradStep_normal_mem`),
   Lipschitz control of the tangent residual by distance to a variational-inequality solution
   (`Optimization.tangentResidual_le_norm_projectedGradStep_residual`,
   `Optimization.norm_projectedGradStep_residual_le`,
   `Optimization.tangentResidual_metricProj_sub_smul_le`), and the `6 * L` specialization at
   stepsize `L⁻¹` (`Optimization.tangentResidual_metricProj_sub_inv_lip_le`).
5. **Nontrivial benchmark and sharpness witnesses**:
   exact sharpness of the duality-gap constant on `[-1, 1] × [-1, 1]`
   (`Optimization.dualityGapOn_diam_tangentResidual_sharp_witness`), strict normal-cone reduction
   for a constrained bilinear saddle (`Optimization.bilinear_saddle_tangentResidual_witness`),
   and an active-projection two-dimensional step bound witness
   (`Optimization.bilinear_projectedGradStep_witness`).

## Main declarations

- **Product-set geometry**: `Optimization.normalCone_prodSetLp`,
  `Optimization.mem_normalCone_prodSetLp_iff`, `Optimization.metricProj_prodSetLp`,
  `Optimization.metricProj_prodSetLp_fst`, `Optimization.metricProj_prodSetLp_snd`,
  `Optimization.isBounded_prodSetLp`, `Optimization.norm_sub_le_diam_of_mem`,
  `Optimization.diam_prodSetLp_sq`.
- **Tangent residual**: `Optimization.tangentResidual`, `Optimization.tangentResidual_def`,
  `Optimization.tangentResidual_nonneg`, `Optimization.tangentResidual_of_notMem`,
  `Optimization.tangentResidual_zero`, `Optimization.tangentResidual_le_norm_add`,
  `Optimization.le_tangentResidual_iff`, `Optimization.tangentResidual_eq_norm_add_metricProj`,
  `Optimization.exists_mem_normalCone_norm_add_eq_tangentResidual`,
  `Optimization.tangentResidual_eq_zero_iff_neg_mem_normalCone`,
  `Optimization.tangentResidual_eq_zero_iff_isVariationalInequalitySol`,
  `Optimization.tangentResidual_eq_zero_iff_metricProj_eq`.
- **Duality-gap and projected-gradient bounds**:
  `Optimization.dualityGapOn_le_diam_mul_tangentResidual`,
  `Optimization.projectedGradStep_normal_mem`,
  `Optimization.tangentResidual_le_norm_projectedGradStep_residual`,
  `Optimization.norm_projectedGradStep_residual_le`,
  `Optimization.tangentResidual_metricProj_sub_smul_le`,
  `Optimization.tangentResidual_metricProj_sub_inv_lip_le`.
- **Witnesses**: `Optimization.dualityGapOn_diam_tangentResidual_sharp_witness`,
  `Optimization.bilinear_saddle_tangentResidual_witness`,
  `Optimization.bilinear_projectedGradStep_witness`.

## References

* Demyan Yarmoshik, Alexander Rogozin, Oleg. O. Khamisov, Pavel Dvurechensky, Alexander
  Gasnikov, *Decentralized convex optimization under affine constraints for power systems
  control*, arXiv:2203.16686 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Product-set normal cones, metric projections, and diameters -/

section ProductGeometry

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Coordinatewise splitting of the normal cone on `WithLp 2 (E₁ × E₂)`. -/
theorem normalCone_prodSetLp (X : Set E₁) (Y : Set E₂) (z : WithLp 2 (E₁ × E₂)) :
    normalCone (prodSetLp X Y) z =
      prodSetLp (normalCone X z.fst) (normalCone Y z.snd) := by
  ext v
  simp only [mem_normalCone_iff, mem_prodSetLp_iff]
  refine ⟨fun ⟨⟨hx, hy⟩, h⟩ ↦ ⟨⟨hx, fun x hx' ↦ ?_⟩, ⟨hy, fun y hy' ↦ ?_⟩⟩,
    fun ⟨⟨hx, h₁⟩, ⟨hy, h₂⟩⟩ ↦ ⟨⟨hx, hy⟩, fun w hw ↦ ?_⟩⟩
  · have hle := h (WithLp.toLp 2 (x, z.snd)) ⟨hx', hy⟩
    rw [WithLp.prod_inner_apply] at hle
    simpa [WithLp.ofLp_sub] using hle
  · have hle := h (WithLp.toLp 2 (z.fst, y)) ⟨hx, hy'⟩
    rw [WithLp.prod_inner_apply] at hle
    simpa [WithLp.ofLp_sub] using hle
  · rw [WithLp.prod_inner_apply]
    change ⟪v.fst, w.fst - z.fst⟫_ℝ + ⟪v.snd, w.snd - z.snd⟫_ℝ ≤ 0
    linarith [h₁ w.fst hw.1, h₂ w.snd hw.2]

/-- Membership characterization for the normal cone of `Optimization.prodSetLp X Y`. -/
theorem mem_normalCone_prodSetLp_iff {X : Set E₁} {Y : Set E₂} {z v : WithLp 2 (E₁ × E₂)} :
    v ∈ normalCone (prodSetLp X Y) z ↔
      v.fst ∈ normalCone X z.fst ∧ v.snd ∈ normalCone Y z.snd := by
  rw [normalCone_prodSetLp, mem_prodSetLp_iff]

/-- Coordinatewise splitting of `Optimization.metricProj` onto `Optimization.prodSetLp X Y`. -/
theorem metricProj_prodSetLp [CompleteSpace E₁] [CompleteSpace E₂]
    {X : Set E₁} {Y : Set E₂}
    (hneX : X.Nonempty) (hclX : IsClosed X) (hconvX : Convex ℝ X)
    (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    (z : WithLp 2 (E₁ × E₂)) :
    metricProj (prodSetLp X Y) z =
      WithLp.toLp 2 (metricProj X z.fst, metricProj Y z.snd) := by
  rw [metricProj_eq_hilbertProjection (nonempty_prodSetLp hneX hneY)
        (isClosed_prodSetLp hclX hclY) (convex_prodSetLp hconvX hconvY),
      metricProj_eq_hilbertProjection hneX hclX hconvX,
      metricProj_eq_hilbertProjection hneY hclY hconvY]
  exact hilbertProjection_prodSetLp hneX hclX.isComplete hconvX hneY hclY.isComplete hconvY z

/-- First coordinate of `Optimization.metricProj` onto `Optimization.prodSetLp X Y`. -/
@[simp]
theorem metricProj_prodSetLp_fst [CompleteSpace E₁] [CompleteSpace E₂]
    {X : Set E₁} {Y : Set E₂}
    (hneX : X.Nonempty) (hclX : IsClosed X) (hconvX : Convex ℝ X)
    (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    (z : WithLp 2 (E₁ × E₂)) :
    (metricProj (prodSetLp X Y) z).fst = metricProj X z.fst := by
  rw [metricProj_prodSetLp hneX hclX hconvX hneY hclY hconvY]; rfl

/-- Second coordinate of `Optimization.metricProj` onto `Optimization.prodSetLp X Y`. -/
@[simp]
theorem metricProj_prodSetLp_snd [CompleteSpace E₁] [CompleteSpace E₂]
    {X : Set E₁} {Y : Set E₂}
    (hneX : X.Nonempty) (hclX : IsClosed X) (hconvX : Convex ℝ X)
    (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    (z : WithLp 2 (E₁ × E₂)) :
    (metricProj (prodSetLp X Y) z).snd = metricProj Y z.snd := by
  rw [metricProj_prodSetLp hneX hclX hconvX hneY hclY hconvY]; rfl

/-- Boundedness of `Optimization.prodSetLp X Y` when both factor sets are bounded. -/
theorem isBounded_prodSetLp {X : Set E₁} {Y : Set E₂}
    (hbddX : Bornology.IsBounded X) (hbddY : Bornology.IsBounded Y) :
    Bornology.IsBounded (prodSetLp X Y) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : WithLp 2 (E₁ × E₂))]
  obtain ⟨r₁, hr₁⟩ := Metric.isBounded_iff_subset_closedBall (0 : E₁) |>.mp hbddX
  obtain ⟨r₂, hr₂⟩ := Metric.isBounded_iff_subset_closedBall (0 : E₂) |>.mp hbddY
  refine ⟨max r₁ 0 + max r₂ 0, fun z hz ↦ ?_⟩
  have h1 : ‖z.fst‖ ≤ max r₁ 0 := by
    have := Metric.mem_closedBall.mp (hr₁ hz.1)
    rw [dist_zero_right] at this
    exact le_trans this (le_max_left r₁ 0)
  have h2 : ‖z.snd‖ ≤ max r₂ 0 := by
    have := Metric.mem_closedBall.mp (hr₂ hz.2)
    rw [dist_zero_right] at this
    exact le_trans this (le_max_left r₂ 0)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    change ⟪z.fst, z.fst⟫_ℝ + ⟪z.snd, z.snd⟫_ℝ = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hle : ‖z‖ ^ 2 ≤ (max r₁ 0 + max r₂ 0) ^ 2 := by
    nlinarith [norm_nonneg z.fst, norm_nonneg z.snd, le_max_right r₁ 0, le_max_right r₂ 0]
  nlinarith [norm_nonneg z, le_max_right r₁ 0, le_max_right r₂ 0]

/-- Norm difference between two points of a bounded set is bounded by its metric diameter. -/
theorem norm_sub_le_diam_of_mem {E : Type*} [NormedAddCommGroup E] {Z : Set E}
    (hbdd : Bornology.IsBounded Z) {z w : E} (hz : z ∈ Z) (hw : w ∈ Z) :
    ‖z - w‖ ≤ Metric.diam Z := by
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hbdd hz hw

private lemma prodLp_dist_sq (z w : WithLp 2 (E₁ × E₂)) :
    dist z w ^ 2 = dist z.fst w.fst ^ 2 + dist z.snd w.snd ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← real_inner_self_eq_norm_sq,
    WithLp.prod_inner_apply]
  change ⟪z.fst - w.fst, z.fst - w.fst⟫_ℝ + ⟪z.snd - w.snd, z.snd - w.snd⟫_ℝ =
    ‖z.fst - w.fst‖ ^ 2 + ‖z.snd - w.snd‖ ^ 2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Squared diameter of a nonempty bounded $\ell^2$-product equals the sum of squared factor
diameters. -/
theorem diam_prodSetLp_sq {X : Set E₁} {Y : Set E₂}
    (hneX : X.Nonempty) (hbddX : Bornology.IsBounded X)
    (hneY : Y.Nonempty) (hbddY : Bornology.IsBounded Y) :
    Metric.diam (prodSetLp X Y) ^ 2 = Metric.diam X ^ 2 + Metric.diam Y ^ 2 := by
  have hbddZ := isBounded_prodSetLp hbddX hbddY
  have hle : Metric.diam (prodSetLp X Y) ^ 2 ≤ Metric.diam X ^ 2 + Metric.diam Y ^ 2 := by
    have hdiam : Metric.diam (prodSetLp X Y) ≤
        Real.sqrt (Metric.diam X ^ 2 + Metric.diam Y ^ 2) := by
      refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun z hz w hw ↦ ?_
      have hsq := prodLp_dist_sq z w
      have h1 : dist z.fst w.fst ≤ Metric.diam X := Metric.dist_le_diam_of_mem hbddX hz.1 hw.1
      have h2 : dist z.snd w.snd ≤ Metric.diam Y := Metric.dist_le_diam_of_mem hbddY hz.2 hw.2
      rw [← Real.sqrt_sq (dist_nonneg (x := z) (y := w))]
      refine Real.sqrt_le_sqrt ?_
      have h1sq : dist z.fst w.fst ^ 2 ≤ Metric.diam X ^ 2 :=
        pow_le_pow_left₀ dist_nonneg h1 2
      have h2sq : dist z.snd w.snd ^ 2 ≤ Metric.diam Y ^ 2 :=
        pow_le_pow_left₀ dist_nonneg h2 2
      linarith
    have hsq_le := pow_le_pow_left₀ Metric.diam_nonneg hdiam 2
    rwa [Real.sq_sqrt (by positivity)] at hsq_le
  have hge : Metric.diam X ^ 2 + Metric.diam Y ^ 2 ≤ Metric.diam (prodSetLp X Y) ^ 2 := by
    have hstep : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
        dist x₁ x₂ ^ 2 + dist y₁ y₂ ^ 2 ≤ Metric.diam (prodSetLp X Y) ^ 2 := by
      intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
      have hdist := Metric.dist_le_diam_of_mem hbddZ
        (show WithLp.toLp 2 (x₁, y₁) ∈ prodSetLp X Y from ⟨hx₁, hy₁⟩)
        (show WithLp.toLp 2 (x₂, y₂) ∈ prodSetLp X Y from ⟨hx₂, hy₂⟩)
      have hsq : dist (WithLp.toLp 2 (x₁, y₁)) (WithLp.toLp 2 (x₂, y₂)) ^ 2 =
          dist x₁ x₂ ^ 2 + dist y₁ y₂ ^ 2 :=
        prodLp_dist_sq (WithLp.toLp 2 (x₁, y₁)) (WithLp.toLp 2 (x₂, y₂))
      rw [← hsq]
      exact pow_le_pow_left₀ dist_nonneg hdist 2
    have hXle : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
        Metric.diam X ^ 2 + dist y₁ y₂ ^ 2 ≤ Metric.diam (prodSetLp X Y) ^ 2 := by
      intro y₁ hy₁ y₂ hy₂
      obtain ⟨x₀, hx₀⟩ := hneX
      have h0 := hstep x₀ hx₀ x₀ hx₀ y₁ hy₁ y₂ hy₂
      have hnonneg : 0 ≤ Metric.diam (prodSetLp X Y) ^ 2 - dist y₁ y₂ ^ 2 := by
        simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add] at h0
        linarith
      have hdX : Metric.diam X ≤ Real.sqrt (Metric.diam (prodSetLp X Y) ^ 2 - dist y₁ y₂ ^ 2) := by
        refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x₁ hx₁ x₂ hx₂ ↦ ?_
        rw [← Real.sqrt_sq (dist_nonneg (x := x₁) (y := x₂))]
        exact Real.sqrt_le_sqrt (by linarith [hstep x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂])
      have hsq := pow_le_pow_left₀ Metric.diam_nonneg hdX 2
      rw [Real.sq_sqrt hnonneg] at hsq
      linarith
    obtain ⟨y₀, hy₀⟩ := hneY
    have h0 := hXle y₀ hy₀ y₀ hy₀
    have hnonneg : 0 ≤ Metric.diam (prodSetLp X Y) ^ 2 - Metric.diam X ^ 2 := by
      simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero] at h0
      linarith
    have hdY : Metric.diam Y ≤ Real.sqrt (Metric.diam (prodSetLp X Y) ^ 2 - Metric.diam X ^ 2) := by
      refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun y₁ hy₁ y₂ hy₂ ↦ ?_
      rw [← Real.sqrt_sq (dist_nonneg (x := y₁) (y := y₂))]
      exact Real.sqrt_le_sqrt (by linarith [hXle y₁ hy₁ y₂ hy₂])
    have hsq := pow_le_pow_left₀ Metric.diam_nonneg hdY 2
    rw [Real.sq_sqrt hnonneg] at hsq
    linarith
  linarith

end ProductGeometry

/-! ### Tangent residual -/

section TangentResidual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **normal-cone tangent residual** of an operator `F : E → E` on a constraint set `Z : Set E`
at `z : E`, defined as `inf_{c ∈ N_Z(z)} ‖F z + c‖`. -/
noncomputable def tangentResidual (Z : Set E) (F : E → E) (z : E) : ℝ :=
  sInf ((fun c : E ↦ ‖F z + c‖) '' normalCone Z z)

/-- Definitional unfolding of `Optimization.tangentResidual`. -/
theorem tangentResidual_def (Z : Set E) (F : E → E) (z : E) :
    tangentResidual Z F z = sInf ((fun c : E ↦ ‖F z + c‖) '' normalCone Z z) := by
  rfl

private lemma bddBelow_image_norm_add (Z : Set E) (F : E → E) (z : E) :
    BddBelow ((fun c : E ↦ ‖F z + c‖) '' normalCone Z z) :=
  ⟨0, by rintro _ ⟨c, _, rfl⟩; exact norm_nonneg _⟩

/-- The tangent residual is always nonnegative. -/
theorem tangentResidual_nonneg (Z : Set E) (F : E → E) (z : E) :
    0 ≤ tangentResidual Z F z := by
  rw [tangentResidual_def]
  exact Real.sInf_nonneg (by rintro _ ⟨c, _, rfl⟩; exact norm_nonneg _)

/-- Outside `Z`, `normalCone Z z = ∅`, so `Optimization.tangentResidual` totalizes to `0`. -/
@[simp]
theorem tangentResidual_of_notMem {Z : Set E} (F : E → E) {z : E} (hz : z ∉ Z) :
    tangentResidual Z F z = 0 := by
  rw [tangentResidual_def, normalCone_of_notMem hz, Set.image_empty, Real.sInf_empty]

/-- For any `c ∈ normalCone Z z`, `tangentResidual Z F z ≤ ‖F z + c‖`. -/
theorem tangentResidual_le_norm_add {Z : Set E} (F : E → E) {z c : E}
    (hc : c ∈ normalCone Z z) :
    tangentResidual Z F z ≤ ‖F z + c‖ :=
  csInf_le (bddBelow_image_norm_add Z F z) ⟨c, hc, rfl⟩

/-- The tangent residual of the zero operator vanishes identically. -/
@[simp]
theorem tangentResidual_zero (Z : Set E) (z : E) :
    tangentResidual Z (0 : E → E) z = 0 := by
  by_cases hz : z ∈ Z
  · refine le_antisymm ?_ (tangentResidual_nonneg Z 0 z)
    have hle := tangentResidual_le_norm_add (0 : E → E) (zero_mem_normalCone hz)
    simpa using hle
  · exact tangentResidual_of_notMem 0 hz

/-- Lower-bound characterization of `Optimization.tangentResidual` at feasible points `z ∈ Z`. -/
theorem le_tangentResidual_iff {Z : Set E} (F : E → E) {z : E} (hz : z ∈ Z) {r : ℝ} :
    r ≤ tangentResidual Z F z ↔ ∀ c ∈ normalCone Z z, r ≤ ‖F z + c‖ := by
  rw [tangentResidual_def, le_csInf_iff (bddBelow_image_norm_add Z F z)
    (Set.Nonempty.image _ ⟨0, zero_mem_normalCone hz⟩)]
  constructor
  · intro h c hc
    exact h ‖F z + c‖ ⟨c, hc, rfl⟩
  · rintro h _ ⟨c, hc, rfl⟩
    exact h c hc

/-- In a complete inner product space, the tangent residual at `z ∈ Z` is attained by the metric
projection of `-F z` onto `normalCone Z z`. -/
theorem tangentResidual_eq_norm_add_metricProj [CompleteSpace E] {Z : Set E} (F : E → E)
    {z : E} (hz : z ∈ Z) :
    tangentResidual Z F z = ‖F z + metricProj (normalCone Z z) (-F z)‖ := by
  set c₀ := metricProj (normalCone Z z) (-F z)
  have hne : (normalCone Z z).Nonempty := ⟨0, zero_mem_normalCone hz⟩
  have hcl : IsClosed (normalCone Z z) := isClosed_normalCone Z z
  have hconv : Convex ℝ (normalCone Z z) := convex_normalCone Z z
  have hc₀ : c₀ ∈ normalCone Z z := metricProj_mem hne hcl hconv (-F z)
  refine le_antisymm (tangentResidual_le_norm_add F hc₀) ?_
  rw [le_tangentResidual_iff F hz]
  intro c hc
  have hvi : ⟪(-F z) - c₀, c - c₀⟫_ℝ ≤ 0 := inner_sub_metricProj_le_zero hne hcl hconv (-F z) hc
  have hinner : 0 ≤ ⟪F z + c₀, c - c₀⟫_ℝ := by
    have heq : (-F z) - c₀ = -(F z + c₀) := by abel
    rw [heq, inner_neg_left] at hvi
    linarith
  have hsq : ‖F z + c₀‖ ^ 2 ≤ ‖F z + c‖ ^ 2 := by
    have hsplit : F z + c = (F z + c₀) + (c - c₀) := by abel
    rw [hsplit, norm_add_sq_real (F z + c₀) (c - c₀)]
    nlinarith [sq_nonneg ‖c - c₀‖]
  nlinarith [norm_nonneg (F z + c₀), norm_nonneg (F z + c)]

/-- Attainment of `Optimization.tangentResidual` in a complete inner product space. -/
theorem exists_mem_normalCone_norm_add_eq_tangentResidual [CompleteSpace E] {Z : Set E}
    (F : E → E) {z : E} (hz : z ∈ Z) :
    ∃ c ∈ normalCone Z z, ‖F z + c‖ = tangentResidual Z F z := by
  refine ⟨metricProj (normalCone Z z) (-F z), ?_,
    (tangentResidual_eq_norm_add_metricProj F hz).symm⟩
  exact metricProj_mem ⟨0, zero_mem_normalCone hz⟩ (isClosed_normalCone Z z)
    (convex_normalCone Z z) (-F z)

/-- At a feasible point `z ∈ Z`, the tangent residual vanishes if and only if `-F z` lies in the
normal cone `normalCone Z z`. -/
theorem tangentResidual_eq_zero_iff_neg_mem_normalCone {Z : Set E} (F : E → E)
    {z : E} (hz : z ∈ Z) :
    tangentResidual Z F z = 0 ↔ -F z ∈ normalCone Z z := by
  constructor
  · intro hzero
    rw [← (isClosed_normalCone Z z).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hne : ((fun c : E ↦ ‖F z + c‖) '' normalCone Z z).Nonempty :=
      Set.Nonempty.image _ ⟨0, zero_mem_normalCone hz⟩
    have hlt : sInf ((fun c : E ↦ ‖F z + c‖) '' normalCone Z z) < ε := by
      rwa [← tangentResidual_def, hzero]
    obtain ⟨_, ⟨c, hc, rfl⟩, hcε⟩ := exists_lt_of_csInf_lt hne hlt
    refine ⟨c, hc, ?_⟩
    rw [dist_eq_norm, show -F z - c = -(F z + c) by abel, norm_neg]
    exact hcε
  · intro hneg
    refine le_antisymm ?_ (tangentResidual_nonneg Z F z)
    have hle := tangentResidual_le_norm_add F hneg
    simpa using hle

/-- At a feasible point `z ∈ Z`, vanishing of the tangent residual is equivalent to solving the
variational inequality `GameTheory.IsVariationalInequalitySol Z F z`. -/
theorem tangentResidual_eq_zero_iff_isVariationalInequalitySol {Z : Set E} (F : E → E)
    {z : E} (hz : z ∈ Z) :
    tangentResidual Z F z = 0 ↔ GameTheory.IsVariationalInequalitySol Z F z := by
  rw [tangentResidual_eq_zero_iff_neg_mem_normalCone F hz, mem_normalCone_iff,
    GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [inner_neg_left]
  constructor <;> intro h <;> linarith

/-- On a closed convex set `Z` in a complete inner product space, vanishing of the tangent residual
at `z ∈ Z` is equivalent to `z` being a fixed point of the projected gradient map
`z ↦ metricProj Z (z - η • F z)` for any `0 < η`. -/
theorem tangentResidual_eq_zero_iff_metricProj_eq [CompleteSpace E] {Z : Set E}
    (hcl : IsClosed Z) (hconv : Convex ℝ Z) (F : E → E) {η : ℝ} (hη : 0 < η)
    {z : E} (hz : z ∈ Z) :
    tangentResidual Z F z = 0 ↔ metricProj Z (z - η • F z) = z := by
  rw [tangentResidual_eq_zero_iff_isVariationalInequalitySol F hz,
    metricProj_eq_hilbertProjection ⟨z, hz⟩ hcl hconv]
  exact GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
    ⟨z, hz⟩ hcl.isComplete hconv hη

end TangentResidual

/-! ### Duality gap bounded by diameter times tangent residual -/

section DualityGapBound

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- For a differentiable convex--concave function `f` on bounded sets `X`, `Y`, the primal--dual
duality gap at `z ∈ prodSetLp X Y` is bounded above by the product of the domain diameter and the
tangent residual of `Optimization.saddleGradOp gx gy`. -/
theorem dualityGapOn_le_diam_mul_tangentResidual
    {X : Set E₁} {Y : Set E₂} (hbddX : Bornology.IsBounded X) (hbddY : Bornology.IsBounded Y)
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    {z : WithLp 2 (E₁ × E₂)} (hz : z ∈ prodSetLp X Y)
    (hconv : ConvexOn ℝ X (fun x ↦ f x z.snd)) (hconc : ConcaveOn ℝ Y (fun y ↦ f z.fst y))
    (hdx : HasFDerivAt (fun x ↦ f x z.snd) (innerSL ℝ (gx z.fst z.snd)) z.fst)
    (hdy : HasFDerivAt (fun y ↦ f z.fst y) (innerSL ℝ (gy z.fst z.snd)) z.snd) :
    dualityGapOn f X Y z.fst z.snd ≤
      Metric.diam (prodSetLp X Y) *
        tangentResidual (prodSetLp X Y) (saddleGradOp gx gy) z := by
  set Z := prodSetLp X Y
  set F := saddleGradOp gx gy
  have hbddZ : Bornology.IsBounded Z := isBounded_prodSetLp hbddX hbddY
  have hfor : ∀ c ∈ normalCone Z z,
      dualityGapOn f X Y z.fst z.snd ≤ Metric.diam Z * ‖F z + c‖ := by
    intro c hc
    refine dualityGapOn_le_of_forall_sub_le ⟨z.fst, hz.1⟩ ⟨z.snd, hz.2⟩ fun x hx y hy ↦ ?_
    let w : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (x, y)
    have hw : w ∈ Z := ⟨hx, hy⟩
    have hgap : f z.fst y - f x z.snd ≤ ⟪z - w, F z⟫_ℝ :=
      saddle_gap_le_inner_saddleGradOp hz hw hconv hconc hdx hdy
    have hc_le : ⟪c, w - z⟫_ℝ ≤ 0 := (mem_normalCone_iff.mp hc).2 w hw
    have hc_ge : 0 ≤ ⟪z - w, c⟫_ℝ := by
      rw [real_inner_comm, show z - w = -(w - z) by abel, inner_neg_right]
      linarith
    have hinner : ⟪z - w, F z⟫_ℝ ≤ ⟪z - w, F z + c⟫_ℝ := by
      rw [inner_add_right]
      linarith
    have hcs : ⟪z - w, F z + c⟫_ℝ ≤ ‖z - w‖ * ‖F z + c‖ := real_inner_le_norm _ _
    have hdiam : ‖z - w‖ ≤ Metric.diam Z := norm_sub_le_diam_of_mem hbddZ hz hw
    have hmul : ‖z - w‖ * ‖F z + c‖ ≤ Metric.diam Z * ‖F z + c‖ :=
      mul_le_mul_of_nonneg_right hdiam (norm_nonneg _)
    linarith
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := Z)) with hdiam0 | hdiam_pos
  · have h0 := hfor 0 (zero_mem_normalCone hz)
    rw [← hdiam0, zero_mul] at h0 ⊢
    exact h0
  · rw [← div_le_iff₀' hdiam_pos, le_tangentResidual_iff F hz]
    intro c hc
    rw [div_le_iff₀' hdiam_pos]
    exact hfor c hc

end DualityGapBound

/-! ### Projected gradient step bounds on the tangent residual -/

section ProjectedGradientStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order normal-cone optimality condition for a single projected gradient step
`z = metricProj Z (zBar - η • F zBar)`. -/
theorem projectedGradStep_normal_mem {Z : Set E} (hcl : IsClosed Z) (hconv : Convex ℝ Z)
    (F : E → E) {η : ℝ} (hη : 0 < η) {zBar : E} (hzBar : zBar ∈ Z) :
    η⁻¹ • (zBar - metricProj Z (zBar - η • F zBar)) - F zBar ∈
      normalCone Z (metricProj Z (zBar - η • F zBar)) := by
  set z := metricProj Z (zBar - η • F zBar)
  have hz : z ∈ Z := metricProj_mem ⟨zBar, hzBar⟩ hcl hconv (zBar - η • F zBar)
  rw [mem_normalCone_iff]
  refine ⟨hz, fun y hy ↦ ?_⟩
  have hvi : ⟪(zBar - η • F zBar) - z, y - z⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero ⟨zBar, hzBar⟩ hcl hconv (zBar - η • F zBar) hy
  have hdecomp : η⁻¹ • (zBar - z) - F zBar = η⁻¹ • ((zBar - η • F zBar) - z) := by
    symm
    rw [show (zBar - η • F zBar) - z = (zBar - z) - η • F zBar by abel,
      smul_sub, smul_smul, inv_mul_cancel₀ hη.ne', one_smul]
  rw [hdecomp, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hη.le) hvi

/-- The tangent residual after a projected gradient step `z = metricProj Z (zBar - η • F zBar)` is
at most `‖η⁻¹ • (zBar - z) + (F z - F zBar)‖`. -/
theorem tangentResidual_le_norm_projectedGradStep_residual {Z : Set E}
    (hcl : IsClosed Z) (hconv : Convex ℝ Z) (F : E → E) {η : ℝ} (hη : 0 < η)
    {zBar : E} (hzBar : zBar ∈ Z) :
    tangentResidual Z F (metricProj Z (zBar - η • F zBar)) ≤
      ‖η⁻¹ • (zBar - metricProj Z (zBar - η • F zBar)) +
        (F (metricProj Z (zBar - η • F zBar)) - F zBar)‖ := by
  set z := metricProj Z (zBar - η • F zBar)
  have hmem := projectedGradStep_normal_mem hcl hconv F hη hzBar
  have hle := tangentResidual_le_norm_add F hmem
  have heq : F z + (η⁻¹ • (zBar - z) - F zBar) = η⁻¹ • (zBar - z) + (F z - F zBar) := by abel
  rwa [heq] at hle

/-- Lipschitz upper bound on the projected-gradient residual norm in terms of the distance from
`zBar` to any variational-inequality solution `zStar`. -/
theorem norm_projectedGradStep_residual_le {Z : Set E} (hcl : IsClosed Z) (hconv : Convex ℝ Z)
    {F : E → E} {L η : ℝ} (hL : 0 ≤ L) (hlip : ∀ u ∈ Z, ∀ v ∈ Z, ‖F u - F v‖ ≤ L * ‖u - v‖)
    (hη : 0 < η) {zBar zStar : E} (hzBar : zBar ∈ Z) (hzStar : zStar ∈ Z)
    (hstar : tangentResidual Z F zStar = 0) :
    ‖η⁻¹ • (zBar - metricProj Z (zBar - η • F zBar)) +
        (F (metricProj Z (zBar - η • F zBar)) - F zBar)‖ ≤
      (η⁻¹ + L) * (2 + η * L) * ‖zBar - zStar‖ := by
  set z := metricProj Z (zBar - η • F zBar)
  have hz : z ∈ Z := metricProj_mem ⟨zBar, hzBar⟩ hcl hconv (zBar - η • F zBar)
  have hfix : metricProj Z (zStar - η • F zStar) = zStar :=
    (tangentResidual_eq_zero_iff_metricProj_eq hcl hconv F hη hzStar).mp hstar
  have hproj_dist : ‖z - zStar‖ ≤ (1 + η * L) * ‖zBar - zStar‖ := by
    have h1 : ‖z - zStar‖ ≤ ‖(zBar - η • F zBar) - (zStar - η • F zStar)‖ := by
      have hlipP := (lipschitzWith_one_metricProj Z).dist_le_mul
        (zBar - η • F zBar) (zStar - η • F zStar)
      simpa [z, hfix, dist_eq_norm] using hlipP
    have h2 : (zBar - η • F zBar) - (zStar - η • F zStar) =
        (zBar - zStar) - η • (F zBar - F zStar) := by
      rw [smul_sub]; abel
    have h3 : ‖(zBar - zStar) - η • (F zBar - F zStar)‖ ≤
        ‖zBar - zStar‖ + ‖η • (F zBar - F zStar)‖ := norm_sub_le _ _
    have h4 : ‖η • (F zBar - F zStar)‖ = η * ‖F zBar - F zStar‖ := by
      rw [norm_smul, Real.norm_of_nonneg hη.le]
    have h5 : ‖F zBar - F zStar‖ ≤ L * ‖zBar - zStar‖ := hlip zBar hzBar zStar hzStar
    rw [h2] at h1
    nlinarith [norm_nonneg (zBar - zStar)]
  have hstep_dist : ‖z - zBar‖ ≤ (2 + η * L) * ‖zBar - zStar‖ := by
    have htri : ‖z - zBar‖ ≤ ‖z - zStar‖ + ‖zStar - zBar‖ := by
      rw [show z - zBar = (z - zStar) + (zStar - zBar) by abel]
      exact norm_add_le _ _
    rw [norm_sub_rev zStar zBar] at htri
    linarith
  have htri : ‖η⁻¹ • (zBar - z) + (F z - F zBar)‖ ≤
      ‖η⁻¹ • (zBar - z)‖ + ‖F z - F zBar‖ := norm_add_le _ _
  have hsmul : ‖η⁻¹ • (zBar - z)‖ = η⁻¹ * ‖z - zBar‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le), norm_sub_rev]
  have hF : ‖F z - F zBar‖ ≤ L * ‖z - zBar‖ := hlip z hz zBar hzBar
  have hnonneg : 0 ≤ η⁻¹ + L := add_nonneg (inv_nonneg.mpr hη.le) hL
  nlinarith

/-- Combined two-step bound for the tangent residual after a projected gradient step
`z = metricProj Z (zBar - η • F zBar)`. -/
theorem tangentResidual_metricProj_sub_smul_le {Z : Set E} (hcl : IsClosed Z) (hconv : Convex ℝ Z)
    {F : E → E} {L η : ℝ} (hL : 0 ≤ L) (hlip : ∀ u ∈ Z, ∀ v ∈ Z, ‖F u - F v‖ ≤ L * ‖u - v‖)
    (hη : 0 < η) {zBar zStar : E} (hzBar : zBar ∈ Z) (hzStar : zStar ∈ Z)
    (hstar : tangentResidual Z F zStar = 0) :
    tangentResidual Z F (metricProj Z (zBar - η • F zBar)) ≤
        ‖η⁻¹ • (zBar - metricProj Z (zBar - η • F zBar)) +
          (F (metricProj Z (zBar - η • F zBar)) - F zBar)‖ ∧
      ‖η⁻¹ • (zBar - metricProj Z (zBar - η • F zBar)) +
          (F (metricProj Z (zBar - η • F zBar)) - F zBar)‖ ≤
        (η⁻¹ + L) * (2 + η * L) * ‖zBar - zStar‖ :=
  ⟨tangentResidual_le_norm_projectedGradStep_residual hcl hconv F hη hzBar,
    norm_projectedGradStep_residual_le hcl hconv hL hlip hη hzBar hzStar hstar⟩

/-- Specialization of `Optimization.tangentResidual_metricProj_sub_smul_le` at stepsize `η = L⁻¹`:
the tangent residual after one projected gradient step is at most `6 * L * ‖zBar - zStar‖`. -/
theorem tangentResidual_metricProj_sub_inv_lip_le {Z : Set E}
    (hcl : IsClosed Z) (hconv : Convex ℝ Z) {F : E → E} {L : ℝ}
    (hL : 0 < L) (hlip : ∀ u ∈ Z, ∀ v ∈ Z, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {zBar zStar : E} (hzBar : zBar ∈ Z) (hzStar : zStar ∈ Z)
    (hstar : tangentResidual Z F zStar = 0) :
    tangentResidual Z F (metricProj Z (zBar - L⁻¹ • F zBar)) ≤ 6 * L * ‖zBar - zStar‖ := by
  have hboth := tangentResidual_metricProj_sub_smul_le hcl hconv hL.le hlip
    (inv_pos.mpr hL) hzBar hzStar hstar
  have hconst : ((L⁻¹)⁻¹ + L) * (2 + L⁻¹ * L) = 6 * L := by
    rw [inv_inv, inv_mul_cancel₀ hL.ne']
    ring
  have h2 := hboth.2
  rw [hconst] at h2
  exact le_trans hboth.1 h2

end ProjectedGradientStep

/-! ### Nontrivial benchmark and sharpness witnesses -/

section Witnesses

private lemma diam_Icc_neg_one_one : Metric.diam (Set.Icc (-1 : ℝ) 1) = 2 := by
  rw [Real.diam_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  norm_num

private lemma normalCone_Icc_one {c : ℝ} :
    c ∈ normalCone (Set.Icc (-1 : ℝ) 1) 1 ↔ 0 ≤ c := by
  rw [mem_normalCone_iff]
  constructor
  · rintro ⟨_, h⟩
    have h0 := h 0 (by constructor <;> norm_num)
    simp only [RCLike.inner_apply, conj_trivial] at h0
    linarith
  · intro hc
    refine ⟨by constructor <;> norm_num, fun y hy ↦ ?_⟩
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [hy.2]

private lemma normalCone_Icc_zero {c : ℝ} :
    c ∈ normalCone (Set.Icc (-1 : ℝ) 1) 0 ↔ c = 0 := by
  rw [mem_normalCone_iff]
  constructor
  · rintro ⟨_, h⟩
    have h1 := h 1 (by constructor <;> norm_num)
    have hm1 := h (-1) (by constructor <;> norm_num)
    simp only [RCLike.inner_apply, conj_trivial] at h1 hm1
    linarith
  · rintro rfl
    exact ⟨by constructor <;> norm_num, fun y _ ↦ by simp⟩

private lemma metricProj_Icc_neg_one_one (x : ℝ) :
    metricProj (Set.Icc (-1 : ℝ) 1) x = max (-1) (min 1 x) := by
  symm
  rw [eq_metricProj_iff (Set.nonempty_Icc.mpr (by norm_num)) isClosed_Icc (convex_Icc (-1) 1)]
  refine ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, fun y hy ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]
  rcases le_total x (-1) with hx1 | hx1
  · have hmin : min 1 x = x := min_eq_right (by linarith)
    have hmax : max (-1) x = -1 := max_eq_left hx1
    rw [hmin, hmax]
    nlinarith [hy.1]
  · rcases le_total x 1 with hx2 | hx2
    · have hmin : min 1 x = x := min_eq_right hx2
      have hmax : max (-1) x = x := max_eq_right hx1
      rw [hmin, hmax]
      ring_nf; norm_num
    · have hmin : min 1 x = 1 := min_eq_left hx2
      have hmax : max (-1) (1 : ℝ) = 1 := max_eq_right (by norm_num)
      rw [hmin, hmax]
      nlinarith [hy.2]

private lemma diam_prodSetLp_unitSquare :
    Metric.diam (prodSetLp (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)) = 2 * Real.sqrt 2 := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  have hbdd : Bornology.IsBounded (Set.Icc (-1 : ℝ) 1) := Metric.isBounded_Icc (-1) 1
  have hsq := diam_prodSetLp_sq hne hbdd hne hbdd
  rw [diam_Icc_neg_one_one] at hsq
  have hsq' : Metric.diam (prodSetLp (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)) ^ 2 =
      (2 * Real.sqrt 2) ^ 2 := by
    calc Metric.diam (prodSetLp (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)) ^ 2
        = 2 ^ 2 + 2 ^ 2 := hsq
      _ = 4 * (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      _ = (2 * Real.sqrt 2) ^ 2 := by ring
  nlinarith [Metric.diam_nonneg (s := prodSetLp (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)),
    Real.sqrt_nonneg 2]

/-- **Sharpness witness for the duality-gap bound**: on `[-1, 1] × [-1, 1]` with `f(x, y) = x - y`
at `z = (1, 1)`, `dualityGapOn f X Y 1 1 = 4`, `Metric.diam Z = 2 * √2`,
`tangentResidual Z F z = √2`, and the bound `dualityGapOn ≤ Metric.diam * tangentResidual` holds
with exact equality. -/
theorem dualityGapOn_diam_tangentResidual_sharp_witness :
    let X : Set ℝ := Set.Icc (-1) 1
    let Z : Set (WithLp 2 (ℝ × ℝ)) := prodSetLp X X
    let f : ℝ → ℝ → ℝ := fun x y ↦ x - y
    let gx : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let gy : ℝ → ℝ → ℝ := fun _ _ ↦ -1
    let z : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
    dualityGapOn f X X z.fst z.snd = 4 ∧
      Metric.diam Z = 2 * Real.sqrt 2 ∧
      tangentResidual Z (saddleGradOp gx gy) z = Real.sqrt 2 ∧
      dualityGapOn f X X z.fst z.snd =
        Metric.diam Z * tangentResidual Z (saddleGradOp gx gy) z := by
  intro X Z f gx gy z
  have hz : z ∈ Z := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [z] <;> norm_num
  have hdiam : Metric.diam Z = 2 * Real.sqrt 2 := diam_prodSetLp_unitSquare
  have hgap : dualityGapOn f X X z.fst z.snd = 4 := by
    rw [dualityGapOn_def]
    have hsup : sSup ((fun v ↦ f z.fst v) '' X) = 2 := by
      refine le_antisymm ?_ ?_
      · refine csSup_le ((Set.nonempty_Icc.mpr (by norm_num)).image _) ?_
        rintro _ ⟨v, hv, rfl⟩
        change 1 - v ≤ 2
        linarith [hv.1]
      · refine le_csSup ⟨2, ?_⟩
          ⟨-1, by constructor <;> norm_num, by change 1 - (-1 : ℝ) = 2; norm_num⟩
        rintro _ ⟨v, hv, rfl⟩
        change 1 - v ≤ 2
        linarith [hv.1]
    have hinf : sInf ((fun u ↦ f u z.snd) '' X) = -2 := by
      refine le_antisymm ?_ ?_
      · refine csInf_le ⟨-2, ?_⟩
          ⟨-1, by constructor <;> norm_num, by change (-1 : ℝ) - 1 = -2; norm_num⟩
        rintro _ ⟨u, hu, rfl⟩
        change -2 ≤ u - 1
        linarith [hu.1]
      · refine le_csInf ((Set.nonempty_Icc.mpr (by norm_num)).image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        change -2 ≤ u - 1
        linarith [hu.1]
    rw [hsup, hinf]
    norm_num
  have htan : tangentResidual Z (saddleGradOp gx gy) z = Real.sqrt 2 := by
    refine le_antisymm ?_ ?_
    · have hle := tangentResidual_le_norm_add (saddleGradOp gx gy) (zero_mem_normalCone hz)
      have hnorm : ‖saddleGradOp gx gy z + 0‖ = Real.sqrt 2 := by
        rw [add_zero, ← Real.sqrt_sq (norm_nonneg _), norm_saddleGradOp_sq_eq]
        change Real.sqrt (‖(1 : ℝ)‖ ^ 2 + ‖(-1 : ℝ)‖ ^ 2) = Real.sqrt 2
        norm_num
      rwa [hnorm] at hle
    · rw [le_tangentResidual_iff (saddleGradOp gx gy) hz]
      intro c hc
      rw [mem_normalCone_prodSetLp_iff] at hc
      have hc1 : 0 ≤ c.fst := normalCone_Icc_one.mp hc.1
      have hc2 : 0 ≤ c.snd := normalCone_Icc_one.mp hc.2
      have hsq : ‖saddleGradOp gx gy z + c‖ ^ 2 = (1 + c.fst) ^ 2 + (1 + c.snd) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
        change ⟪(saddleGradOp gx gy z).fst + c.fst, (saddleGradOp gx gy z).fst + c.fst⟫_ℝ +
          ⟪(saddleGradOp gx gy z).snd + c.snd, (saddleGradOp gx gy z).snd + c.snd⟫_ℝ = _
        rw [saddleGradOp_fst, saddleGradOp_snd]
        simp only [RCLike.inner_apply, conj_trivial, gx, gy, neg_neg]
        ring
      have hge : 2 ≤ ‖saddleGradOp gx gy z + c‖ ^ 2 := by rw [hsq]; nlinarith
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hge
  refine ⟨hgap, hdiam, htan, ?_⟩
  rw [hgap, hdiam, htan]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linarith

/-- **Constrained bilinear saddle witness**: for `f(x, y) = x * y` on `[-1, 1] × [-1, 1]` at the
boundary corner `z = (1, 1)`, the duality gap is `2`, the tangent residual is `1` (strictly less
than the unconstrained gradient-operator norm `√2` due to active normal-cone cancellation), and
`dualityGapOn ≤ Metric.diam * tangentResidual`. -/
theorem bilinear_saddle_tangentResidual_witness :
    let X : Set ℝ := Set.Icc (-1) 1
    let Z : Set (WithLp 2 (ℝ × ℝ)) := prodSetLp X X
    let f : ℝ → ℝ → ℝ := fun x y ↦ x * y
    let gx : ℝ → ℝ → ℝ := fun _ y ↦ y
    let gy : ℝ → ℝ → ℝ := fun x _ ↦ x
    let z : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
    dualityGapOn f X X z.fst z.snd = 2 ∧
      tangentResidual Z (saddleGradOp gx gy) z = 1 ∧
      ‖saddleGradOp gx gy z‖ = Real.sqrt 2 ∧
      tangentResidual Z (saddleGradOp gx gy) z < ‖saddleGradOp gx gy z‖ ∧
      dualityGapOn f X X z.fst z.snd ≤
        Metric.diam Z * tangentResidual Z (saddleGradOp gx gy) z := by
  intro X Z f gx gy z
  have hz : z ∈ Z := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [z] <;> norm_num
  have hgap : dualityGapOn f X X z.fst z.snd = 2 := by
    rw [dualityGapOn_def]
    have hsup : sSup ((fun v ↦ f z.fst v) '' X) = 1 := by
      refine le_antisymm ?_ ?_
      · refine csSup_le ((Set.nonempty_Icc.mpr (by norm_num)).image _) ?_
        rintro _ ⟨v, hv, rfl⟩
        change 1 * v ≤ 1
        linarith [hv.2]
      · refine le_csSup ⟨1, ?_⟩
          ⟨1, by constructor <;> norm_num, by change (1 : ℝ) * 1 = 1; norm_num⟩
        rintro _ ⟨v, hv, rfl⟩
        change 1 * v ≤ 1
        linarith [hv.2]
    have hinf : sInf ((fun u ↦ f u z.snd) '' X) = -1 := by
      refine le_antisymm ?_ ?_
      · refine csInf_le ⟨-1, ?_⟩
          ⟨-1, by constructor <;> norm_num, by change (-1 : ℝ) * 1 = -1; norm_num⟩
        rintro _ ⟨u, hu, rfl⟩
        change -1 ≤ u * 1
        linarith [hu.1]
      · refine le_csInf ((Set.nonempty_Icc.mpr (by norm_num)).image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        change -1 ≤ u * 1
        linarith [hu.1]
    rw [hsup, hinf]
    norm_num
  have htan : tangentResidual Z (saddleGradOp gx gy) z = 1 := by
    refine le_antisymm ?_ ?_
    · let c₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 1)
      have hc₀ : c₀ ∈ normalCone Z z := by
        rw [mem_normalCone_prodSetLp_iff]
        exact ⟨normalCone_Icc_one.mpr (by change (0 : ℝ) ≤ 0; norm_num),
          normalCone_Icc_one.mpr (by change (0 : ℝ) ≤ 1; norm_num)⟩
      have hle := tangentResidual_le_norm_add (saddleGradOp gx gy) hc₀
      have hnorm : ‖saddleGradOp gx gy z + c₀‖ = 1 := by
        have hsq : ‖saddleGradOp gx gy z + c₀‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
          change ⟪(saddleGradOp gx gy z).fst + c₀.fst, (saddleGradOp gx gy z).fst + c₀.fst⟫_ℝ +
            ⟪(saddleGradOp gx gy z).snd + c₀.snd, (saddleGradOp gx gy z).snd + c₀.snd⟫_ℝ = 1
          rw [saddleGradOp_fst, saddleGradOp_snd]
          change ⟪(1 : ℝ) + 0, (1 : ℝ) + 0⟫_ℝ + ⟪-(1 : ℝ) + 1, -(1 : ℝ) + 1⟫_ℝ = 1
          simp only [RCLike.inner_apply, conj_trivial]
          norm_num
        nlinarith [norm_nonneg (saddleGradOp gx gy z + c₀)]
      rwa [hnorm] at hle
    · rw [le_tangentResidual_iff (saddleGradOp gx gy) hz]
      intro c hc
      rw [mem_normalCone_prodSetLp_iff] at hc
      have hc1 : 0 ≤ c.fst := normalCone_Icc_one.mp hc.1
      have hsq : ‖saddleGradOp gx gy z + c‖ ^ 2 = (1 + c.fst) ^ 2 + (-1 + c.snd) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
        change ⟪(saddleGradOp gx gy z).fst + c.fst, (saddleGradOp gx gy z).fst + c.fst⟫_ℝ +
          ⟪(saddleGradOp gx gy z).snd + c.snd, (saddleGradOp gx gy z).snd + c.snd⟫_ℝ = _
        rw [saddleGradOp_fst, saddleGradOp_snd]
        change ⟪(1 : ℝ) + c.fst, (1 : ℝ) + c.fst⟫_ℝ +
          ⟪-(1 : ℝ) + c.snd, -(1 : ℝ) + c.snd⟫_ℝ = _
        simp only [RCLike.inner_apply, conj_trivial]
        ring
      have hge : 1 ≤ ‖saddleGradOp gx gy z + c‖ ^ 2 := by
        rw [hsq]; nlinarith [sq_nonneg (-1 + c.snd)]
      nlinarith [norm_nonneg (saddleGradOp gx gy z + c)]
  have hnormF : ‖saddleGradOp gx gy z‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_saddleGradOp_sq_eq]
    change Real.sqrt (‖(1 : ℝ)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2) = Real.sqrt 2
    norm_num
  have hlt : tangentResidual Z (saddleGradOp gx gy) z < ‖saddleGradOp gx gy z‖ := by
    rw [htan, hnormF]
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact h1
  have hbound : dualityGapOn f X X z.fst z.snd ≤
      Metric.diam Z * tangentResidual Z (saddleGradOp gx gy) z := by
    rw [hgap, htan, diam_prodSetLp_unitSquare, mul_one]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  exact ⟨hgap, htan, hnormF, hlt, hbound⟩

/-- **Active-projection step-bound witness**: for the `1`-Lipschitz bilinear saddle operator
`F(x, y) = (y, -x)` on `[-1, 1] × [-1, 1]` with variational-inequality solution `zStar = (0, 0)`,
starting from `zBar = (1, 1)` with stepsize `η = 1⁻¹ = 1` triggers an active boundary projection to
`z = (0, 1)` with strictly positive tangent residual `1`, satisfying
`tangentResidual Z F z ≤ 6 * 1 * ‖zBar - zStar‖`. -/
theorem bilinear_projectedGradStep_witness :
    let X : Set ℝ := Set.Icc (-1) 1
    let Z : Set (WithLp 2 (ℝ × ℝ)) := prodSetLp X X
    let F : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
      saddleGradOp (fun _ y ↦ y) (fun x _ ↦ x)
    let zStar : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 0)
    let zBar : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
    let z : WithLp 2 (ℝ × ℝ) := metricProj Z (zBar - (1 : ℝ)⁻¹ • F zBar)
    tangentResidual Z F zStar = 0 ∧
      z = WithLp.toLp 2 (0, 1) ∧
      tangentResidual Z F z = 1 ∧
      tangentResidual Z F z ≤ 6 * (1 : ℝ) * ‖zBar - zStar‖ := by
  intro X Z F zStar zBar z
  have hneX : X.Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  have hclX : IsClosed X := isClosed_Icc
  have hconvX : Convex ℝ X := convex_Icc (-1) 1
  have hzStar : zStar ∈ Z := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [zStar] <;> norm_num
  have hzBar : zBar ∈ Z := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [zBar] <;> norm_num
  have hstar : tangentResidual Z F zStar = 0 := by
    rw [tangentResidual_eq_zero_iff_neg_mem_normalCone F hzStar, mem_normalCone_prodSetLp_iff]
    have hFz : F zStar = 0 := by
      apply WithLp.ofLp_injective 2
      ext
      · change (F zStar).fst = 0
        rw [saddleGradOp_fst]; rfl
      · change (F zStar).snd = 0
        rw [saddleGradOp_snd]
        change -(0 : ℝ) = 0
        norm_num
    rw [hFz, neg_zero]
    exact ⟨zero_mem_normalCone hzStar.1, zero_mem_normalCone hzStar.2⟩
  have hz_eq : z = WithLp.toLp 2 (0, 1) := by
    dsimp only [z]
    rw [metricProj_prodSetLp hneX hclX hconvX hneX hclX hconvX]
    have hsub : zBar - (1 : ℝ)⁻¹ • F zBar = WithLp.toLp 2 (0, 2) := by
      apply WithLp.ofLp_injective 2
      ext
      · change (1 : ℝ) - (1 : ℝ)⁻¹ * (F zBar).fst = 0
        rw [saddleGradOp_fst]
        change (1 : ℝ) - (1 : ℝ)⁻¹ * 1 = 0
        norm_num
      · change (1 : ℝ) - (1 : ℝ)⁻¹ * (F zBar).snd = 2
        rw [saddleGradOp_snd]
        change (1 : ℝ) - (1 : ℝ)⁻¹ * -(1 : ℝ) = 2
        norm_num
    rw [hsub]
    apply WithLp.ofLp_injective 2
    ext
    · change metricProj X 0 = 0
      rw [metricProj_Icc_neg_one_one]; norm_num
    · change metricProj X 2 = 1
      rw [metricProj_Icc_neg_one_one]; norm_num
  have htan : tangentResidual Z F z = 1 := by
    rw [hz_eq]
    let z1 : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 1)
    have hz1 : z1 ∈ Z := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [z1] <;> norm_num
    refine le_antisymm ?_ ?_
    · have hle := tangentResidual_le_norm_add F (zero_mem_normalCone hz1)
      have hnorm : ‖F z1 + 0‖ = 1 := by
        rw [add_zero, ← Real.sqrt_sq (norm_nonneg _), norm_saddleGradOp_sq_eq]
        change Real.sqrt (‖(1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = 1
        norm_num
      rwa [hnorm] at hle
    · rw [le_tangentResidual_iff F hz1]
      intro c hc
      rw [mem_normalCone_prodSetLp_iff] at hc
      have hc1 : c.fst = 0 := normalCone_Icc_zero.mp hc.1
      have hsq : ‖F z1 + c‖ ^ 2 = 1 + c.snd ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
        change ⟪(F z1).fst + c.fst, (F z1).fst + c.fst⟫_ℝ +
          ⟪(F z1).snd + c.snd, (F z1).snd + c.snd⟫_ℝ = 1 + c.snd ^ 2
        rw [saddleGradOp_fst, saddleGradOp_snd, hc1]
        change ⟪(1 : ℝ) + 0, (1 : ℝ) + 0⟫_ℝ +
          ⟪-(0 : ℝ) + c.snd, -(0 : ℝ) + c.snd⟫_ℝ = 1 + c.snd ^ 2
        simp only [RCLike.inner_apply, conj_trivial]
        ring
      have hge : 1 ≤ ‖F z1 + c‖ ^ 2 := by rw [hsq]; nlinarith [sq_nonneg c.snd]
      nlinarith [norm_nonneg (F z1 + c)]
  have hlip : ∀ u ∈ Z, ∀ v ∈ Z, ‖F u - F v‖ ≤ 1 * ‖u - v‖ := by
    intro u _ v _
    rw [one_mul]
    have hsq : ‖F u - F v‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      change ⟪(F u).fst - (F v).fst, (F u).fst - (F v).fst⟫_ℝ +
          ⟪(F u).snd - (F v).snd, (F u).snd - (F v).snd⟫_ℝ =
        ⟪u.fst - v.fst, u.fst - v.fst⟫_ℝ + ⟪u.snd - v.snd, u.snd - v.snd⟫_ℝ
      rw [saddleGradOp_fst, saddleGradOp_fst, saddleGradOp_snd, saddleGradOp_snd]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    nlinarith [norm_nonneg (F u - F v), norm_nonneg (u - v)]
  have hstep := tangentResidual_metricProj_sub_inv_lip_le
    (isClosed_prodSetLp hclX hclX) (convex_prodSetLp hconvX hconvX)
    (by norm_num : (0 : ℝ) < 1) hlip hzBar hzStar hstar
  exact ⟨hstar, hz_eq, htan, hstep⟩

end Witnesses

end Optimization
