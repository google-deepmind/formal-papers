module

public import PaperLib.Analysis.QuantitativeRectifiability.Basic
public import PaperLib.Analysis.QuantitativeRectifiability.CalderonZygmundKernel
public import PaperLib.Analysis.QuantitativeRectifiability.RieszKernelCalculus
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Ahlfors–David Regular Measures, Truncated Riesz Transforms, and Parallel-Plane Approximations

This module develops measure-theoretic, singular-integral, and multi-scale affine-plane
foundations for quantitative rectifiability of Radon measures on $\mathbb{R}^m$:

1. **Ahlfors–David regular and uniformly rectifiable measures**: `IsADRegularMeasureWith`,
   `IsADRegularMeasure`, `IsUniformlyRectifiableMeasureWith`, `IsUniformlyRectifiableMeasure`,
   `HasBallUpperGrowth`, global ball upper-growth packing
   (`IsADRegularMeasureWith.dim_le_ambient_of_ediam_pos`,
   `IsADRegularMeasureWith.hasBallUpperGrowth`, `IsADRegularMeasureWith.hasUpperGrowth`),
   positive support diameter for $d \ge 1$ (`IsADRegularMeasureWith.ediam_support_pos`), and
   $\mathcal{H}^d \llcorner_E$ bridges (`IsADRegularSetWith.isADRegularMeasureWith`,
   `IsUniformlyRectifiableSetWith.isUniformlyRectifiableMeasureWith`).
2. **Truncated $n$-Riesz transforms and $L^2(\mu)$-boundedness**: `truncatedRieszTransform`,
   `truncatedRieszCoord`, `HasL2BoundedRieszTransformWith`, `HasL2BoundedRieszTransform`, linearity,
   coordinate projection, kernel majorization, and
   `HasL2BoundedRieszTransformWith.integral_norm_sq_le`.
3. **Affine $n$-planes, $\mathrm{BAUP}$, $\mathrm{BAUPP}$, and $\mathrm{BWGL}$**:
   `planeFamilyUnion`, `bilateralApproxError`, `IsBilateralPlaneFamilyApprox`, `IsBAUPAt`,
   `IsBAUPPAt`, `IsBWGLAt`, `EuclideanSpace.hyperplane`, `EuclideanSpace.infDist_hyperplane`,
   `exists_linearIsometryEquiv_parallel_hyperplanes`, Euclidean isometry invariance, and
   `HasBAUP`, `HasBAUPP`, `HasBWGL` (`HasBWGL.hasBAUPP`, `HasBAUPP.hasBAUP`).

## Main declarations

* `MeasureTheory.HasBallUpperGrowth`, `MeasureTheory.IsADRegularMeasureWith`,
  `MeasureTheory.IsADRegularMeasure`, `MeasureTheory.IsUniformlyRectifiableMeasureWith`,
  `MeasureTheory.IsUniformlyRectifiableMeasure`,
  `MeasureTheory.IsADRegularMeasureWith.dim_le_ambient_of_ediam_pos`,
  `MeasureTheory.IsADRegularMeasureWith.hasBallUpperGrowth`,
  `MeasureTheory.IsADRegularMeasureWith.hasUpperGrowth`
* `MeasureTheory.truncatedRieszTransform`, `MeasureTheory.truncatedRieszCoord`,
  `MeasureTheory.HasL2BoundedRieszTransformWith`, `MeasureTheory.HasL2BoundedRieszTransform`,
  `MeasureTheory.HasL2BoundedRieszTransformWith.integral_norm_sq_le`
* `MeasureTheory.planeFamilyUnion`, `MeasureTheory.bilateralApproxError`,
  `MeasureTheory.IsBilateralPlaneFamilyApprox`, `MeasureTheory.IsBAUPAt`,
  `MeasureTheory.IsBAUPPAt`, `MeasureTheory.IsBWGLAt`, `EuclideanSpace.hyperplane`,
  `EuclideanSpace.infDist_hyperplane`,
  `MeasureTheory.exists_linearIsometryEquiv_parallel_hyperplanes`, `MeasureTheory.HasBAUP`,
  `MeasureTheory.HasBAUPP`, `MeasureTheory.HasBWGL`, `MeasureTheory.HasBWGL.hasBAUPP`,
  `MeasureTheory.HasBAUPP.hasBAUP`

## References

* Xavier Tolsa, *Riesz transforms and the BAUPP and BWGL criteria for uniform rectifiability*,
  arXiv:2509.26547 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Ahlfors–David Regular and Uniformly Rectifiable Radon Measures -/

section ADRegularMeasure

variable {m : ℕ}

/-- A Borel measure $\mu$ on $\mathbb{R}^m$ has $d$-dimensional ball upper growth with constant
$C > 0$ if $\mu(B(x, r)) \le C r^d$ for all centers $x \in \mathbb{R}^m$ and radii $r > 0$. -/
def HasBallUpperGrowth (d : ℕ) (C : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin m))) : Prop := 0 < C ∧
  ∀ x : EuclideanSpace ℝ (Fin m), ∀ r : ℝ, 0 < r → μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d)

/-- Definitional expansion of `MeasureTheory.HasBallUpperGrowth`. -/
theorem hasBallUpperGrowth_def (d : ℕ) (C : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin m))) :
    HasBallUpperGrowth d C μ = (0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin m), ∀ r : ℝ, 0 < r →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d)) := rfl

/-- Logical characterization of `MeasureTheory.HasBallUpperGrowth`. -/
theorem hasBallUpperGrowth_iff {d : ℕ} {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin m))} :
    HasBallUpperGrowth d C μ ↔ 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin m), ∀ r : ℝ, 0 < r →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d) := Iff.rfl

/-- Strict positivity of the growth constant in `MeasureTheory.HasBallUpperGrowth`. -/
theorem HasBallUpperGrowth.pos_constant {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (h : HasBallUpperGrowth d C μ) : 0 < C := h.1

/-- Open-ball upper growth bound from `MeasureTheory.HasBallUpperGrowth`. -/
theorem HasBallUpperGrowth.measure_ball_le {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (h : HasBallUpperGrowth d C μ)
    (x : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d) := h.2 x r hr

/-- Monotonicity of `MeasureTheory.HasBallUpperGrowth` in the growth constant. -/
theorem HasBallUpperGrowth.mono {d : ℕ} {C₁ C₂ : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (h : HasBallUpperGrowth d C₁ μ) (hC : C₁ ≤ C₂) :
    HasBallUpperGrowth d C₂ μ := ⟨h.pos_constant.trans_le hC, fun x _ hr ↦
  (h.measure_ball_le x hr).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hC (pow_nonneg hr.le d)))⟩

/-- In codimension one (`EuclideanSpace ℝ (Fin (n + 1))`), `MeasureTheory.HasBallUpperGrowth` is
definitionally equivalent to `MeasureTheory.HasUpperGrowth`. -/
theorem hasBallUpperGrowth_codimOne_iff_hasUpperGrowth {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} :
    HasBallUpperGrowth n C μ ↔ HasUpperGrowth n C μ := Iff.rfl

/-- Upgrade from `MeasureTheory.HasBallUpperGrowth` to `MeasureTheory.HasUpperGrowth` in
codimension one. -/
theorem HasBallUpperGrowth.hasUpperGrowth {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (h : HasBallUpperGrowth n C μ) :
    HasUpperGrowth n C μ := h

/-- Quantitative $d$-dimensional Ahlfors–David regularity for a Radon measure $\mu$ on
$\mathbb{R}^m$ with constant $C > 0$. -/
def IsADRegularMeasureWith (d : ℕ) (C : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsFiniteMeasureOnCompacts μ ∧ 0 < C ∧ μ.support.Nonempty ∧ μ μ.support ≠ 0 ∧
    (1 ≤ d → ∀ x ∈ μ.support, μ {x} = 0) ∧ (∀ x ∈ μ.support, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal r ≤ Metric.ediam μ.support →
        ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μ (Metric.ball x r) ∧
          μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d))

/-- Definitional expansion of `MeasureTheory.IsADRegularMeasureWith`. -/
theorem isADRegularMeasureWith_def (d : ℕ) (C : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin m))) :
    IsADRegularMeasureWith d C μ = (IsFiniteMeasureOnCompacts μ ∧ 0 < C ∧ μ.support.Nonempty ∧
      μ μ.support ≠ 0 ∧ (1 ≤ d → ∀ x ∈ μ.support, μ {x} = 0) ∧
      (∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ Metric.ediam μ.support →
        ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μ (Metric.ball x r) ∧
          μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d))) := rfl

/-- Logical characterization of `MeasureTheory.IsADRegularMeasureWith`. -/
theorem isADRegularMeasureWith_iff {d : ℕ} {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin m))} :
    IsADRegularMeasureWith d C μ ↔ IsFiniteMeasureOnCompacts μ ∧ 0 < C ∧ μ.support.Nonempty ∧
      μ μ.support ≠ 0 ∧ (1 ≤ d → ∀ x ∈ μ.support, μ {x} = 0) ∧
      (∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ Metric.ediam μ.support →
        ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μ (Metric.ball x r) ∧
          μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d)) := Iff.rfl

/-- Local finiteness on compact sets for an Ahlfors–David regular measure. -/
theorem IsADRegularMeasureWith.isFiniteMeasureOnCompacts {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ) :
    IsFiniteMeasureOnCompacts μ := hμ.1

/-- Strict positivity of the Ahlfors–David regularity constant. -/
theorem IsADRegularMeasureWith.pos_constant {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ) : 0 < C := hμ.2.1

/-- Nonemptiness of `μ.support` for an Ahlfors–David regular measure. -/
theorem IsADRegularMeasureWith.nonempty_support {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ) :
    μ.support.Nonempty := hμ.2.2.1

/-- Nonzero total measure of `μ.support` for an Ahlfors–David regular measure. -/
theorem IsADRegularMeasureWith.measure_support_ne_zero {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ) :
    μ μ.support ≠ 0 := hμ.2.2.2.1

/-- Vanishing singleton measure on `μ.support` when `1 ≤ d`. -/
theorem IsADRegularMeasureWith.measure_singleton {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ) (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin m)) (hx : x ∈ μ.support) : μ {x} = 0 := hμ.2.2.2.2.1 hd x hx

/-- Lower Ahlfors–David ball bound on `μ.support` up to `Metric.ediam μ.support`. -/
theorem IsADRegularMeasureWith.lower_bound {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r)
    (hr_diam : ENNReal.ofReal r ≤ Metric.ediam μ.support) :
    ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μ (Metric.ball x r) := (hμ.2.2.2.2.2 x hx r hr hr_diam).1

/-- Upper Ahlfors–David ball bound on `μ.support` up to `Metric.ediam μ.support`. -/
theorem IsADRegularMeasureWith.upper_bound {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r)
    (hr_diam : ENNReal.ofReal r ≤ Metric.ediam μ.support) :
    μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d) := (hμ.2.2.2.2.2 x hx r hr hr_diam).2

/-- Topological closedness of `μ.support`. -/
theorem IsADRegularMeasureWith.isClosed_support {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (_ : IsADRegularMeasureWith d C μ) :
    IsClosed μ.support := Measure.isClosed_support

/-- Vanishing of `μ` outside `μ.support`. -/
theorem IsADRegularMeasureWith.measure_compl_support {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ) :
    μ μ.supportᶜ = 0 := by have := hμ.isFiniteMeasureOnCompacts; exact Measure.measure_compl_support

/-- Every Ahlfors–David regular measure of dimension `d ≥ 1` has strictly positive support
diameter. -/
theorem IsADRegularMeasureWith.ediam_support_pos {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ) (hd : 1 ≤ d) :
    0 < Metric.ediam μ.support := pos_iff_ne_zero.mpr fun hzero ↦ hμ.measure_support_ne_zero (by
  obtain ⟨x₀, hx₀⟩ := hμ.nonempty_support
  exact measure_mono_null (fun y hy ↦
    edist_le_zero.mp ((Metric.edist_le_ediam_of_mem hy hx₀).trans_eq hzero))
    (hμ.measure_singleton hd x₀ hx₀))

private lemma exists_pos_real_le_ediam {α : Type*} [PseudoEMetricSpace α] {s : Set α}
    (hs : 0 < Metric.ediam s) : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ Metric.ediam s := by
  by_cases htop : Metric.ediam s = ⊤
  · exact ⟨1, one_pos, htop ▸ le_top⟩
  · exact ⟨(Metric.ediam s).toReal, ENNReal.toReal_pos hs.ne' htop, (ENNReal.ofReal_toReal htop).le⟩

/-- Whenever `μ.support` has positive diameter, any Ahlfors–David regularity constant satisfies
`1 ≤ C`. -/
theorem IsADRegularMeasureWith.one_le_of_ediam_pos {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ)
    (hdiam : 0 < Metric.ediam μ.support) : 1 ≤ C := by
  obtain ⟨x₀, hx₀⟩ := hμ.nonempty_support
  obtain ⟨r, hr_pos, hr_diam⟩ := exists_pos_real_le_ediam hdiam
  have hle := (hμ.lower_bound hx₀ hr_pos hr_diam).trans (hμ.upper_bound hx₀ hr_pos hr_diam)
  have hC := hμ.pos_constant
  have hinv : C⁻¹ ≤ C := le_of_mul_le_mul_right
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle) (pow_pos hr_pos d)
  nlinarith [(inv_mul_cancel₀ hC.ne').symm.trans_le (mul_le_mul_of_nonneg_right hinv hC.le)]

/-- Monotonicity of `MeasureTheory.IsADRegularMeasureWith` in the constant (`C₁ ≤ C₂`). -/
theorem IsADRegularMeasureWith.mono {d : ℕ} {C₁ C₂ : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C₁ μ)
    (hC : C₁ ≤ C₂) : IsADRegularMeasureWith d C₂ μ :=
  have hC₁ : 0 < C₁ := hμ.pos_constant
  ⟨hμ.isFiniteMeasureOnCompacts, hC₁.trans_le hC, hμ.nonempty_support,
    hμ.measure_support_ne_zero, hμ.2.2.2.2.1, fun _ hx _ hr hd ↦
      ⟨le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ (hC₁.trans_le hC) hC₁).mpr hC) (pow_nonneg hr.le d)))
        (hμ.lower_bound hx hr hd),
      le_trans (hμ.upper_bound hx hr hd)
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (pow_nonneg hr.le d)))⟩⟩

private lemma card_separated_in_closedBall_le
    {x₀ : EuclideanSpace ℝ (Fin m)} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {S : Finset (EuclideanSpace ℝ (Fin m))}
    (hS_sub : (↑S : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.closedBall x₀ R)
    (hS_sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ dist a b) :
    (S.card : ℝ) * (δ / 2) ^ m ≤ (R + δ / 2) ^ m := by
  have hdisj : (↑S : Set (EuclideanSpace ℝ (Fin m))).PairwiseDisjoint
      (fun a ↦ Metric.ball a (δ / 2)) := fun a ha b hb hab ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro z hza hzb
    have htri := dist_triangle a z b; rw [dist_comm a z] at htri
    linarith [Metric.mem_ball.mp hza, Metric.mem_ball.mp hzb, hS_sep a ha b hb hab]
  have hunion_sub : (⋃ a ∈ S, Metric.ball a (δ / 2)) ⊆ Metric.ball x₀ (R + δ / 2) :=
    iUnion₂_subset fun a ha z hz ↦ Metric.mem_ball.mpr (by
      linarith [dist_triangle z a x₀, Metric.mem_ball.mp hz, Metric.mem_closedBall.mp (hS_sub ha)])
  have hvol_le : ∑ a ∈ S, volume (Metric.ball a (δ / 2)) ≤ volume (Metric.ball x₀ (R + δ / 2)) :=
    (measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)).symm.trans_le
      (measure_mono hunion_sub)
  simp_rw [Measure.addHaar_ball_of_pos volume _ (half_pos hδ),
    Measure.addHaar_ball_of_pos volume x₀ (by positivity : 0 < R + δ / 2),
    finrank_euclideanSpace_fin, Finset.sum_const, nsmul_eq_mul] at hvol_le
  have hle_enn : (S.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ m) ≤
      ENNReal.ofReal ((R + δ / 2) ^ m) :=
    (ENNReal.mul_le_mul_iff_left
      (measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin m))) 0 zero_lt_one).ne'
      (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))).ne).mp
      (by simpa [mul_assoc] using hvol_le)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle_enn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn

private lemma measure_ball_eq_inter_support {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ)
    (x : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    μ (Metric.ball x r) = μ (Metric.ball x r ∩ μ.support) := by
  have hsub_compl : Metric.ball x r \ μ.support ⊆ μ.supportᶜ := fun _ hz ↦ hz.2
  calc μ (Metric.ball x r)
      = μ (Metric.ball x r ∩ μ.support) + μ (Metric.ball x r \ μ.support) := by
        rw [← measure_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
          (measurableSet_ball.diff hμ.isClosed_support.measurableSet), Set.inter_union_sdiff]
    _ = μ (Metric.ball x r ∩ μ.support) := by
        rw [measure_mono_null hsub_compl hμ.measure_compl_support, add_zero]

/-- Any Ahlfors–David `d`-regular measure on `ℝ^m` with positive support diameter satisfies
`d ≤ m`. -/
theorem IsADRegularMeasureWith.dim_le_ambient_of_ediam_pos {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ)
    (hdiam : 0 < Metric.ediam μ.support) : d ≤ m := by
  by_contra! hmd
  obtain ⟨x₀, hx₀⟩ := hμ.nonempty_support
  obtain ⟨r₀, hr₀_pos, hr₀_diam⟩ := exists_pos_real_le_ediam hdiam
  set R : ℝ := min 1 r₀
  have hR_pos : 0 < R := lt_min one_pos hr₀_pos
  have hR_diam : ENNReal.ofReal R ≤ Metric.ediam μ.support :=
    (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hr₀_diam
  have hC := hμ.pos_constant
  have hK_comp : IsCompact (μ.support ∩ Metric.closedBall x₀ R) :=
    (isCompact_closedBall x₀ R).of_isClosed_subset
      (hμ.isClosed_support.inter Metric.isClosed_closedBall) Set.inter_subset_right
  set U : ℝ := C⁻¹ * R ^ d
  set V : ℝ := C * (4 * R) ^ m
  have hU_pos : 0 < U := by positivity
  have hV_nn : 0 ≤ V := by positivity
  set ρ : ℝ := min R (U / (2 * (V + 1)))
  have hρ_pos : 0 < ρ := lt_min hR_pos (div_pos hU_pos (by positivity))
  have hρ_le_R : ρ ≤ R := min_le_left _ _
  have hρ_diam : ENNReal.ofReal ρ ≤ Metric.ediam μ.support :=
    (ENNReal.ofReal_le_ofReal hρ_le_R).trans hR_diam
  obtain ⟨F, hFK, hFsep, hFcov⟩ := exists_finset_maximal_separated hK_comp hρ_pos
  have hpack := card_separated_in_closedBall_le hR_pos hρ_pos
    (hFK.trans Set.inter_subset_right) hFsep
  have hF_card : (F.card : ℝ) ≤ (4 * R) ^ m * ρ⁻¹ ^ m := by
    have h1 : (F.card : ℝ) * (ρ / 2) ^ m ≤ (2 * R) ^ m :=
      hpack.trans (pow_le_pow_left₀ (by positivity) (by linarith) m)
    refine ((le_div_iff₀ (pow_pos (half_pos hρ_pos) m)).mpr h1).trans_eq ?_
    rw [← div_pow, div_div_eq_mul_div, mul_pow, inv_pow, div_eq_mul_inv]; ring
  have hcov_ball : Metric.ball x₀ R ∩ μ.support ⊆ ⋃ a ∈ F, Metric.ball a ρ := fun z ⟨hzB, hzS⟩ ↦
    let ⟨a, haF, hza⟩ := hFcov z ⟨hzS, Metric.ball_subset_closedBall hzB⟩; mem_biUnion haF hza
  have hmeas_ball : ENNReal.ofReal U ≤ ENNReal.ofReal ((F.card : ℝ) * (C * ρ ^ d)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    calc ENNReal.ofReal U ≤ μ (Metric.ball x₀ R) := hμ.lower_bound hx₀ hR_pos hR_diam
      _ = μ (Metric.ball x₀ R ∩ μ.support) := measure_ball_eq_inter_support hμ x₀ R
      _ ≤ μ (⋃ a ∈ F, Metric.ball a ρ) := measure_mono hcov_ball
      _ ≤ ∑ a ∈ F, μ (Metric.ball a ρ) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ F, ENNReal.ofReal (C * ρ ^ d) :=
          Finset.sum_le_sum fun a ha ↦ hμ.upper_bound (hFK ha).1 hρ_pos hρ_diam
      _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (C * ρ ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpow_tail : ρ ^ (d - m) ≤ ρ :=
    (pow_le_pow_of_le_one hρ_pos.le (hρ_le_R.trans (min_le_left _ _)) (by omega)).trans_eq
      (pow_one ρ)
  have hbound : U ≤ V * ρ := calc
    U ≤ (F.card : ℝ) * (C * ρ ^ d) := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmeas_ball
    _ ≤ ((4 * R) ^ m * ρ⁻¹ ^ m) * (C * ρ ^ d) :=
        mul_le_mul_of_nonneg_right hF_card (by positivity)
    _ = V * ((ρ⁻¹ * ρ) ^ m * ρ ^ (d - m)) := by
        rw [show ρ ^ d = ρ ^ m * ρ ^ (d - m) by rw [← pow_add, Nat.add_sub_of_le hmd.le], mul_pow]
        ring
    _ = V * ρ ^ (d - m) := by rw [inv_mul_cancel₀ hρ_pos.ne', one_pow, one_mul]
    _ ≤ V * ρ := mul_le_mul_of_nonneg_left hpow_tail hV_nn
  have h1 : V * ρ ≤ V * (U / (2 * (V + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hV_nn
  have h2 : V * (U / (2 * (V + 1))) < U := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-- Global $d$-dimensional ball upper growth with constant `8^m * C` for any Ahlfors–David
`d`-regular measure on `ℝ^m` with positive support diameter. -/
theorem IsADRegularMeasureWith.hasBallUpperGrowth {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ)
    (hdiam : 0 < Metric.ediam μ.support) :
    HasBallUpperGrowth d ((8 : ℝ) ^ m * C) μ := by
  have hC := hμ.pos_constant
  have hdm : d ≤ m := hμ.dim_le_ambient_of_ediam_pos hdiam
  refine ⟨by positivity, fun x r hr ↦ ?_⟩
  rw [measure_ball_eq_inter_support hμ x r]
  by_cases hne : (Metric.ball x r ∩ μ.support).Nonempty
  · obtain ⟨y, hyB, hyS⟩ := hne
    have hsub : Metric.ball x r ∩ μ.support ⊆ Metric.ball y (2 * r) := fun z ⟨hzB, _⟩ ↦ by
      have := Metric.mem_ball.mp hyB; have := Metric.mem_ball.mp hzB
      have := dist_triangle z x y; rw [dist_comm x y] at *; exact Metric.mem_ball.mpr (by linarith)
    by_cases h2r : ENNReal.ofReal (2 * r) ≤ Metric.ediam μ.support
    · refine (measure_mono hsub).trans ((hμ.upper_bound hyS (by positivity) h2r).trans ?_)
      refine ENNReal.ofReal_le_ofReal ?_; rw [mul_pow]
      have h28 : (2 : ℝ) ^ d ≤ (8 : ℝ) ^ m :=
        (pow_le_pow_right₀ one_le_two hdm).trans (pow_le_pow_left₀ zero_le_two (by norm_num) m)
      calc C * ((2 : ℝ) ^ d * r ^ d) = (2 : ℝ) ^ d * (C * r ^ d) := by ring
        _ ≤ (8 : ℝ) ^ m * (C * r ^ d) := mul_le_mul_of_nonneg_right h28 (by positivity)
        _ = (8 : ℝ) ^ m * C * r ^ d := by ring
    · push Not at h2r
      have hdiam_ne_top : Metric.ediam μ.support ≠ ⊤ := (h2r.trans ENNReal.ofReal_lt_top).ne
      set D : ℝ := (Metric.ediam μ.support).toReal
      have hD_pos : 0 < D := ENNReal.toReal_pos hdiam.ne' hdiam_ne_top
      have hD_eq : ENNReal.ofReal D = Metric.ediam μ.support := ENNReal.ofReal_toReal hdiam_ne_top
      have hD_lt : D < 2 * r :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * r)).mp (hD_eq.symm ▸ h2r)
      have hsupp_sub : μ.support ⊆ Metric.closedBall y D := fun z hz ↦ by
        rw [Metric.mem_closedBall]
        have hed := Metric.edist_le_ediam_of_mem hz hyS; rw [edist_dist] at hed
        exact (ENNReal.ofReal_le_ofReal_iff hD_pos.le).mp (hed.trans_eq hD_eq.symm)
      obtain ⟨S, hS_sub, hS_sep, hS_cov⟩ := exists_finset_maximal_separated
        ((isCompact_closedBall y D).of_isClosed_subset hμ.isClosed_support hsupp_sub)
        (half_pos hD_pos)
      have hpack := card_separated_in_closedBall_le hD_pos (half_pos hD_pos)
        (hS_sub.trans hsupp_sub) hS_sep
      have hS_card : (S.card : ℝ) ≤ (8 : ℝ) ^ m := by
        rw [show (D / 2) / 2 = D / 4 by ring] at hpack
        have h1 : (S.card : ℝ) * (D / 4) ^ m ≤ (2 * D) ^ m :=
          hpack.trans (pow_le_pow_left₀ (by positivity) (by linarith) m)
        refine ((le_div_iff₀ (pow_pos (by positivity) m)).mpr h1).trans_eq ?_
        rw [← div_pow]; field_simp [hD_pos.ne']; ring
      have hcov_supp : μ.support ⊆ ⋃ a ∈ S, Metric.ball a (D / 2) := fun z hz ↦
        let ⟨a, haS, hza⟩ := hS_cov z hz; mem_biUnion haS hza
      have hD2_diam : ENNReal.ofReal (D / 2) ≤ Metric.ediam μ.support :=
        (ENNReal.ofReal_le_ofReal (half_le_self hD_pos.le)).trans hD_eq.le
      have hmeas_supp : μ μ.support ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal (C * (D / 2) ^ d) := calc
        μ μ.support ≤ μ (⋃ a ∈ S, Metric.ball a (D / 2)) := measure_mono hcov_supp
        _ ≤ ∑ a ∈ S, μ (Metric.ball a (D / 2)) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _ ∈ S, ENNReal.ofReal (C * (D / 2) ^ d) :=
            Finset.sum_le_sum fun a ha ↦ hμ.upper_bound (hS_sub ha) (half_pos hD_pos) hD2_diam
        _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (C * (D / 2) ^ d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      refine (measure_mono Set.inter_subset_right).trans (hmeas_supp.trans ?_)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (S.card : ℝ) * (C * (D / 2) ^ d) ≤ (8 : ℝ) ^ m * (C * r ^ d) :=
            mul_le_mul hS_card (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) d) hC.le)
              (by positivity) (by positivity)
        _ = (8 : ℝ) ^ m * C * r ^ d := by ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le

/-- Global $n$-dimensional upper growth `MeasureTheory.HasUpperGrowth` with constant
`8^(n+1) * C` for a codimension-one Ahlfors–David `n`-regular measure on `ℝ^{n+1}` with
positive support diameter. -/
theorem IsADRegularMeasureWith.hasUpperGrowth {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsADRegularMeasureWith n C μ)
    (hdiam : 0 < Metric.ediam μ.support) : HasUpperGrowth n ((8 : ℝ) ^ (n + 1) * C) μ :=
  (hasBallUpperGrowth_codimOne_iff_hasUpperGrowth).mp (hμ.hasBallUpperGrowth hdiam)

/-- Existential $d$-dimensional Ahlfors–David regularity for a Radon measure $\mu$ on
$\mathbb{R}^m$. -/
def IsADRegularMeasure (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ C : ℝ, IsADRegularMeasureWith d C μ

/-- Logical characterization of `MeasureTheory.IsADRegularMeasure`. -/
theorem isADRegularMeasure_iff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))} :
    IsADRegularMeasure d μ ↔ ∃ C : ℝ, IsADRegularMeasureWith d C μ := Iff.rfl

/-- Forget the explicit constant of `MeasureTheory.IsADRegularMeasureWith`. -/
theorem IsADRegularMeasureWith.isADRegularMeasure {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ) :
    IsADRegularMeasure d μ := ⟨C, hμ⟩

/-- Nonemptiness of `μ.support` for an Ahlfors–David regular measure. -/
theorem IsADRegularMeasure.nonempty_support {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (hμ : IsADRegularMeasure d μ) : μ.support.Nonempty := let ⟨_, h⟩ := hμ; h.nonempty_support

/-- Positive support diameter for an Ahlfors–David regular measure of dimension `d ≥ 1`. -/
theorem IsADRegularMeasure.ediam_support_pos {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (hμ : IsADRegularMeasure d μ) (hd : 1 ≤ d) :
    0 < Metric.ediam μ.support := let ⟨_, h⟩ := hμ; h.ediam_support_pos hd

/-- Finiteness on compact sets for `μH[d].restrict E` whenever `E ⊆ ℝ^m` is `(d, C)`-ADR. -/
theorem IsADRegularSetWith.isFiniteMeasureOnCompacts_restrict {d : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E) :
    IsFiniteMeasureOnCompacts (μH[d].restrict E) :=
  ⟨fun _ hK ↦ hE.measure_restrict_lt_top_of_isBounded hK.isBounded⟩

/-- For any `(d, C)`-ADR set `E ⊆ ℝ^m`, the topological support of `μH[d].restrict E` equals `E`. -/
theorem IsADRegularSetWith.support_restrict_hausdorffMeasure_eq {d : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E) :
    (μH[d].restrict E).support = E := by
  refine Subset.antisymm
    (Measure.support_subset_of_isClosed hE.isClosed (ae_restrict_mem hE.isClosed.measurableSet)) ?_
  rw [Measure.support_eq_forall_isOpen]
  intro x hxE U hxU hU
  obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
  by_cases hdiam : Metric.ediam E = 0
  · have hE_eq : E = {x} := Subset.antisymm
      (fun y hy ↦ edist_le_zero.mp ((Metric.edist_le_ediam_of_mem hy hxE).trans_eq hdiam))
      (Set.singleton_subset_iff.mpr hxE)
    refine pos_iff_ne_zero.mpr fun hzero ↦ hE.hausdorffMeasure_ne_zero ?_
    have hEz : (μH[d].restrict E) E = 0 := le_antisymm
      ((measure_mono (hE_eq ▸ Set.singleton_subset_iff.mpr hxU)).trans_eq hzero) bot_le
    rwa [Measure.restrict_apply_self] at hEz
  · obtain ⟨r₀, hr₀_pos, hr₀_diam⟩ := exists_pos_real_le_ediam (pos_iff_ne_zero.mpr hdiam)
    set r' : ℝ := min r r₀
    have hr'_pos : 0 < r' := lt_min hr_pos hr₀_pos
    have hC := hE.pos_constant
    refine (ENNReal.ofReal_pos.mpr (by positivity : 0 < C⁻¹ * r' ^ d)).trans_le ?_
    calc ENNReal.ofReal (C⁻¹ * r' ^ d) ≤ μH[d] (E ∩ Metric.ball x r') :=
          hE.lower_bound hxE hr'_pos ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hr₀_diam)
      _ = (μH[d].restrict E) (Metric.ball x r') := by
          rw [Measure.restrict_apply measurableSet_ball, Set.inter_comm]
      _ ≤ (μH[d].restrict E) U :=
          measure_mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hrU)

/-- Every `(d, C)`-Ahlfors–David regular subset `E ⊆ ℝ^m` induces a `(d, C)`-Ahlfors–David
regular Radon measure `μH[d].restrict E`. -/
theorem IsADRegularSetWith.isADRegularMeasureWith {d : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E) :
    IsADRegularMeasureWith d C (μH[d].restrict E) := by
  have hsupp : (μH[d].restrict E).support = E := hE.support_restrict_hausdorffMeasure_eq
  refine ⟨hE.isFiniteMeasureOnCompacts_restrict, hE.pos_constant,
    by simpa [hsupp] using hE.nonempty,
    by rw [hsupp, Measure.restrict_apply_self]; exact hE.hausdorffMeasure_ne_zero, ?_, ?_⟩
  · intro hd x _
    have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin m)) (Nat.cast_pos.mpr hd)
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton x)) bot_le
  · intro x hx r hr hr_diam
    rw [hsupp] at hx hr_diam; rw [Measure.restrict_apply measurableSet_ball, Set.inter_comm]
    exact ⟨hE.lower_bound hx hr hr_diam, hE.upper_bound hx hr hr_diam⟩

/-- Every `d`-Ahlfors–David regular subset `E ⊆ ℝ^m` induces a `d`-Ahlfors–David regular Radon
measure `μH[d].restrict E`. -/
theorem IsADRegularSet.isADRegularMeasure {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSet d E) :
    IsADRegularMeasure d (μH[d].restrict E) := let ⟨C, h⟩ := hE; ⟨C, h.isADRegularMeasureWith⟩

/-- Quantitative uniform $d$-rectifiability for a Radon measure $\mu$ on $\mathbb{R}^m$ with
parameters $(C, \theta, M)$. -/
def IsUniformlyRectifiableMeasureWith (d : ℕ) (C θ : ℝ) (M : ℝ≥0)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsADRegularMeasureWith d C μ ∧ 0 < θ ∧ 0 < (M : ℝ) ∧ ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal r ≤ Metric.ediam μ.support → ∃ g : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin m), LipschitzOnWith M g (Metric.ball 0 r) ∧
        ENNReal.ofReal (θ * r ^ d) ≤ μ (Metric.ball x r ∩ g '' Metric.ball 0 r)

/-- Definitional expansion of `MeasureTheory.IsUniformlyRectifiableMeasureWith`. -/
theorem isUniformlyRectifiableMeasureWith_def (d : ℕ) (C θ : ℝ) (M : ℝ≥0)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) : IsUniformlyRectifiableMeasureWith d C θ M μ =
      (IsADRegularMeasureWith d C μ ∧ 0 < θ ∧ 0 < (M : ℝ) ∧ ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r →
        ENNReal.ofReal r ≤ Metric.ediam μ.support → ∃ g : EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin m), LipschitzOnWith M g (Metric.ball 0 r) ∧
            ENNReal.ofReal (θ * r ^ d) ≤ μ (Metric.ball x r ∩ g '' Metric.ball 0 r)) := rfl

/-- Logical characterization of `MeasureTheory.IsUniformlyRectifiableMeasureWith`. -/
theorem isUniformlyRectifiableMeasureWith_iff {d : ℕ} {C θ : ℝ} {M : ℝ≥0}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} : IsUniformlyRectifiableMeasureWith d C θ M μ ↔
      IsADRegularMeasureWith d C μ ∧ 0 < θ ∧ 0 < (M : ℝ) ∧ ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r →
        ENNReal.ofReal r ≤ Metric.ediam μ.support → ∃ g : EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin m), LipschitzOnWith M g (Metric.ball 0 r) ∧
            ENNReal.ofReal (θ * r ^ d) ≤ μ (Metric.ball x r ∩ g '' Metric.ball 0 r) := Iff.rfl

/-- Underlying Ahlfors–David regularity of a uniformly rectifiable measure. -/
theorem IsUniformlyRectifiableMeasureWith.isADRegularMeasureWith {d : ℕ} {C θ : ℝ} {M : ℝ≥0}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsUniformlyRectifiableMeasureWith d C θ M μ) :
    IsADRegularMeasureWith d C μ := hμ.1

/-- Strict positivity of the big-piece density parameter `θ`. -/
theorem IsUniformlyRectifiableMeasureWith.theta_pos {d : ℕ} {C θ : ℝ} {M : ℝ≥0}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsUniformlyRectifiableMeasureWith d C θ M μ) :
    0 < θ := hμ.2.1

/-- Strict positivity of the Lipschitz constant `M`. -/
theorem IsUniformlyRectifiableMeasureWith.lip_pos {d : ℕ} {C θ : ℝ} {M : ℝ≥0}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsUniformlyRectifiableMeasureWith d C θ M μ) :
    0 < (M : ℝ) := hμ.2.2.1

/-- Existence of a uniform big-piece Lipschitz image on every ball centered in `μ.support`. -/
theorem IsUniformlyRectifiableMeasureWith.exists_lipschitz_piece {d : ℕ} {C θ : ℝ} {M : ℝ≥0}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsUniformlyRectifiableMeasureWith d C θ M μ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r)
    (hr_diam : ENNReal.ofReal r ≤ Metric.ediam μ.support) :
    ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m),
      LipschitzOnWith M g (Metric.ball 0 r) ∧
      ENNReal.ofReal (θ * r ^ d) ≤ μ (Metric.ball x r ∩ g '' Metric.ball 0 r) :=
  hμ.2.2.2 x hx r hr hr_diam

/-- Parameter monotonicity for `MeasureTheory.IsUniformlyRectifiableMeasureWith`. -/
theorem IsUniformlyRectifiableMeasureWith.mono {d : ℕ} {C C' θ θ' : ℝ} {M M' : ℝ≥0}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsUniformlyRectifiableMeasureWith d C θ M μ)
    (hC : C ≤ C') (hθ_pos : 0 < θ') (hθ : θ' ≤ θ) (hM : M ≤ M') :
    IsUniformlyRectifiableMeasureWith d C' θ' M' μ :=
  ⟨hμ.isADRegularMeasureWith.mono hC, hθ_pos, lt_of_lt_of_le hμ.lip_pos hM, fun _ hx _ hr hd ↦
    let ⟨g, hg, hp⟩ := hμ.exists_lipschitz_piece hx hr hd
    ⟨g, hg.weaken hM, (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hθ (pow_nonneg hr.le d))).trans hp⟩⟩

/-- Existential uniform $d$-rectifiability for a Radon measure $\mu$ on $\mathbb{R}^m$. -/
def IsUniformlyRectifiableMeasure (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ C θ M, IsUniformlyRectifiableMeasureWith d C θ M μ

/-- Logical characterization of `MeasureTheory.IsUniformlyRectifiableMeasure`. -/
theorem isUniformlyRectifiableMeasure_iff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))} :
    IsUniformlyRectifiableMeasure d μ ↔ ∃ C θ M, IsUniformlyRectifiableMeasureWith d C θ M μ :=
  Iff.rfl

/-- Forget the explicit constants of `MeasureTheory.IsUniformlyRectifiableMeasureWith`. -/
theorem IsUniformlyRectifiableMeasureWith.isUniformlyRectifiableMeasure {d : ℕ} {C θ : ℝ}
    {M : ℝ≥0} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (hμ : IsUniformlyRectifiableMeasureWith d C θ M μ) :
    IsUniformlyRectifiableMeasure d μ := ⟨C, θ, M, hμ⟩

/-- Every uniformly $d$-rectifiable measure is $d$-Ahlfors–David regular. -/
theorem IsUniformlyRectifiableMeasure.isADRegularMeasure {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsUniformlyRectifiableMeasure d μ) :
    IsADRegularMeasure d μ := let ⟨C, _, _, h⟩ := hμ; ⟨C, h.isADRegularMeasureWith⟩

/-- Every `(d, C, θ, M)`-uniformly rectifiable set `E ⊆ ℝ^m` induces a `(d, C, θ, M)`-uniformly
rectifiable Radon measure `μH[d].restrict E`. -/
theorem IsUniformlyRectifiableSetWith.isUniformlyRectifiableMeasureWith {d : ℕ} {C θ : ℝ}
    {M : ℝ≥0} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hE : IsUniformlyRectifiableSetWith d C θ M E) :
    IsUniformlyRectifiableMeasureWith d C θ M (μH[d].restrict E) := by
  have hsupp : (μH[d].restrict E).support = E :=
    hE.isADRegularSetWith.support_restrict_hausdorffMeasure_eq
  refine ⟨hE.isADRegularSetWith.isADRegularMeasureWith, hE.theta_pos, hE.lip_pos,
    fun x hx r hr hr_diam ↦ ?_⟩
  rw [hsupp] at hx hr_diam
  obtain ⟨g, hg, hpiece⟩ := hE.exists_lipschitz_piece hx hr hr_diam
  exact ⟨g, hg, hpiece.trans_eq (by rw [Measure.restrict_apply'
    hE.isADRegularSetWith.isClosed.measurableSet,
    Set.inter_comm (Metric.ball x r ∩ g '' Metric.ball 0 r) E, ← Set.inter_assoc])⟩

/-- Every uniformly $d$-rectifiable set `E ⊆ ℝ^m` induces a uniformly $d$-rectifiable Radon
measure `μH[d].restrict E`. -/
theorem IsUniformlyRectifiableSet.isUniformlyRectifiableMeasure {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsUniformlyRectifiableSet d E) :
    IsUniformlyRectifiableMeasure d (μH[d].restrict E) :=
  let ⟨C, θ, M, h⟩ := hE; ⟨C, θ, M, h.isUniformlyRectifiableMeasureWith⟩

end ADRegularMeasure

/-! ### 2. Truncated $n$-Riesz Transform and $L^2(\mu)$-Boundedness -/

section TruncatedRieszTransform

variable {m : ℕ}

/-- $\varepsilon$-truncated $n$-dimensional vector Riesz transform of $f$ with respect to $\mu$. -/
noncomputable def truncatedRieszTransform (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    (ε : ℝ) (f : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := ∫ y in {y | ε < dist x y}, (f y) • rieszLayerKernel n (x - y) ∂μ

/-- Definitional expansion of `MeasureTheory.truncatedRieszTransform`. -/
theorem truncatedRieszTransform_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    (ε : ℝ) (f : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    truncatedRieszTransform n μ ε f x =
      ∫ y in {y | ε < dist x y}, (f y) • rieszLayerKernel n (x - y) ∂μ := rfl

/-- Definitional evaluation formula for `MeasureTheory.truncatedRieszTransform`. -/
@[simp, grind =]
theorem truncatedRieszTransform_apply (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    (ε : ℝ) (f : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    truncatedRieszTransform n μ ε f x =
      ∫ y in {y | ε < dist x y}, (f y) • rieszLayerKernel n (x - y) ∂μ := rfl

/-- $j$-th coordinate of the $\varepsilon$-truncated $n$-dimensional Riesz transform of $f$ with
respect to $\mu$. -/
noncomputable def truncatedRieszCoord (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (j : Fin m) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y in {y | ε < dist x y}, f y * rieszCoordKernel n j (x - y) ∂μ

/-- Definitional expansion of `MeasureTheory.truncatedRieszCoord`. -/
theorem truncatedRieszCoord_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (j : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    truncatedRieszCoord n μ ε f j x =
      ∫ y in {y | ε < dist x y}, f y * rieszCoordKernel n j (x - y) ∂μ := rfl

/-- Definitional evaluation formula for `MeasureTheory.truncatedRieszCoord`. -/
@[simp, grind =]
theorem truncatedRieszCoord_apply (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (j : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    truncatedRieszCoord n μ ε f j x =
      ∫ y in {y | ε < dist x y}, f y * rieszCoordKernel n j (x - y) ∂μ := rfl

/-- The truncated Riesz transform of the zero function vanishes identically. -/
@[simp high]
theorem truncatedRieszTransform_zero (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin m)) : truncatedRieszTransform n μ ε 0 x = 0 := by simp

/-- The coordinate truncated Riesz transform of the zero function vanishes identically. -/
@[simp high]
theorem truncatedRieszCoord_zero (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) (ε : ℝ)
    (j : Fin m) (x : EuclideanSpace ℝ (Fin m)) : truncatedRieszCoord n μ ε 0 j x = 0 := by simp

/-- Additivity of `MeasureTheory.truncatedRieszTransform` under integrability on
`{y | ε < dist x y}`. -/
theorem truncatedRieszTransform_add {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    {ε : ℝ} {f g : EuclideanSpace ℝ (Fin m) → ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hf : IntegrableOn (fun y ↦ f y • rieszLayerKernel n (x - y)) {y | ε < dist x y} μ)
    (hg : IntegrableOn (fun y ↦ g y • rieszLayerKernel n (x - y)) {y | ε < dist x y} μ) :
    truncatedRieszTransform n μ ε (f + g) x =
      truncatedRieszTransform n μ ε f x + truncatedRieszTransform n μ ε g x := by
  simp only [truncatedRieszTransform_apply, Pi.add_apply, add_smul]; exact integral_add hf hg

/-- Subtractivity of `MeasureTheory.truncatedRieszTransform` under integrability on
`{y | ε < dist x y}`. -/
theorem truncatedRieszTransform_sub {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    {ε : ℝ} {f g : EuclideanSpace ℝ (Fin m) → ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hf : IntegrableOn (fun y ↦ f y • rieszLayerKernel n (x - y)) {y | ε < dist x y} μ)
    (hg : IntegrableOn (fun y ↦ g y • rieszLayerKernel n (x - y)) {y | ε < dist x y} μ) :
    truncatedRieszTransform n μ ε (f - g) x =
      truncatedRieszTransform n μ ε f x - truncatedRieszTransform n μ ε g x := by
  simp only [truncatedRieszTransform_apply, Pi.sub_apply, sub_smul]; exact integral_sub hf hg

/-- Scalar homogeneity of `MeasureTheory.truncatedRieszTransform`. -/
theorem truncatedRieszTransform_smul (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    (ε c : ℝ) (f : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    truncatedRieszTransform n μ ε (c • f) x = c • truncatedRieszTransform n μ ε f x := by
  simp only [truncatedRieszTransform_apply, Pi.smul_apply, smul_eq_mul, mul_smul]; exact
    integral_smul c _

/-- Additivity of `MeasureTheory.truncatedRieszCoord` under integrability on
`{y | ε < dist x y}`. -/
theorem truncatedRieszCoord_add {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    {ε : ℝ} {f g : EuclideanSpace ℝ (Fin m) → ℝ} {j : Fin m} {x : EuclideanSpace ℝ (Fin m)}
    (hf : IntegrableOn (fun y ↦ f y * rieszCoordKernel n j (x - y)) {y | ε < dist x y} μ)
    (hg : IntegrableOn (fun y ↦ g y * rieszCoordKernel n j (x - y)) {y | ε < dist x y} μ) :
    truncatedRieszCoord n μ ε (f + g) j x =
      truncatedRieszCoord n μ ε f j x + truncatedRieszCoord n μ ε g j x := by
  simp only [truncatedRieszCoord_apply, Pi.add_apply, add_mul]; exact integral_add hf hg

/-- Subtractivity of `MeasureTheory.truncatedRieszCoord` under integrability on
`{y | ε < dist x y}`. -/
theorem truncatedRieszCoord_sub {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    {ε : ℝ} {f g : EuclideanSpace ℝ (Fin m) → ℝ} {j : Fin m} {x : EuclideanSpace ℝ (Fin m)}
    (hf : IntegrableOn (fun y ↦ f y * rieszCoordKernel n j (x - y)) {y | ε < dist x y} μ)
    (hg : IntegrableOn (fun y ↦ g y * rieszCoordKernel n j (x - y)) {y | ε < dist x y} μ) :
    truncatedRieszCoord n μ ε (f - g) j x =
      truncatedRieszCoord n μ ε f j x - truncatedRieszCoord n μ ε g j x := by
  simp only [truncatedRieszCoord_apply, Pi.sub_apply, sub_mul]; exact integral_sub hf hg

/-- Scalar homogeneity of `MeasureTheory.truncatedRieszCoord`. -/
theorem truncatedRieszCoord_smul (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    (ε c : ℝ) (f : EuclideanSpace ℝ (Fin m) → ℝ) (j : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    truncatedRieszCoord n μ ε (c • f) j x = c * truncatedRieszCoord n μ ε f j x := by
  simp only [truncatedRieszCoord_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]; exact
    integral_const_mul c _

/-- Coordinate evaluation of `MeasureTheory.truncatedRieszTransform` in terms of
`MeasureTheory.truncatedRieszCoord` under integrability on `{y | ε < dist x y}`. -/
theorem truncatedRieszTransform_coord {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    {ε : ℝ} {f : EuclideanSpace ℝ (Fin m) → ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hint : IntegrableOn (fun y ↦ f y • rieszLayerKernel n (x - y)) {y | ε < dist x y} μ)
    (j : Fin m) : (truncatedRieszTransform n μ ε f x) j = truncatedRieszCoord n μ ε f j x := by
  change (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
      (∫ y in {y | ε < dist x y}, f y • rieszLayerKernel n (x - y) ∂μ) = _
  rw [← (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integral_comp_comm hint]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    simp [rieszLayerKernel_coord, rieszCoordKernel_apply, mul_comm])

/-- Pointwise norm majorant for the truncated $n$-Riesz transform for any $\varepsilon \ge 0$. -/
theorem norm_truncatedRieszTransform_le {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    {ε : ℝ} (_ : 0 ≤ ε) (f : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖truncatedRieszTransform n μ ε f x‖ ≤
      ∫ y in {y | ε < dist x y}, |f y| * ‖x - y‖ ^ (-(n : ℝ)) ∂μ := by
  let S : Set (EuclideanSpace ℝ (Fin m)) := {y | ε < dist x y}
  by_cases hint : IntegrableOn (fun y ↦ f y • rieszLayerKernel n (x - y)) S μ
  · refine (norm_integral_le_integral_norm _).trans (le_of_eq (setIntegral_congr_fun
      (measurableSet_lt measurable_const (continuous_const.dist continuous_id).measurable)
      fun y hy ↦ ?_))
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have : dist x y = 0 := by rw [h, dist_self]
      linarith [Set.mem_ofPred_eq.mp hy]
    rw [norm_smul, Real.norm_eq_abs, norm_rieszLayerKernel_of_ne_zero hxy]
  · rw [truncatedRieszTransform_apply, integral_undef hint, norm_zero]
    exact integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Quantitative $L^2(\mu)$-boundedness of the truncated $n$-dimensional Riesz transform with
constant $C_R \ge 0$. -/
def HasL2BoundedRieszTransformWith (n : ℕ) (C_R : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) : Prop := 0 ≤ C_R ∧
  ∀ ε : ℝ, 0 < ε → ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, MemLp f 2 μ →
    MemLp (truncatedRieszTransform n μ ε f) 2 μ ∧
      eLpNorm (truncatedRieszTransform n μ ε f) 2 μ ≤ ENNReal.ofReal C_R * eLpNorm f 2 μ

/-- Definitional expansion of `MeasureTheory.HasL2BoundedRieszTransformWith`. -/
theorem hasL2BoundedRieszTransformWith_def (n : ℕ) (C_R : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) :
    HasL2BoundedRieszTransformWith n C_R μ = (0 ≤ C_R ∧ ∀ ε : ℝ, 0 < ε →
      ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, MemLp f 2 μ →
        MemLp (truncatedRieszTransform n μ ε f) 2 μ ∧
          eLpNorm (truncatedRieszTransform n μ ε f) 2 μ ≤ ENNReal.ofReal C_R * eLpNorm f 2 μ) := rfl

/-- Logical characterization of `MeasureTheory.HasL2BoundedRieszTransformWith`. -/
theorem hasL2BoundedRieszTransformWith_iff {n : ℕ} {C_R : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} :
    HasL2BoundedRieszTransformWith n C_R μ ↔ 0 ≤ C_R ∧ ∀ ε : ℝ, 0 < ε →
      ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, MemLp f 2 μ →
        MemLp (truncatedRieszTransform n μ ε f) 2 μ ∧
          eLpNorm (truncatedRieszTransform n μ ε f) 2 μ ≤ ENNReal.ofReal C_R * eLpNorm f 2 μ :=
  Iff.rfl

/-- Nonnegativity of the $L^2(\mu)$ operator bound constant $C_R$. -/
theorem HasL2BoundedRieszTransformWith.nonneg_constant {n : ℕ} {C_R : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (h : HasL2BoundedRieszTransformWith n C_R μ) :
    0 ≤ C_R := h.1

/-- Membership in $L^2(\mu)$ of the truncated Riesz transform $T_{\mu, \varepsilon}^n f$. -/
theorem HasL2BoundedRieszTransformWith.memLp {n : ℕ} {C_R : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (h : HasL2BoundedRieszTransformWith n C_R μ)
    {ε : ℝ} (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : MemLp f 2 μ) :
    MemLp (truncatedRieszTransform n μ ε f) 2 μ := (h.2 ε hε f hf).1

/-- `eLpNorm` bound for the truncated Riesz transform $T_{\mu, \varepsilon}^n f$. -/
theorem HasL2BoundedRieszTransformWith.eLpNorm_le {n : ℕ} {C_R : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (h : HasL2BoundedRieszTransformWith n C_R μ)
    {ε : ℝ} (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm (truncatedRieszTransform n μ ε f) 2 μ ≤ ENNReal.ofReal C_R * eLpNorm f 2 μ :=
  (h.2 ε hε f hf).2

/-- Monotonicity of `MeasureTheory.HasL2BoundedRieszTransformWith` in the constant $C_R$. -/
theorem HasL2BoundedRieszTransformWith.mono {n : ℕ} {C₁ C₂ : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (h : HasL2BoundedRieszTransformWith n C₁ μ)
    (hC : C₁ ≤ C₂) : HasL2BoundedRieszTransformWith n C₂ μ := by
  refine ⟨h.nonneg_constant.trans hC, fun ε hε f hf ↦ ⟨h.memLp hε hf, ?_⟩⟩
  calc eLpNorm (truncatedRieszTransform n μ ε f) 2 μ
      ≤ ENNReal.ofReal C₁ * eLpNorm f 2 μ := h.eLpNorm_le hε hf
    _ ≤ ENNReal.ofReal C₂ * eLpNorm f 2 μ := by gcongr

private lemma eLpNorm_two_rpow_two_eq_ofReal_integral {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {g : α → E} (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ) ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hg_int : Integrable (fun x ↦ ‖g x‖ ^ 2) μ := by
    simpa [Real.rpow_two] using
      memLp_one_iff_integrable.mp (hg.norm_rpow (by norm_num) (by norm_num))
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact lintegral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [← ofReal_norm (g x), ENNReal.rpow_two]
    exact (ENNReal.ofReal_pow (norm_nonneg (g x)) 2).symm)

/-- Integral $L^2(\mu)$ norm-squared inequality for a bounded truncated $n$-Riesz transform:
$\int \lVert T_{\mu, \varepsilon}^n f(x) \rVert^2 \, d\mu(x) \le C_R^2 \int f(x)^2 \, d\mu(x)$. -/
theorem HasL2BoundedRieszTransformWith.integral_norm_sq_le {n : ℕ} {C_R : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (h : HasL2BoundedRieszTransformWith n C_R μ)
    {ε : ℝ} (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, ‖truncatedRieszTransform n μ ε f x‖ ^ 2 ∂μ ≤ C_R ^ 2 * ∫ x, f x ^ 2 ∂μ := by
  have hpow : (eLpNorm (truncatedRieszTransform n μ ε f) 2 μ) ^ (2 : ℝ) ≤
      (ENNReal.ofReal C_R * eLpNorm f 2 μ) ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow (h.eLpNorm_le hε hf) (by norm_num)
  rw [eLpNorm_two_rpow_two_eq_ofReal_integral (h.memLp hε hf),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), eLpNorm_two_rpow_two_eq_ofReal_integral hf,
    ENNReal.rpow_two, ← ENNReal.ofReal_pow h.nonneg_constant 2,
    ← ENNReal.ofReal_mul (sq_nonneg C_R)] at hpow
  simp only [Real.norm_eq_abs, sq_abs] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (sq_nonneg C_R) (integral_nonneg fun _ ↦ sq_nonneg _))).mp hpow

/-- The zero measure has $L^2$-bounded truncated $n$-Riesz transform with constant $0$. -/
theorem hasL2BoundedRieszTransformWith_zero (n : ℕ) : HasL2BoundedRieszTransformWith n 0
    (0 : Measure (EuclideanSpace ℝ (Fin m))) := ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- Qualitative $L^2(\mu)$-boundedness of the truncated $n$-dimensional Riesz transform. -/
def HasL2BoundedRieszTransform (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ C_R : ℝ, HasL2BoundedRieszTransformWith n C_R μ

/-- Logical characterization of `MeasureTheory.HasL2BoundedRieszTransform`. -/
theorem hasL2BoundedRieszTransform_iff {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))} :
    HasL2BoundedRieszTransform n μ ↔ ∃ C_R : ℝ, HasL2BoundedRieszTransformWith n C_R μ := Iff.rfl

/-- Forget the explicit operator norm constant of `MeasureTheory.HasL2BoundedRieszTransformWith`. -/
theorem HasL2BoundedRieszTransformWith.hasL2BoundedRieszTransform {n : ℕ} {C_R : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (h : HasL2BoundedRieszTransformWith n C_R μ) :
    HasL2BoundedRieszTransform n μ := ⟨C_R, h⟩

/-- The zero measure has $L^2$-bounded truncated $n$-Riesz transform. -/
theorem hasL2BoundedRieszTransform_zero (n : ℕ) : HasL2BoundedRieszTransform n
    (0 : Measure (EuclideanSpace ℝ (Fin m))) := ⟨0, hasL2BoundedRieszTransformWith_zero n⟩

end TruncatedRieszTransform

/-! ### 3. Affine $n$-Planes, Bilateral Plane-Family Approximation, BAUP, BAUPP, and BWGL -/

section PlaneApproximation

variable {m : ℕ}

/-- Union $\bigcup_{L \in \mathcal{I}} L \subseteq \mathbb{R}^m$ of a family $\mathcal{I}$ of
affine subspaces of $\mathbb{R}^m$. -/
noncomputable def planeFamilyUnion (I : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))) :
    Set (EuclideanSpace ℝ (Fin m)) := ⋃ L ∈ I, (L : Set (EuclideanSpace ℝ (Fin m)))

/-- Definitional expansion of `MeasureTheory.planeFamilyUnion`. -/
theorem planeFamilyUnion_def (I : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))) :
    planeFamilyUnion I = ⋃ L ∈ I, (L : Set (EuclideanSpace ℝ (Fin m))) := rfl

/-- Membership characterization for `MeasureTheory.planeFamilyUnion`. -/
@[simp, grind =]
theorem mem_planeFamilyUnion_iff {I : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))}
    {x : EuclideanSpace ℝ (Fin m)} : x ∈ planeFamilyUnion I ↔ ∃ L ∈ I, x ∈ L := by
  simp [planeFamilyUnion]

/-- Union of a singleton family of affine subspaces. -/
@[simp]
theorem planeFamilyUnion_singleton (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin m))) :
    planeFamilyUnion {L} = (L : Set (EuclideanSpace ℝ (Fin m))) := by ext x; simp

/-- Union of an empty family of affine subspaces. -/
@[simp]
theorem planeFamilyUnion_empty :
    planeFamilyUnion (∅ : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))) = ∅ := by ext x; simp

/-- Monotonicity of `MeasureTheory.planeFamilyUnion` under inclusion of plane families. -/
theorem planeFamilyUnion_mono {I₁ I₂ : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))}
    (h : I₁ ⊆ I₂) : planeFamilyUnion I₁ ⊆ planeFamilyUnion I₂ :=
  Set.biUnion_subset_biUnion_left h

/-- Scale-normalized bilateral $L^\infty$ approximation error between $E \subseteq \mathbb{R}^m$
and $H \subseteq \mathbb{R}^m$ on the open ball $B(x, r)$. -/
noncomputable def bilateralApproxError (E : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) (r : ℝ) (H : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  (⨆ y ∈ E ∩ Metric.ball x r, Metric.infDist y H / r) +
    (⨆ y ∈ H ∩ Metric.ball x r, Metric.infDist y E / r)

/-- Definitional expansion of `MeasureTheory.bilateralApproxError`. -/
theorem bilateralApproxError_def (E : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) (r : ℝ) (H : Set (EuclideanSpace ℝ (Fin m))) :
    bilateralApproxError E x r H =
      (⨆ y ∈ E ∩ Metric.ball x r, Metric.infDist y H / r) +
        (⨆ y ∈ H ∩ Metric.ball x r, Metric.infDist y E / r) := rfl

/-- Symmetry of `MeasureTheory.bilateralApproxError` in its two set arguments. -/
theorem bilateralApproxError_symm (E : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) (r : ℝ) (H : Set (EuclideanSpace ℝ (Fin m))) :
    bilateralApproxError E x r H = bilateralApproxError H x r E := add_comm _ _

/-- Nonnegativity of `MeasureTheory.bilateralApproxError` for `0 ≤ r`. -/
theorem bilateralApproxError_nonneg (E : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 ≤ r) (H : Set (EuclideanSpace ℝ (Fin m))) :
    0 ≤ bilateralApproxError E x r H :=
  add_nonneg
    (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ div_nonneg Metric.infDist_nonneg hr)
    (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ div_nonneg Metric.infDist_nonneg hr)

private lemma iSup_mem_image_eq {α β : Type*} {f : α → β} (hf : Function.Bijective f)
    (S : Set α) (g : β → ℝ) : (⨆ z ∈ f '' S, g z) = ⨆ y ∈ S, g (f y) := by
  rw [← (Equiv.ofBijective f hf).iSup_comp]
  refine iSup_congr fun y ↦ ?_
  change (⨆ (_ : f y ∈ f '' S), g (f y)) = ⨆ (_ : y ∈ S), g (f y)
  have heq : (f y ∈ f '' S) = (y ∈ S) := propext hf.injective.mem_set_image
  rw [heq]

private lemma affineIsometryEquiv_image_ball
    (F : EuclideanSpace ℝ (Fin m) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) (r : ℝ) : F '' Metric.ball x r = Metric.ball (F x) r := by
  ext z; simp only [Set.mem_image, Metric.mem_ball]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa [F.dist_map] using hy,
    fun hz ↦ ⟨F.symm z, by simpa [← F.dist_map (F.symm z) x] using hz, F.apply_symm_apply z⟩⟩

private noncomputable def affineIsometryOfLinearAdd
    (Φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m) :=
  Φ.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin m)) b)

private lemma affineIsometryOfLinearAdd_apply
    (Φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b y : EuclideanSpace ℝ (Fin m)) : affineIsometryOfLinearAdd Φ b y = Φ y + b := by
  simp [affineIsometryOfLinearAdd, add_comm]

/-- Invariance of `MeasureTheory.bilateralApproxError` under affine isometries of `ℝ^m`. -/
theorem bilateralApproxError_affineIsometryEquiv
    (F : EuclideanSpace ℝ (Fin m) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m))
    (E : Set (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (H : Set (EuclideanSpace ℝ (Fin m))) :
    bilateralApproxError (F '' E) (F x) r (F '' H) = bilateralApproxError E x r H := by
  simp only [bilateralApproxError_def, ← affineIsometryEquiv_image_ball F x r,
    ← Set.image_inter F.injective]
  rw [iSup_mem_image_eq F.bijective (E ∩ Metric.ball x r),
    iSup_mem_image_eq F.bijective (H ∩ Metric.ball x r)]
  congr 1 <;> refine iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_ <;>
    rw [Metric.infDist_image F.isometry]

/-- Invariance of `MeasureTheory.bilateralApproxError` under linear isometries composed with
translations on `ℝ^m`. -/
theorem bilateralApproxError_linearIsometryEquiv_add
    (Φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (E : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) (r : ℝ) (H : Set (EuclideanSpace ℝ (Fin m))) :
    bilateralApproxError ((fun y ↦ Φ y + b) '' E) (Φ x + b) r ((fun y ↦ Φ y + b) '' H) =
      bilateralApproxError E x r H := by
  simpa only [← affineIsometryOfLinearAdd_apply Φ b] using
    bilateralApproxError_affineIsometryEquiv (affineIsometryOfLinearAdd Φ b) E x r H

/-- Bilateral $\varepsilon$-approximation of $E \subseteq \mathbb{R}^m$ on $B(x, r)$ by a nonempty
family $\mathcal{I}$ of nonempty affine $n$-planes meeting $B(x, r)$. -/
def IsBilateralPlaneFamilyApprox (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) (r ε : ℝ)
    (I : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))) : Prop :=
  I.Nonempty ∧ (∀ L ∈ I, (L : Set (EuclideanSpace ℝ (Fin m))).Nonempty ∧
    Module.finrank ℝ L.direction = n) ∧ (planeFamilyUnion I ∩ Metric.ball x r).Nonempty ∧
    bilateralApproxError E x r (planeFamilyUnion I) ≤ ε

/-- Definitional expansion of `MeasureTheory.IsBilateralPlaneFamilyApprox`. -/
theorem isBilateralPlaneFamilyApprox_def (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) (r ε : ℝ)
    (I : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))) :
    IsBilateralPlaneFamilyApprox n E x r ε I = (I.Nonempty ∧
      (∀ L ∈ I, (L : Set (EuclideanSpace ℝ (Fin m))).Nonempty ∧
        Module.finrank ℝ L.direction = n) ∧
      (planeFamilyUnion I ∩ Metric.ball x r).Nonempty ∧
      bilateralApproxError E x r (planeFamilyUnion I) ≤ ε) := rfl

/-- Logical characterization of `MeasureTheory.IsBilateralPlaneFamilyApprox`. -/
@[simp, grind =]
theorem isBilateralPlaneFamilyApprox_iff {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε : ℝ}
    {I : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))} :
    IsBilateralPlaneFamilyApprox n E x r ε I ↔ I.Nonempty ∧
      (∀ L ∈ I, (L : Set (EuclideanSpace ℝ (Fin m))).Nonempty ∧
        Module.finrank ℝ L.direction = n) ∧
      (planeFamilyUnion I ∩ Metric.ball x r).Nonempty ∧
      bilateralApproxError E x r (planeFamilyUnion I) ≤ ε := Iff.rfl

/-- Tolerance monotonicity for `MeasureTheory.IsBilateralPlaneFamilyApprox`. -/
theorem IsBilateralPlaneFamilyApprox.mono {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε₁ ε₂ : ℝ}
    {I : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))}
    (h : IsBilateralPlaneFamilyApprox n E x r ε₁ I) (hε : ε₁ ≤ ε₂) :
    IsBilateralPlaneFamilyApprox n E x r ε₂ I := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hε⟩

/-- Image of a family of affine subspaces under an affine isometry equivalence of `ℝ^m`. -/
noncomputable def mapAffineSubspaceFamily
    (F : EuclideanSpace ℝ (Fin m) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m))
    (I : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))) :
    Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin m))) :=
  (fun L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)) ↦ L.map F.toAffineMap) '' I

private lemma planeFamilyUnion_mapAffineSubspaceFamily
    (F : EuclideanSpace ℝ (Fin m) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m))
    (I : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))) :
    planeFamilyUnion (mapAffineSubspaceFamily F I) = F '' planeFamilyUnion I := by
  ext z; simp only [mem_planeFamilyUnion_iff, mapAffineSubspaceFamily, Set.mem_image]
  exact ⟨by rintro ⟨_, ⟨L, hL, rfl⟩, y, hyL, rfl⟩; exact ⟨y, ⟨L, hL, hyL⟩, rfl⟩,
    by rintro ⟨y, ⟨L, hL, hyL⟩, rfl⟩; exact ⟨L.map F.toAffineMap, ⟨L, hL, rfl⟩, y, hyL, rfl⟩⟩

/-- Transport of `MeasureTheory.IsBilateralPlaneFamilyApprox` under an affine isometry
equivalence of `ℝ^m`. -/
theorem IsBilateralPlaneFamilyApprox.affineIsometryEquiv
    (F : EuclideanSpace ℝ (Fin m) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m))
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)} {r ε : ℝ}
    {I : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))}
    (h : IsBilateralPlaneFamilyApprox n E x r ε I) :
    IsBilateralPlaneFamilyApprox n (F '' E) (F x) r ε (mapAffineSubspaceFamily F I) := by
  rcases h with ⟨hIne, hIdim, hIball, herr⟩
  refine ⟨hIne.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨L, hL, rfl⟩
    obtain ⟨hLne, hLdim⟩ := hIdim L hL
    refine ⟨by rw [AffineSubspace.coe_map]; exact hLne.image _, ?_⟩
    rw [AffineSubspace.map_direction]
    exact (LinearEquiv.finrank_map_eq F.toAffineEquiv.linear L.direction).trans hLdim
  · rw [planeFamilyUnion_mapAffineSubspaceFamily, ← affineIsometryEquiv_image_ball F x r,
      ← Set.image_inter F.injective]
    exact hIball.image _
  · rw [planeFamilyUnion_mapAffineSubspaceFamily, bilateralApproxError_affineIsometryEquiv]
    exact herr

/-- Bilateral Approximation by Unions of Planes ($\mathrm{BAUP}$) at $(x, r)$ with tolerance
$\varepsilon$ and dimension $n$. -/
def IsBAUPAt (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) (r ε : ℝ) : Prop :=
  ∃ I, IsBilateralPlaneFamilyApprox n E x r ε I

/-- Definitional expansion of `MeasureTheory.IsBAUPAt`. -/
theorem isBAUPAt_def (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) (r ε : ℝ) :
    IsBAUPAt n E x r ε = ∃ I, IsBilateralPlaneFamilyApprox n E x r ε I := rfl

/-- Logical characterization of `MeasureTheory.IsBAUPAt`. -/
@[simp, grind =]
theorem isBAUPAt_iff {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε : ℝ} :
    IsBAUPAt n E x r ε ↔ ∃ I, IsBilateralPlaneFamilyApprox n E x r ε I := Iff.rfl

/-- Tolerance monotonicity for `MeasureTheory.IsBAUPAt`. -/
theorem IsBAUPAt.mono {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε₁ ε₂ : ℝ}
    (h : IsBAUPAt n E x r ε₁) (hε : ε₁ ≤ ε₂) : IsBAUPAt n E x r ε₂ :=
  let ⟨I, hI⟩ := h; ⟨I, hI.mono hε⟩

/-- Invariance of `MeasureTheory.IsBAUPAt` under affine isometries of `ℝ^m`. -/
theorem IsBAUPAt.affineIsometryEquiv
    (F : EuclideanSpace ℝ (Fin m) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m))
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)} {r ε : ℝ}
    (h : IsBAUPAt n E x r ε) : IsBAUPAt n (F '' E) (F x) r ε :=
  let ⟨I, hI⟩ := h; ⟨mapAffineSubspaceFamily F I, hI.affineIsometryEquiv F⟩

/-- Invariance of `MeasureTheory.IsBAUPAt` under linear isometries composed with translations. -/
theorem IsBAUPAt.linearIsometryEquiv_add
    (Φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε : ℝ} (h : IsBAUPAt n E x r ε) :
    IsBAUPAt n ((fun y ↦ Φ y + b) '' E) (Φ x + b) r ε := by
  simpa only [← affineIsometryOfLinearAdd_apply Φ b] using
    h.affineIsometryEquiv (affineIsometryOfLinearAdd Φ b)

/-- Bilateral Approximation by Unions of Parallel Planes ($\mathrm{BAUPP}$) at $(x, r)$ with
tolerance $\varepsilon$ and dimension $n$. -/
def IsBAUPPAt (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) (r ε : ℝ) : Prop :=
  ∃ I, (∀ L₁ ∈ I, ∀ L₂ ∈ I, L₁.direction = L₂.direction) ∧ IsBilateralPlaneFamilyApprox n E x r ε I

/-- Definitional expansion of `MeasureTheory.IsBAUPPAt`. -/
theorem isBAUPPAt_def (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) (r ε : ℝ) :
    IsBAUPPAt n E x r ε = ∃ I, (∀ L₁ ∈ I, ∀ L₂ ∈ I, L₁.direction = L₂.direction) ∧
      IsBilateralPlaneFamilyApprox n E x r ε I := rfl

/-- Logical characterization of `MeasureTheory.IsBAUPPAt`. -/
@[simp, grind =]
theorem isBAUPPAt_iff {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε : ℝ} :
    IsBAUPPAt n E x r ε ↔ ∃ I, (∀ L₁ ∈ I, ∀ L₂ ∈ I, L₁.direction = L₂.direction) ∧
      IsBilateralPlaneFamilyApprox n E x r ε I := Iff.rfl

/-- Bilateral approximation by parallel planes implies bilateral approximation by arbitrary
planes. -/
theorem IsBAUPPAt.isBAUPAt {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε : ℝ} (h : IsBAUPPAt n E x r ε) :
    IsBAUPAt n E x r ε := let ⟨I, _, hI⟩ := h; ⟨I, hI⟩

/-- Tolerance monotonicity for `MeasureTheory.IsBAUPPAt`. -/
theorem IsBAUPPAt.mono {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε₁ ε₂ : ℝ}
    (h : IsBAUPPAt n E x r ε₁) (hε : ε₁ ≤ ε₂) : IsBAUPPAt n E x r ε₂ :=
  let ⟨I, hpar, hI⟩ := h; ⟨I, hpar, hI.mono hε⟩

/-- Invariance of `MeasureTheory.IsBAUPPAt` under affine isometries of `ℝ^m`. -/
theorem IsBAUPPAt.affineIsometryEquiv
    (F : EuclideanSpace ℝ (Fin m) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m))
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)} {r ε : ℝ}
    (h : IsBAUPPAt n E x r ε) : IsBAUPPAt n (F '' E) (F x) r ε := by
  obtain ⟨I, hpar, hI⟩ := h
  refine ⟨mapAffineSubspaceFamily F I, ?_, hI.affineIsometryEquiv F⟩
  rintro _ ⟨L₁, hL₁, rfl⟩ _ ⟨L₂, hL₂, rfl⟩
  rw [AffineSubspace.map_direction, AffineSubspace.map_direction, hpar L₁ hL₁ L₂ hL₂]

/-- Invariance of `MeasureTheory.IsBAUPPAt` under linear isometries composed with translations. -/
theorem IsBAUPPAt.linearIsometryEquiv_add
    (Φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε : ℝ} (h : IsBAUPPAt n E x r ε) :
    IsBAUPPAt n ((fun y ↦ Φ y + b) '' E) (Φ x + b) r ε := by
  simpa only [← affineIsometryOfLinearAdd_apply Φ b] using
    h.affineIsometryEquiv (affineIsometryOfLinearAdd Φ b)

/-- Bilateral Weak Geometric Lemma ($\mathrm{BWGL}$) single-plane approximation at $(x, r)$ with
tolerance $\varepsilon$ and dimension $n$. -/
def IsBWGLAt (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin m))
    (r ε : ℝ) : Prop := ∃ L, IsBilateralPlaneFamilyApprox n E x r ε {L}

/-- Definitional expansion of `MeasureTheory.IsBWGLAt`. -/
theorem isBWGLAt_def (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin m))
    (r ε : ℝ) : IsBWGLAt n E x r ε = ∃ L, IsBilateralPlaneFamilyApprox n E x r ε {L} := rfl

/-- Logical characterization of `MeasureTheory.IsBWGLAt`. -/
@[simp, grind =]
theorem isBWGLAt_iff {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)}
    {r ε : ℝ} : IsBWGLAt n E x r ε ↔ ∃ L, IsBilateralPlaneFamilyApprox n E x r ε {L} := Iff.rfl

/-- Single-plane approximation (`IsBWGLAt`) implies parallel-plane approximation (`IsBAUPPAt`). -/
theorem IsBWGLAt.isBAUPPAt {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε : ℝ} (h : IsBWGLAt n E x r ε) :
    IsBAUPPAt n E x r ε :=
  let ⟨L, hL⟩ := h
  ⟨{L}, fun _ h₁ _ h₂ ↦ by rw [Set.mem_singleton_iff.mp h₁, Set.mem_singleton_iff.mp h₂], hL⟩

/-- Single-plane approximation (`IsBWGLAt`) implies plane-family approximation (`IsBAUPAt`). -/
theorem IsBWGLAt.isBAUPAt {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε : ℝ} (h : IsBWGLAt n E x r ε) :
    IsBAUPAt n E x r ε := h.isBAUPPAt.isBAUPAt

/-- Tolerance monotonicity for `MeasureTheory.IsBWGLAt`. -/
theorem IsBWGLAt.mono {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε₁ ε₂ : ℝ}
    (h : IsBWGLAt n E x r ε₁) (hε : ε₁ ≤ ε₂) : IsBWGLAt n E x r ε₂ :=
  let ⟨L, hL⟩ := h; ⟨L, hL.mono hε⟩

/-- Invariance of `MeasureTheory.IsBWGLAt` under affine isometries of `ℝ^m`. -/
theorem IsBWGLAt.affineIsometryEquiv
    (F : EuclideanSpace ℝ (Fin m) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m))
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)} {r ε : ℝ}
    (h : IsBWGLAt n E x r ε) : IsBWGLAt n (F '' E) (F x) r ε := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.map F.toAffineMap, ?_⟩
  rw [show ({L.map F.toAffineMap} : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))) =
    mapAffineSubspaceFamily F {L} by simp [mapAffineSubspaceFamily]]
  exact hL.affineIsometryEquiv F

/-- Invariance of `MeasureTheory.IsBWGLAt` under linear isometries composed with translations. -/
theorem IsBWGLAt.linearIsometryEquiv_add
    (Φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε : ℝ} (h : IsBWGLAt n E x r ε) :
    IsBWGLAt n ((fun y ↦ Φ y + b) '' E) (Φ x + b) r ε := by
  simpa only [← affineIsometryOfLinearAdd_apply Φ b] using
    h.affineIsometryEquiv (affineIsometryOfLinearAdd Φ b)

end PlaneApproximation

end MeasureTheory

/-! ### Horizontal Hyperplanes and Orthogonal Alignment in $\mathbb{R}^{n+1}$ -/

namespace EuclideanSpace

/-- Horizontal affine hyperplane $\{x \in \mathbb{R}^{n+1} : x_n = h\}$ at height
$h \in \mathbb{R}$. -/
def hyperplane (n : ℕ) (h : ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))) where
  carrier := {x | x (Fin.last n) = h}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hp₁ hp₂ hp₃ ⊢
    rw [hp₁, hp₂, hp₃]; ring

/-- Membership characterization for `EuclideanSpace.hyperplane`. -/
@[simp, grind =]
theorem mem_hyperplane_iff {n : ℕ} {h : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ hyperplane n h ↔ x (Fin.last n) = h := Iff.rfl

/-- Direction membership characterization for `EuclideanSpace.hyperplane`. -/
@[simp, grind =]
theorem mem_direction_hyperplane_iff {n : ℕ} {h : ℝ} {v : EuclideanSpace ℝ (Fin (n + 1))} :
    v ∈ (hyperplane n h).direction ↔ v (Fin.last n) = 0 := by
  let p : EuclideanSpace ℝ (Fin (n + 1)) := (0 : EuclideanSpace ℝ (Fin n)).snocCoords h
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v (by simp [p] : p ∈ hyperplane n h),
    vadd_eq_add, mem_hyperplane_iff, PiLp.add_apply, show p (Fin.last n) = h by simp [p]]
  exact ⟨fun H ↦ by linarith, fun H ↦ by rw [H, zero_add]⟩

/-- All horizontal hyperplanes in `ℝ^{n+1}` share the same linear direction subspace. -/
theorem direction_hyperplane (n : ℕ) (h₁ h₂ : ℝ) :
    (hyperplane n h₁).direction = (hyperplane n h₂).direction := by ext v; simp

/-- The linear direction of `EuclideanSpace.hyperplane n h` has dimension `n`. -/
@[simp]
theorem finrank_direction_hyperplane (n : ℕ) (h : ℝ) :
    Module.finrank ℝ (hyperplane n h).direction = n := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (hyperplane n h).direction :=
    { toFun := fun u ↦ ⟨u.snocCoords 0, mem_direction_hyperplane_iff.mpr (by simp)⟩
      invFun := fun v ↦ v.val.initCoords
      left_inv := fun u ↦ by ext i; simp
      right_inv := fun v ↦ by
        ext j; induction j using Fin.lastCases with
        | cast i => simp | last => simpa using (mem_direction_hyperplane_iff.mp v.property).symm
      map_add' := fun u₁ u₂ ↦ by
        ext j; induction j using Fin.lastCases with | cast i => simp | last => simp
      map_smul' := fun c u ↦ by
        ext j; induction j using Fin.lastCases with | cast i => simp | last => simp }
  exact (LinearEquiv.finrank_eq e).symm.trans finrank_euclideanSpace_fin

/-- Exact Euclidean distance from `x ∈ ℝ^{n+1}` to `EuclideanSpace.hyperplane n h`:
$\mathrm{dist}(x, H_h) = |x_n - h|$. -/
theorem infDist_hyperplane (n : ℕ) (h : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Metric.infDist x (hyperplane n h : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      |x (Fin.last n) - h| := by
  let y₀ : EuclideanSpace ℝ (Fin (n + 1)) := x.initCoords.snocCoords h
  have hy₀ : y₀ ∈ (hyperplane n h : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by simp [y₀]
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hy₀).trans_eq ?_)
    ((Metric.le_infDist ⟨y₀, hy₀⟩).mpr fun y hy ↦ ?_)
  · rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ ↦ by simp [y₀], zero_add]
    simp [y₀, Real.sqrt_sq_eq_abs]
  · rw [dist_eq_norm, ← mem_hyperplane_iff.mp hy]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (Fin.last n)

end EuclideanSpace

namespace MeasureTheory

/-- Orthogonal alignment of parallel affine $n$-planes in $\mathbb{R}^{n+1}$: given any nonempty
family $\mathcal{I}$ of nonempty parallel affine $n$-planes in $\mathbb{R}^{n+1}$, there exist a
linear isometry equivalence $\Phi : \mathbb{R}^{n+1} \simeq_{\mathrm{li}} \mathbb{R}^{n+1}$ and a
height function $h$ such that $\Phi(L) = \{x : x_n = h(L)\}$ for every $L \in \mathcal{I}$. -/
theorem exists_linearIsometryEquiv_parallel_hyperplanes {n : ℕ}
    {I : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))))}
    (hI_ne : I.Nonempty)
    (hI_dim : ∀ L ∈ I, (L : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty ∧
      Module.finrank ℝ L.direction = n)
    (hI_par : ∀ L₁ ∈ I, ∀ L₂ ∈ I, L₁.direction = L₂.direction) :
    ∃ (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))) → ℝ),
      ∀ L ∈ I, Φ '' (L : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        (EuclideanSpace.hyperplane n (h L) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  classical
  obtain ⟨L₀, hL₀⟩ := hI_ne
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := L₀.direction
  have hW_dim : Module.finrank ℝ W = n := (hI_dim L₀ hL₀).2
  have hWperp_dim : Module.finrank ℝ Wᗮ = 1 := by
    have hsum := W.finrank_add_finrank_orthogonal
    rw [hW_dim, finrank_euclideanSpace_fin] at hsum; omega
  obtain ⟨ν₀, hν₀_ne⟩ : ∃ v : Wᗮ, v ≠ 0 := by
    by_contra! hall
    have : Subsingleton Wᗮ := ⟨fun a b ↦ by rw [hall a, hall b]⟩
    have : Module.finrank ℝ Wᗮ = 0 := Module.finrank_zero_of_subsingleton; omega
  have hν₀_val_ne : (ν₀ : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun h ↦ hν₀_ne (Subtype.ext h)
  let ν : EuclideanSpace ℝ (Fin (n + 1)) := ‖(ν₀ : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ •
    (ν₀ : EuclideanSpace ℝ (Fin (n + 1)))
  have hν_mem : ν ∈ Wᗮ := Wᗮ.smul_mem _ ν₀.property
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hν₀_val_ne)]
  obtain ⟨eW⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W) :=
    ⟨stdOrthonormalBasis ℝ W⟩
  let e : Fin n → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦ (eW (Fin.cast hW_dim.symm i) : W)
  have he_mem : ∀ i, e i ∈ W := fun i ↦ (eW (Fin.cast hW_dim.symm i)).property
  have he_ortho : Orthonormal ℝ e :=
    ⟨fun i ↦ eW.orthonormal.1 _, fun i j hij ↦ eW.orthonormal.2 fun h ↦
      hij (Fin.ext (Fin.mk.inj h))⟩
  let b : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := Fin.snoc e ν
  have hb_cast : ∀ i : Fin n, b i.castSucc = e i := fun i ↦ by simp [b]
  have hb_last : b (Fin.last n) = ν := by simp [b]
  have hb_ortho : Orthonormal ℝ b := ⟨fun j ↦ by induction j using Fin.lastCases with
    | cast i => rw [hb_cast]; exact he_ortho.1 i
    | last => rw [hb_last]; exact hν_norm, fun j₁ j₂ hj ↦ by induction j₁ using Fin.lastCases with
    | cast i₁ => induction j₂ using Fin.lastCases with
      | cast i₂ => rw [hb_cast, hb_cast]; exact he_ortho.2 (fun h ↦ hj (congrArg Fin.castSucc h))
      | last =>
        rw [hb_cast, hb_last]; exact Submodule.inner_right_of_mem_orthogonal (he_mem i₁) hν_mem
    | last => induction j₂ using Fin.lastCases with
      | cast i₂ =>
        rw [hb_last, hb_cast]; exact Submodule.inner_left_of_mem_orthogonal (he_mem i₂) hν_mem
      | last => exact (hj rfl).elim⟩
  let T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun y ↦ ∑ j : Fin (n + 1), y j • b j
      map_add' := fun y₁ y₂ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hT_norm : ∀ y, ‖T y‖ = ‖y‖ := fun y ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq (T y),
      EuclideanSpace.real_norm_sq_eq]
    change ⟪∑ j : Fin (n + 1), y j • b j, ∑ j : Fin (n + 1), y j • b j⟫ = _
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hb_ortho.2 hkj])
      (fun hj_mem ↦ (hj_mem (Finset.mem_univ j)).elim),
      real_inner_self_eq_norm_sq, hb_ortho.1 j, one_pow, mul_one]; simp [sq]
  let T_li : EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    T.toLinearIsometry (AddMonoidHomClass.isometry_of_norm T hT_norm)
  have hT_surj : Function.Surjective T_li := LinearMap.injective_iff_surjective.mp T_li.injective
  let Ψ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearIsometryEquiv.ofSurjective T_li hT_surj
  have hΨ_coe : ∀ y, Ψ y = ∑ j : Fin (n + 1), y j • b j := fun y ↦
    congrFun (LinearIsometryEquiv.coe_ofSurjective T_li hT_surj) y
  have hinner_last : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), ⟪ν, Ψ y⟫ = y (Fin.last n) := fun y ↦ by
    rw [hΨ_coe y, Fin.sum_univ_castSucc, inner_add_right, inner_sum, Finset.sum_eq_zero
      fun i _ ↦ by rw [inner_smul_right, hb_cast i,
        Submodule.inner_left_of_mem_orthogonal (he_mem i) hν_mem, mul_zero],
      zero_add, hb_last, inner_smul_right, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
  have hmem_W_iff : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), Ψ y ∈ W ↔ y (Fin.last n) = 0 := fun y ↦
    ⟨fun hy ↦ (hinner_last y).symm.trans (Submodule.inner_left_of_mem_orthogonal hy hν_mem),
      fun hy ↦ by
        rw [hΨ_coe y, Fin.sum_univ_castSucc, hy, zero_smul, add_zero]
        exact Submodule.sum_mem W fun i _ ↦ W.smul_mem _ (hb_cast i ▸ he_mem i)⟩
  let h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))) → ℝ := fun L ↦
    if hL : (L : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty then ⟪ν, hL.some⟫ else 0
  refine ⟨Ψ.symm, h, fun L hL ↦ ?_⟩
  have hL_ne : (L : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty := (hI_dim L hL).1
  have hhL : h L = ⟪ν, hL_ne.some⟫ := by dsimp [h]; rw [dite_eq_left_of_eq_true (eq_true hL_ne)]
  ext y
  have himg : y ∈ Ψ.symm '' (L : Set (EuclideanSpace ℝ (Fin (n + 1)))) ↔ Ψ y ∈ L := by
    simp only [Set.mem_image, SetLike.mem_coe, Ψ.symm_apply_eq]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz, fun hy ↦ ⟨Ψ y, hy, rfl⟩⟩
  rw [himg, SetLike.mem_coe, EuclideanSpace.mem_hyperplane_iff, hhL]
  have hmem_L : Ψ y ∈ L ↔ Ψ y - hL_ne.some ∈ W := by
    conv_lhs => rw [← vsub_vadd (Ψ y) hL_ne.some]
    rw [AffineSubspace.vadd_mem_iff_mem_direction _ hL_ne.some_mem, hI_par L hL L₀ hL₀,
      vsub_eq_sub]
  rw [hmem_L]
  refine ⟨fun hW ↦ by
    have h0 := Submodule.inner_left_of_mem_orthogonal hW hν_mem
    rw [inner_sub_right, hinner_last y, sub_eq_zero] at h0; exact h0, fun hy ↦ by
    obtain ⟨w, hw⟩ := hT_surj (Ψ y - hL_ne.some)
    have hw_eq : Ψ w = Ψ y - hL_ne.some := hw
    rw [← hw_eq]; refine (hmem_W_iff w).mpr ?_
    rw [← hinner_last w, hw_eq, inner_sub_right, hinner_last y, hy, sub_self]⟩

/-! ### Multi-Scale Carleson-Type BAUP, BAUPP, and BWGL Conditions -/

section CarlesonPlaneConditions

variable {m : ℕ}

/-- Multi-scale Carleson-type Bilateral Approximation by Unions of Planes ($\mathrm{BAUP}$) for a
measure $\mu$ on $\mathbb{R}^m$. -/
def HasBAUP (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ μ.support, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal r ≤ Metric.ediam μ.support → (∫⁻ x in μ.support ∩ Metric.ball x₀ r,
      ∫⁻ t in Set.Ioo (0 : ℝ) r, (@ite ℝ≥0∞ (IsBAUPAt n μ.support x t ε)
        (Classical.propDecidable _) 0 1) * ENNReal.ofReal t⁻¹ ∂volume ∂μ) ≤
      ENNReal.ofReal C * μ (Metric.ball x₀ r)

/-- Definitional expansion of `MeasureTheory.HasBAUP`. -/
theorem hasBAUP_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) :
    HasBAUP n μ = (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ μ.support, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal r ≤ Metric.ediam μ.support → (∫⁻ x in μ.support ∩ Metric.ball x₀ r,
        ∫⁻ t in Set.Ioo (0 : ℝ) r, (@ite ℝ≥0∞ (IsBAUPAt n μ.support x t ε)
          (Classical.propDecidable _) 0 1) * ENNReal.ofReal t⁻¹ ∂volume ∂μ) ≤
        ENNReal.ofReal C * μ (Metric.ball x₀ r)) := rfl

/-- Logical characterization of `MeasureTheory.HasBAUP`. -/
@[simp, grind =]
theorem hasBAUP_iff {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))} :
    HasBAUP n μ ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ μ.support, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal r ≤ Metric.ediam μ.support → (∫⁻ x in μ.support ∩ Metric.ball x₀ r,
        ∫⁻ t in Set.Ioo (0 : ℝ) r, (@ite ℝ≥0∞ (IsBAUPAt n μ.support x t ε)
          (Classical.propDecidable _) 0 1) * ENNReal.ofReal t⁻¹ ∂volume ∂μ) ≤
        ENNReal.ofReal C * μ (Metric.ball x₀ r) := Iff.rfl

/-- Multi-scale Carleson-type Bilateral Approximation by Unions of Parallel Planes
($\mathrm{BAUPP}$) for a measure $\mu$ on $\mathbb{R}^m$. -/
def HasBAUPP (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ μ.support, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal r ≤ Metric.ediam μ.support → (∫⁻ x in μ.support ∩ Metric.ball x₀ r,
      ∫⁻ t in Set.Ioo (0 : ℝ) r, (@ite ℝ≥0∞ (IsBAUPPAt n μ.support x t ε)
        (Classical.propDecidable _) 0 1) * ENNReal.ofReal t⁻¹ ∂volume ∂μ) ≤
      ENNReal.ofReal C * μ (Metric.ball x₀ r)

/-- Definitional expansion of `MeasureTheory.HasBAUPP`. -/
theorem hasBAUPP_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) :
    HasBAUPP n μ = (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ μ.support, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal r ≤ Metric.ediam μ.support → (∫⁻ x in μ.support ∩ Metric.ball x₀ r,
        ∫⁻ t in Set.Ioo (0 : ℝ) r, (@ite ℝ≥0∞ (IsBAUPPAt n μ.support x t ε)
          (Classical.propDecidable _) 0 1) * ENNReal.ofReal t⁻¹ ∂volume ∂μ) ≤
        ENNReal.ofReal C * μ (Metric.ball x₀ r)) := rfl

/-- Logical characterization of `MeasureTheory.HasBAUPP`. -/
@[simp, grind =]
theorem hasBAUPP_iff {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))} :
    HasBAUPP n μ ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ μ.support, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal r ≤ Metric.ediam μ.support → (∫⁻ x in μ.support ∩ Metric.ball x₀ r,
        ∫⁻ t in Set.Ioo (0 : ℝ) r, (@ite ℝ≥0∞ (IsBAUPPAt n μ.support x t ε)
          (Classical.propDecidable _) 0 1) * ENNReal.ofReal t⁻¹ ∂volume ∂μ) ≤
        ENNReal.ofReal C * μ (Metric.ball x₀ r) := Iff.rfl

/-- Multi-scale Carleson-type Bilateral Weak Geometric Lemma ($\mathrm{BWGL}$) for a measure
$\mu$ on $\mathbb{R}^m$. -/
def HasBWGL (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ μ.support, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal r ≤ Metric.ediam μ.support → (∫⁻ x in μ.support ∩ Metric.ball x₀ r,
      ∫⁻ t in Set.Ioo (0 : ℝ) r, (@ite ℝ≥0∞ (IsBWGLAt n μ.support x t ε)
        (Classical.propDecidable _) 0 1) * ENNReal.ofReal t⁻¹ ∂volume ∂μ) ≤
      ENNReal.ofReal C * μ (Metric.ball x₀ r)

/-- Definitional expansion of `MeasureTheory.HasBWGL`. -/
theorem hasBWGL_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) :
    HasBWGL n μ = (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ μ.support, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal r ≤ Metric.ediam μ.support → (∫⁻ x in μ.support ∩ Metric.ball x₀ r,
        ∫⁻ t in Set.Ioo (0 : ℝ) r, (@ite ℝ≥0∞ (IsBWGLAt n μ.support x t ε)
          (Classical.propDecidable _) 0 1) * ENNReal.ofReal t⁻¹ ∂volume ∂μ) ≤
        ENNReal.ofReal C * μ (Metric.ball x₀ r)) := rfl

/-- Logical characterization of `MeasureTheory.HasBWGL`. -/
@[simp, grind =]
theorem hasBWGL_iff {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))} :
    HasBWGL n μ ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ μ.support, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal r ≤ Metric.ediam μ.support → (∫⁻ x in μ.support ∩ Metric.ball x₀ r,
        ∫⁻ t in Set.Ioo (0 : ℝ) r, (@ite ℝ≥0∞ (IsBWGLAt n μ.support x t ε)
          (Classical.propDecidable _) 0 1) * ENNReal.ofReal t⁻¹ ∂volume ∂μ) ≤
        ENNReal.ofReal C * μ (Metric.ball x₀ r) := Iff.rfl

private lemma ite_zero_one_antitone {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if Q then (0 : ℝ≥0∞) else 1) ≤ (if P then (0 : ℝ≥0∞) else 1) := by
  by_cases hP : P
  · simp [hP, h hP]
  · by_cases hQ : Q <;> simp [hP, hQ]

/-- `HasBWGL` implies `HasBAUPP` across all dimensions and measures. -/
theorem HasBWGL.hasBAUPP {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (h : HasBWGL n μ) : HasBAUPP n μ := fun ε hε ↦
  let ⟨C, hC, hb⟩ := h ε hε
  ⟨C, hC, fun x₀ hx₀ r hr hd ↦ le_trans (lintegral_mono fun _ ↦ lintegral_mono fun _ ↦
    mul_le_mul_of_nonneg_right (@ite_zero_one_antitone _ _ (Classical.propDecidable _)
      (Classical.propDecidable _) IsBWGLAt.isBAUPPAt) bot_le) (hb x₀ hx₀ r hr hd)⟩

/-- `HasBAUPP` implies `HasBAUP` across all dimensions and measures. -/
theorem HasBAUPP.hasBAUP {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (h : HasBAUPP n μ) : HasBAUP n μ := fun ε hε ↦
  let ⟨C, hC, hb⟩ := h ε hε
  ⟨C, hC, fun x₀ hx₀ r hr hd ↦ le_trans (lintegral_mono fun _ ↦ lintegral_mono fun _ ↦
    mul_le_mul_of_nonneg_right (@ite_zero_one_antitone _ _ (Classical.propDecidable _)
      (Classical.propDecidable _) IsBAUPPAt.isBAUPAt) bot_le) (hb x₀ hx₀ r hr hd)⟩

/-- `HasBWGL` implies `HasBAUP` across all dimensions and measures. -/
theorem HasBWGL.hasBAUP {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (h : HasBWGL n μ) : HasBAUP n μ := h.hasBAUPP.hasBAUP

end CarlesonPlaneConditions

/-! ### Canonical Horizontal-Hyperplane Witness -/

section HyperplaneWitness

/-- Every horizontal hyperplane $H_h = \{x \in \mathbb{R}^{n+1} : x_n = h\}$ satisfies exact
(`ε = 0`) single-plane bilateral approximation (`IsBWGLAt`, `IsBAUPPAt`, and `IsBAUPAt`) at every
point $x \in H_h$ and every radius $r > 0$. -/
theorem isBWGLAt_hyperplane (n : ℕ) (h : ℝ) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ EuclideanSpace.hyperplane n h) {r : ℝ} (hr : 0 < r) :
    IsBWGLAt n (EuclideanSpace.hyperplane n h : Set (EuclideanSpace ℝ (Fin (n + 1)))) x r 0 := by
  refine ⟨EuclideanSpace.hyperplane n h, Set.singleton_nonempty _,
    fun L hL ↦ by rw [Set.mem_singleton_iff.mp hL]; exact
      ⟨⟨x, hx⟩, EuclideanSpace.finrank_direction_hyperplane n h⟩,
    by rw [planeFamilyUnion_singleton]; exact ⟨x, hx, Metric.mem_ball_self hr⟩, ?_⟩
  rw [planeFamilyUnion_singleton, bilateralApproxError_def]
  have hsup : (⨆ y ∈ (EuclideanSpace.hyperplane n h : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      Metric.ball x r, Metric.infDist y (EuclideanSpace.hyperplane n h) / r) = 0 :=
    le_antisymm (Real.iSup_le (fun y ↦ Real.iSup_le (fun hy ↦
      by rw [Metric.infDist_zero_of_mem hy.1, zero_div]) le_rfl) le_rfl)
      (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ div_nonneg Metric.infDist_nonneg hr.le)
  rw [hsup, add_zero]

end HyperplaneWitness

end MeasureTheory
