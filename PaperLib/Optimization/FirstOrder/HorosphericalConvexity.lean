module

public import PaperLib.Geometry.Riemannian.HadamardManifold
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import TauCeti.MeasureTheory.Measure.FrechetMean.CATZero
public import TauCeti.MeasureTheory.Measure.FrechetMean.Selection

import PaperLib.Geometry.Riemannian.GeodesicConvexity
import PaperLib.Geometry.Metric.ReshetnyakGluing.MetricGlue
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing

/-!
# Horospherical Convexity, Fréchet Means, and Variance Contraction

This module develops horospherical convexity and weighted Fréchet mean inequalities on Hadamard
manifolds for first-order Riemannian optimization under standard Lean axioms:

1. **Horospherical and strongly horospherical subdifferentials** (`namespace Optimization`):
   `Optimization.horosphericalSubdifferential`, `Optimization.IsHorosphericallyConvex`,
   `Optimization.strongHorosphericalSubdifferential`,
   `Optimization.IsStronglyHorosphericallyConvex`, inclusion of strong horospherical subgradients
   into horospherical subgradients
   (`Optimization.strongHorosphericalSubdifferential_subset_horosphericalSubdifferential`), and the
   subgradient norm bound under local Lipschitzness on an $r$-thickening
   (`Optimization.norm_le_of_mem_horosphericalSubdifferential_of_lipschitzOn`).
2. **Weighted Fréchet means and Sturm's inequalities**: `Optimization.weightedFrechetEnergy`,
   `Optimization.IsWeightedFrechetMean`, `Optimization.weightedFrechetMean`, existence and
   uniqueness (`Optimization.existsUnique_isWeightedFrechetMean`), Sturm's variance inequality
   (`Optimization.weightedFrechetEnergy_ge_add_dist_sq`), containment in closed geodesically convex
   sets (`Optimization.weightedFrechetMean_mem_of_isGeodesicallyConvex`), first-order optimality
   (`Optimization.sum_smul_minGeodesicLog_eq_zero_of_isWeightedFrechetMean`), and Sturm's Jensen
   inequality (`Optimization.le_sum_mul_of_geodesicallyConvex`).
3. **Fréchet variance contraction**: `Optimization.frechetMean`, `Optimization.frechetVariance`,
   `Optimization.frechetVariance_le_average_dist_sq`, and the Chen–Sun spectral-gap variance
   contraction bound (`Optimization.frechetVariance_weightedFrechetMean_le_sq_mul`) for symmetric
   doubly stochastic weight matrices.
4. **Euclidean non-vacuity witnesses**: `Optimization.isHorosphericallyConvex_dist_model_space`
   and `Optimization.isStronglyHorosphericallyConvex_half_dist_sq_model_space`.

## Main declarations

- `Optimization.horosphericalSubdifferential`, `Optimization.IsHorosphericallyConvex`,
  `Optimization.strongHorosphericalSubdifferential`,
  `Optimization.IsStronglyHorosphericallyConvex`.
- `Optimization.strongHorosphericalSubdifferential_subset_horosphericalSubdifferential`,
  `Optimization.norm_le_of_mem_horosphericalSubdifferential_of_lipschitzOn`.
- `Optimization.weightedFrechetEnergy`, `Optimization.IsWeightedFrechetMean`,
  `Optimization.weightedFrechetEnergy_ge_add_dist_sq`,
  `Optimization.existsUnique_isWeightedFrechetMean`, `Optimization.weightedFrechetMean`,
  `Optimization.isWeightedFrechetMean_weightedFrechetMean`,
  `Optimization.eq_weightedFrechetMean_of_isWeightedFrechetMean`,
  `Optimization.weightedFrechetMean_mem_of_isGeodesicallyConvex`,
  `Optimization.sum_smul_minGeodesicLog_eq_zero_of_isWeightedFrechetMean`,
  `Optimization.le_sum_mul_of_geodesicallyConvex`.
- `Optimization.frechetMean`, `Optimization.frechetVariance`,
  `Optimization.frechetVariance_le_average_dist_sq`,
  `Optimization.frechetVariance_weightedFrechetMean_le_sq_mul`.
- `Optimization.isHorosphericallyConvex_dist_model_space`,
  `Optimization.isStronglyHorosphericallyConvex_half_dist_sq_model_space`.

## References

* Zhanyuan Cai, Emre Sahinoglu, Shahin Shahrampour, *Curvature-Independent Regret Bounds for
  Distributed Online Optimization on Hadamard Manifolds*, arXiv:2609.13646 (2026) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology
open scoped PaperLib.Metric PaperLib.WithLp

namespace Optimization

/-! ### 1. Horospherical Convexity and Strong Horospherical Convexity -/

section HorosphericalDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **horospherical subdifferential** $\partial^h f(y) \subseteq T_y M$ of
$f : M \to \mathbb{R}$ at $y \in M$, consisting of tangent vectors $v$ such that the scaled
Busemann function `RiemannianGeometry.scaledBusemann I y v` supports $f$ from below at $y$. -/
def horosphericalSubdifferential (f : M → ℝ) (y : M) : Set (TangentSpace I y) :=
  {v : TangentSpace I y | ∀ x : M, RiemannianGeometry.scaledBusemann I y v x ≤ f x - f y}

/-- Definitional unfolding identity for `Optimization.horosphericalSubdifferential`. -/
theorem horosphericalSubdifferential_def (f : M → ℝ) (y : M) :
    horosphericalSubdifferential I f y =
      {v : TangentSpace I y | ∀ x : M, RiemannianGeometry.scaledBusemann I y v x ≤ f x - f y} := by
  rw [horosphericalSubdifferential]

/-- Membership characterization for `Optimization.horosphericalSubdifferential`. -/
@[simp]
theorem mem_horosphericalSubdifferential_iff {f : M → ℝ} {y : M} {v : TangentSpace I y} :
    v ∈ horosphericalSubdifferential I f y ↔
      ∀ x : M, RiemannianGeometry.scaledBusemann I y v x ≤ f x - f y := by
  rw [horosphericalSubdifferential_def]
  rfl

/-- A function $f : M \to \mathbb{R}$ is **horospherically convex** if its horospherical
subdifferential is nonempty at every point $y \in M$. -/
def IsHorosphericallyConvex (f : M → ℝ) : Prop :=
  ∀ y : M, (horosphericalSubdifferential I f y).Nonempty

/-- Definitional unfolding identity for `Optimization.IsHorosphericallyConvex`. -/
theorem isHorosphericallyConvex_def (f : M → ℝ) :
    IsHorosphericallyConvex I f = ∀ y : M, (horosphericalSubdifferential I f y).Nonempty := by
  rw [IsHorosphericallyConvex]

/-- Logical characterization of `Optimization.IsHorosphericallyConvex`. -/
theorem isHorosphericallyConvex_iff {f : M → ℝ} :
    IsHorosphericallyConvex I f ↔ ∀ y : M, (horosphericalSubdifferential I f y).Nonempty := by
  rw [isHorosphericallyConvex_def]

/-- The **$\mu$-strongly horospherical subdifferential** $\partial_\mu^h f(y) \subseteq T_y M$
of $f : M \to \mathbb{R}$ at $y \in M$, consisting of tangent vectors $v$ supporting $f$ from
below via squared distance to $\exp_y(-\mu^{-1} v)$. -/
def strongHorosphericalSubdifferential (μ : ℝ) (f : M → ℝ) (y : M) : Set (TangentSpace I y) :=
  {v : TangentSpace I y | ∀ x : M,
    -(1 / (2 * μ)) * ‖v‖ ^ 2 +
      (μ / 2) * dist (TauCeti.Manifold.riemannianExp I M y (-(1 / μ) • v)) x ^ 2 ≤ f x - f y}

/-- Definitional unfolding identity for `Optimization.strongHorosphericalSubdifferential`. -/
theorem strongHorosphericalSubdifferential_def (μ : ℝ) (f : M → ℝ) (y : M) :
    strongHorosphericalSubdifferential I μ f y =
      {v : TangentSpace I y | ∀ x : M,
        -(1 / (2 * μ)) * ‖v‖ ^ 2 +
          (μ / 2) * dist (TauCeti.Manifold.riemannianExp I M y (-(1 / μ) • v)) x ^ 2 ≤
            f x - f y} := by
  rw [strongHorosphericalSubdifferential]

/-- Membership characterization for `Optimization.strongHorosphericalSubdifferential`. -/
@[simp]
theorem mem_strongHorosphericalSubdifferential_iff {μ : ℝ} {f : M → ℝ} {y : M}
    {v : TangentSpace I y} :
    v ∈ strongHorosphericalSubdifferential I μ f y ↔
      ∀ x : M,
        -(1 / (2 * μ)) * ‖v‖ ^ 2 +
          (μ / 2) * dist (TauCeti.Manifold.riemannianExp I M y (-(1 / μ) • v)) x ^ 2 ≤
            f x - f y := by
  rw [strongHorosphericalSubdifferential_def]
  rfl

/-- A function $f : M \to \mathbb{R}$ is **$\mu$-strongly horospherically convex** if $\mu > 0$
and its $\mu$-strongly horospherical subdifferential is nonempty at every point $y \in M$. -/
def IsStronglyHorosphericallyConvex (μ : ℝ) (f : M → ℝ) : Prop :=
  0 < μ ∧ ∀ y : M, (strongHorosphericalSubdifferential I μ f y).Nonempty

/-- Definitional unfolding identity for `Optimization.IsStronglyHorosphericallyConvex`. -/
theorem isStronglyHorosphericallyConvex_def (μ : ℝ) (f : M → ℝ) :
    IsStronglyHorosphericallyConvex I μ f =
      (0 < μ ∧ ∀ y : M, (strongHorosphericalSubdifferential I μ f y).Nonempty) := by
  rw [IsStronglyHorosphericallyConvex]

/-- Logical characterization of `Optimization.IsStronglyHorosphericallyConvex`. -/
theorem isStronglyHorosphericallyConvex_iff {μ : ℝ} {f : M → ℝ} :
    IsStronglyHorosphericallyConvex I μ f ↔
      0 < μ ∧ ∀ y : M, (strongHorosphericalSubdifferential I μ f y).Nonempty := by
  rw [isStronglyHorosphericallyConvex_def]

end HorosphericalDefs

section HorosphericalHadamard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On a Hadamard manifold, every $\mu$-strongly horospherical subgradient with $\mu > 0$ belongs
to the horospherical subdifferential $\partial^h f(y)$. -/
theorem strongHorosphericalSubdifferential_subset_horosphericalSubdifferential
    (hM : RiemannianGeometry.IsHadamardManifold I M) {μ : ℝ} (hμ : 0 < μ) (f : M → ℝ) (y : M) :
    strongHorosphericalSubdifferential I μ f y ⊆ horosphericalSubdifferential I f y := by
  classical
  have _ := hM.complete
  intro v hv
  rw [mem_strongHorosphericalSubdifferential_iff] at hv
  rw [mem_horosphericalSubdifferential_iff]
  intro x
  by_cases hv0 : v = 0
  · subst hv0
    rw [RiemannianGeometry.scaledBusemann_zero]
    have h0 := hv x
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      smul_zero, TauCeti.Manifold.riemannianExp_zero, zero_add] at h0
    exact le_trans (mul_nonneg (by positivity) (sq_nonneg _)) h0
  · set p := TauCeti.Manifold.riemannianExp I M y (-(1 / μ) • v)
    have hray_eq : RiemannianGeometry.geodesicRay I y (-v) (‖v‖ / μ) = p := by
      rw [RiemannianGeometry.geodesicRay_def]
      congr 1
      simp only [norm_neg, smul_neg, smul_smul, ← neg_smul]
      have hsc : (‖v‖ / μ) * -‖v‖⁻¹ = -(1 / μ) := by
        have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
        field_simp
      rw [hsc]
    have hbus : Metric.busemannRay (RiemannianGeometry.geodesicRay I y (-v)) x ≤
        dist x p - ‖v‖ / μ := by
      rw [← hray_eq]
      exact RiemannianGeometry.busemannRay_geodesicRay_le_dist_sub hM y hv0
        (div_nonneg (norm_nonneg v) hμ.le) x
    have hscaled : RiemannianGeometry.scaledBusemann I y v x ≤ ‖v‖ * (dist x p - ‖v‖ / μ) := by
      rw [RiemannianGeometry.scaledBusemann_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hv0)]
      exact mul_le_mul_of_nonneg_left hbus (norm_nonneg v)
    have hid :
        -(1 / (2 * μ)) * ‖v‖ ^ 2 + (μ / 2) * dist p x ^ 2 =
          (μ / 2) * (dist x p - ‖v‖ / μ) ^ 2 + ‖v‖ * (dist x p - ‖v‖ / μ) := by
      rw [dist_comm p x]
      field_simp [hμ.ne']
      ring
    have hsq_nonneg : 0 ≤ (μ / 2) * (dist x p - ‖v‖ / μ) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hfx := hv x
    linarith

/-- On a Hadamard manifold, if $f$ is $L$-Lipschitz on $\{x \mid d(x, X) \le r\}$ for $r > 0$
and $y \in X$, then every horospherical subgradient $v \in \partial^h f(y)$ satisfies
$\|v\| \le L$. -/
theorem norm_le_of_mem_horosphericalSubdifferential_of_lipschitzOn
    (hM : RiemannianGeometry.IsHadamardManifold I M) {X : Set M} {f : M → ℝ} {r L : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L)
    (hf : LipschitzOnWith (Real.toNNReal L) f {x : M | Metric.infDist x X ≤ r})
    {y : M} (hy : y ∈ X) {v : TangentSpace I y}
    (hv : v ∈ horosphericalSubdifferential I f y) : ‖v‖ ≤ L := by
  by_cases hv0 : v = 0
  · simpa [hv0] using hL
  · set u := ‖v‖⁻¹ • v
    set x_r := TauCeti.Manifold.riemannianExp I M y (r • u)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have hdist : dist x_r y = r := by
      rw [dist_comm, ← PaperLib.Manifold.norm_minGeodesicLog (hM.hasUniqueMinGeodesic y x_r),
        hM.minGeodesicLog_riemannianExp, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
    have hx_mem : x_r ∈ {x : M | Metric.infDist x X ≤ r} := by
      change Metric.infDist x_r X ≤ r
      exact (Metric.infDist_le_dist_of_mem hy).trans_eq hdist
    have hy_mem : y ∈ {x : M | Metric.infDist x X ≤ r} := by
      change Metric.infDist y X ≤ r
      rw [Metric.infDist_zero_of_mem hy]
      exact hr.le
    have hbus : RiemannianGeometry.scaledBusemann I y v x_r = r * ‖v‖ :=
      RiemannianGeometry.scaledBusemann_riemannianExp_unit hM y hv0 hr.le
    have hsub : r * ‖v‖ ≤ f x_r - f y := by
      rw [← hbus]
      exact (mem_horosphericalSubdifferential_iff I).mp hv x_r
    have hlip : f x_r - f y ≤ L * r := by
      have h1 := hf.dist_le_mul x_r hx_mem y hy_mem
      rw [Real.coe_toNNReal L hL, hdist, Real.dist_eq] at h1
      exact (le_abs_self _).trans h1
    have hr_mul : r * ‖v‖ ≤ r * L := by linarith
    exact le_of_mul_le_mul_left hr_mul hr

end HorosphericalHadamard

/-! ### 2. Weighted Fréchet Means, Sturm's Inequalities, and Optimality -/

section WeightedFrechetDefs

variable {X : Type*} [Dist X]

/-- The **weighted Fréchet energy** $\sum_j w_j d(x, z_j)^2$ of a candidate center $x \in X$
for points $z : \mathrm{Fin}\, n \to X$ and weights $w : \mathrm{Fin}\, n \to \mathbb{R}$. -/
def weightedFrechetEnergy {n : ℕ} (w : Fin n → ℝ) (z : Fin n → X) (x : X) : ℝ :=
  ∑ j, w j * dist x (z j) ^ 2

/-- Definitional unfolding identity for `Optimization.weightedFrechetEnergy`. -/
theorem weightedFrechetEnergy_def {n : ℕ} (w : Fin n → ℝ) (z : Fin n → X) (x : X) :
    weightedFrechetEnergy w z x = ∑ j, w j * dist x (z j) ^ 2 := by
  rw [weightedFrechetEnergy]

/-- A point $m \in X$ is a **weighted Fréchet mean** of $z$ with weights $w$ if it minimizes
`weightedFrechetEnergy w z` globally over $X$. -/
def IsWeightedFrechetMean {n : ℕ} (w : Fin n → ℝ) (z : Fin n → X) (m : X) : Prop :=
  ∀ x : X, weightedFrechetEnergy w z m ≤ weightedFrechetEnergy w z x

/-- Definitional unfolding identity for `Optimization.IsWeightedFrechetMean`. -/
theorem isWeightedFrechetMean_def {n : ℕ} (w : Fin n → ℝ) (z : Fin n → X) (m : X) :
    IsWeightedFrechetMean w z m =
      ∀ x : X, weightedFrechetEnergy w z m ≤ weightedFrechetEnergy w z x := by
  rw [IsWeightedFrechetMean]

/-- Logical characterization of `Optimization.IsWeightedFrechetMean`. -/
theorem isWeightedFrechetMean_iff {n : ℕ} {w : Fin n → ℝ} {z : Fin n → X} {m : X} :
    IsWeightedFrechetMean w z m ↔
      ∀ x : X, weightedFrechetEnergy w z m ≤ weightedFrechetEnergy w z x := by
  rw [isWeightedFrechetMean_def]

/-- The **chosen weighted Fréchet mean** of $z : \mathrm{Fin}\, n \to X$ with weights $w$,
returning the unique minimizer of `weightedFrechetEnergy w z` when it exists and `z 0`
otherwise. -/
def weightedFrechetMean {n : ℕ} [NeZero n] (w : Fin n → ℝ) (z : Fin n → X) : X := by
  classical
  exact if h : ∃! m : X, IsWeightedFrechetMean w z m then h.choose else z 0

/-- Definitional unfolding identity for `Optimization.weightedFrechetMean`. -/
theorem weightedFrechetMean_def {n : ℕ} [NeZero n] (w : Fin n → ℝ) (z : Fin n → X) :
    weightedFrechetMean w z =
      @dite X (∃! m : X, IsWeightedFrechetMean w z m) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ z 0) := by
  rw [weightedFrechetMean]

end WeightedFrechetDefs

section CATZeroHelpers

private theorem weightedFrechetEnergy_nonneg {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {w : Fin n → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (z : Fin n → X) (x : X) :
    0 ≤ weightedFrechetEnergy w z x := by
  rw [weightedFrechetEnergy_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nonneg j) (sq_nonneg _)

private theorem weightedFrechetEnergy_ge_add_dist_sq_catZero {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {n : ℕ} {w : Fin n → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) {z : Fin n → X} {m : X}
    (hm : IsWeightedFrechetMean w z m) (x : X) :
    weightedFrechetEnergy w z m + dist m x ^ 2 ≤ weightedFrechetEnergy w z x := by
  let γ := TauCeti.catZeroGeodesic m x
  have hγ : TauCeti.IsGeodesicSegment γ m x := TauCeti.isGeodesicSegment_catZeroGeodesic m x
  have h_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1,
      weightedFrechetEnergy w z m + (1 - t) * dist m x ^ 2 ≤ weightedFrechetEnergy w z x := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hpt : ∀ j, w j * dist (γ t) (z j) ^ 2 ≤
        w j * ((1 - t) * dist m (z j) ^ 2 + t * dist x (z j) ^ 2 -
          t * (1 - t) * dist m x ^ 2) := by
      intro j
      refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg j)
      have h := hγ.dist_sq_le (z j) htIcc
      rw [dist_comm (z j) (γ t), dist_comm (z j) m, dist_comm (z j) x] at h
      exact h
    have hsum_le : weightedFrechetEnergy w z (γ t) ≤
        (1 - t) * weightedFrechetEnergy w z m + t * weightedFrechetEnergy w z x -
          t * (1 - t) * dist m x ^ 2 := by
      calc weightedFrechetEnergy w z (γ t)
          = ∑ j, w j * dist (γ t) (z j) ^ 2 := weightedFrechetEnergy_def _ _ _
        _ ≤ ∑ j, w j * ((1 - t) * dist m (z j) ^ 2 + t * dist x (z j) ^ 2 -
              t * (1 - t) * dist m x ^ 2) := Finset.sum_le_sum fun j _ ↦ hpt j
        _ = (1 - t) * (∑ j, w j * dist m (z j) ^ 2) + t * (∑ j, w j * dist x (z j) ^ 2) -
              (∑ j, w j) * (t * (1 - t) * dist m x ^ 2) := by
            simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              Finset.mul_sum, Finset.sum_mul]
            congr 1; congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ by ring
            · refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (1 - t) * weightedFrechetEnergy w z m + t * weightedFrechetEnergy w z x -
              t * (1 - t) * dist m x ^ 2 := by
            rw [hw_sum, one_mul, weightedFrechetEnergy_def, weightedFrechetEnergy_def]
    have hm_le : weightedFrechetEnergy w z m ≤ weightedFrechetEnergy w z (γ t) := hm (γ t)
    have ht_mul : t * (weightedFrechetEnergy w z m + (1 - t) * dist m x ^ 2) ≤
        t * weightedFrechetEnergy w z x := by linarith
    exact le_of_mul_le_mul_left ht_mul ht.1
  have hlim : Tendsto (fun k : ℕ ↦
      weightedFrechetEnergy w z m + (1 - (1 / ((k : ℝ) + 2))) * dist m x ^ 2)
      atTop (𝓝 (weightedFrechetEnergy w z m + (1 - 0) * dist m x ^ 2)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.add ((tendsto_const_nhds.sub h0).mul tendsto_const_nhds)
  have hge := le_of_tendsto hlim <| Eventually.of_forall fun k : ℕ ↦ by
    refine h_Ioo (1 / ((k : ℝ) + 2)) ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    linarith
  simpa using hge

private theorem existsUnique_isWeightedFrechetMean_catZero {X : Type*} [MetricSpace X]
    [ProperSpace X] [TauCeti.IsCATZeroSpace X] {n : ℕ}
    {w : Fin n → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (z : Fin n → X) :
    ∃! m : X, IsWeightedFrechetMean w z m := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let w' : Fin n → ℝ≥0 := fun j ↦ Real.toNNReal (w j)
  have hw'_sum : ∑ j, w' j = 1 := by
    apply NNReal.eq
    push_cast
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hw_sum
    exact Real.coe_toNNReal (w j) (hw_nonneg j)
  let μ : Measure X := ∑ j, w' j • Measure.dirac (z j)
  have hμ_prob : IsProbabilityMeasure μ := TauCeti.isProbabilityMeasure_sum_smul_dirac hw'_sum z
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    simp at hw_sum
  let x₀ : X := z ⟨0, hn_pos⟩
  have hrad : TauCeti.frechetRadius 2 μ x₀ ≠ ⊤ :=
    TauCeti.frechetRadius_sum_smul_dirac_ne_top w' z x₀
  have hm_aem : ∀ a : X, AEMeasurable (fun y ↦ edist a y) μ := fun _ ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hpow : ∀ x : X,
      TauCeti.frechetPower 2 μ x = ENNReal.ofReal (weightedFrechetEnergy w z x) := by
    intro x
    rw [TauCeti.frechetPower_sum_smul_dirac, ENNReal.toReal_ofNat]
    simp only [ENNReal.smul_def, smul_eq_mul, edist_dist]
    have hterm : ∀ j : Fin n,
        (w' j : ℝ≥0∞) * ENNReal.ofReal (dist x (z j)) ^ (2 : ℝ) =
          ENNReal.ofReal (w j * dist x (z j) ^ 2) := by
      intro j
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal (w j) (hw_nonneg j),
        ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg 2, ← ENNReal.ofReal_mul (hw_nonneg j)]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← ENNReal.ofReal_sum_of_nonneg
      (fun j _ ↦ mul_nonneg (hw_nonneg j) (sq_nonneg _)), weightedFrechetEnergy_def]
  have hiff : ∀ x : X, TauCeti.IsFrechetBarycenter 2 μ x ↔ IsWeightedFrechetMean w z x := by
    intro x
    rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le
        two_ne_zero ENNReal.ofNat_ne_top hm_aem,
      isWeightedFrechetMean_iff]
    constructor
    · intro ⟨_, hmin⟩ y
      have h1 := hmin y
      rw [hpow x, hpow y] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (weightedFrechetEnergy_nonneg hw_nonneg z y)).mp h1
    · intro hmin
      refine ⟨TauCeti.frechetRadius_sum_smul_dirac_ne_top w' z x, fun y ↦ ?_⟩
      rw [hpow x, hpow y]
      exact ENNReal.ofReal_le_ofReal (hmin y)
  obtain ⟨m, hm⟩ := TauCeti.exists_isFrechetBarycenter (by norm_num : (1 : ℝ≥0∞) ≤ 2) μ hrad
  refine ⟨m, (hiff m).mp hm, fun y hy ↦ ?_⟩
  have hsub := TauCeti.subsingleton_frechetBarycenters_two μ
  exact hsub ((TauCeti.mem_frechetBarycenters).mpr ((hiff y).mpr hy))
    ((TauCeti.mem_frechetBarycenters).mpr hm)

private theorem isWeightedFrechetMean_weightedFrechetMean_catZero {X : Type*} [MetricSpace X]
    [ProperSpace X] [TauCeti.IsCATZeroSpace X] {n : ℕ} [NeZero n]
    {w : Fin n → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (z : Fin n → X) :
    IsWeightedFrechetMean w z (weightedFrechetMean w z) := by
  classical
  have hex := existsUnique_isWeightedFrechetMean_catZero hw_nonneg hw_sum z
  rw [weightedFrechetMean_def, dite_eq_left hex]
  exact hex.choose_spec.1

private theorem eq_weightedFrechetMean_of_isWeightedFrechetMean_catZero {X : Type*} [MetricSpace X]
    [ProperSpace X] [TauCeti.IsCATZeroSpace X] {n : ℕ} [NeZero n]
    {w : Fin n → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {z : Fin n → X} {m : X} (hm : IsWeightedFrechetMean w z m) :
    m = weightedFrechetMean w z := by
  classical
  have hex := existsUnique_isWeightedFrechetMean_catZero hw_nonneg hw_sum z
  rw [weightedFrechetMean_def, dite_eq_left hex]
  exact hex.choose_spec.2 m hm

private theorem weightedFrechetMean_mem_catZero {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsCATZeroSpace X] {n : ℕ} [NeZero n]
    {w : Fin n → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {S : Set X} (hS_closed : IsClosed S) (hS_conv : Metric.IsGeodesicallyConvex S)
    {z : Fin n → X} (hz : ∀ j, z j ∈ S) :
    weightedFrechetMean w z ∈ S := by
  set m := weightedFrechetMean w z
  have hm : IsWeightedFrechetMean w z m :=
    isWeightedFrechetMean_weightedFrechetMean_catZero hw_nonneg hw_sum z
  have hS_ne : S.Nonempty := ⟨z 0, hz 0⟩
  have hS_comp : IsComplete S := hS_closed.isComplete
  set p := Metric.catZeroProj hS_ne hS_comp hS_conv m
  have hp_mem : p ∈ S := Metric.catZeroProj_mem hS_ne hS_comp hS_conv m
  have hproj : ∀ j, dist p (z j) ^ 2 + dist m p ^ 2 ≤ dist m (z j) ^ 2 := fun j ↦ by
    have h := Metric.dist_catZeroProj_sq_add_dist_sq_le hS_ne hS_comp hS_conv m (hz j)
    linarith
  have henergy_proj : weightedFrechetEnergy w z p + dist m p ^ 2 ≤
      weightedFrechetEnergy w z m := by
    calc weightedFrechetEnergy w z p + dist m p ^ 2
        = ∑ j, w j * (dist p (z j) ^ 2 + dist m p ^ 2) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul,
            weightedFrechetEnergy_def]
      _ ≤ ∑ j, w j * dist m (z j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hproj j) (hw_nonneg j)
      _ = weightedFrechetEnergy w z m := rfl
  have hsturm := weightedFrechetEnergy_ge_add_dist_sq_catZero hw_nonneg hw_sum hm p
  have hdist0 : dist m p = 0 := by
    nlinarith [sq_nonneg (dist m p), dist_nonneg (x := m) (y := p)]
  rw [dist_eq_zero.mp hdist0]
  exact hp_mem

end CATZeroHelpers

section HadamardFrechet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Sturm's variance inequality on Hadamard manifolds**: if $m$ minimizes
`weightedFrechetEnergy w z`, then
`weightedFrechetEnergy w z m + dist m x ^ 2 ≤ weightedFrechetEnergy w z x` for every $x \in M$. -/
theorem weightedFrechetEnergy_ge_add_dist_sq
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ}
    {w : Fin n → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {z : Fin n → M} {m : M} (hm : IsWeightedFrechetMean w z m) (x : M) :
    weightedFrechetEnergy w z m + dist m x ^ 2 ≤ weightedFrechetEnergy w z x := by
  let _ := hM.toIsCATZeroSpace
  exact weightedFrechetEnergy_ge_add_dist_sq_catZero hw_nonneg hw_sum hm x

/-- **Existence and uniqueness of the weighted Fréchet mean** on a Hadamard manifold for
nonnegative weights summing to $1$. -/
theorem existsUnique_isWeightedFrechetMean
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ}
    {w : Fin n → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (z : Fin n → M) :
    ∃! m : M, IsWeightedFrechetMean w z m := by
  have _ := hM.complete
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace I
  let _ := hM.toIsCATZeroSpace
  exact existsUnique_isWeightedFrechetMean_catZero hw_nonneg hw_sum z

/-- On a Hadamard manifold, `weightedFrechetMean w z` is a weighted Fréchet mean when `w` is a
convex weight vector. -/
theorem isWeightedFrechetMean_weightedFrechetMean
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {w : Fin n → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (z : Fin n → M) :
    IsWeightedFrechetMean w z (weightedFrechetMean w z) := by
  have _ := hM.complete
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace I
  let _ := hM.toIsCATZeroSpace
  exact isWeightedFrechetMean_weightedFrechetMean_catZero hw_nonneg hw_sum z

/-- On a Hadamard manifold, any weighted Fréchet mean coincides with `weightedFrechetMean w z`. -/
theorem eq_weightedFrechetMean_of_isWeightedFrechetMean
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {w : Fin n → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {z : Fin n → M} {m : M} (hm : IsWeightedFrechetMean w z m) :
    m = weightedFrechetMean w z := by
  have _ := hM.complete
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace I
  let _ := hM.toIsCATZeroSpace
  exact eq_weightedFrechetMean_of_isWeightedFrechetMean_catZero hw_nonneg hw_sum hm

/-- **Convex hull containment**: the weighted Fréchet mean of points lying in a closed geodesically
convex subset $X \subseteq M$ of a Hadamard manifold also lies in $X$. -/
theorem weightedFrechetMean_mem_of_isGeodesicallyConvex
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {w : Fin n → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {X : Set M} (hX_closed : IsClosed X) (hX_conv : Metric.IsGeodesicallyConvex X)
    {z : Fin n → M} (hz : ∀ j, z j ∈ X) :
    weightedFrechetMean w z ∈ X := by
  have _ := hM.complete
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace I
  let _ := hM.toIsCATZeroSpace
  exact weightedFrechetMean_mem_catZero hw_nonneg hw_sum hX_closed hX_conv hz

private theorem hasDerivAt_dist_sq_riemannianExp_smul
    (hM : RiemannianGeometry.IsHadamardManifold I M) (m q : M) (u : TangentSpace I m) :
    HasDerivAt (fun s : ℝ ↦ dist (TauCeti.Manifold.riemannianExp I M m (s • u)) q ^ 2)
      (-2 * inner ℝ u (PaperLib.Manifold.minGeodesicLog I m q)) 0 := by
  have _ := hM.complete
  have inner_eq_of_eq {p₁ p₂ : M} (hpq : p₁ = p₂)
      {v₁ w₁ : TangentSpace I p₁} {v₂ w₂ : TangentSpace I p₂}
      (hv : HEq v₁ v₂) (hw : HEq w₁ w₂) :
      inner ℝ v₁ w₁ = inner ℝ v₂ w₂ := by
    cases hpq
    cases eq_of_heq hv
    cases eq_of_heq hw
    rfl
  have heq_neg_of_eq {p₁ p₂ : M} (hpq : p₁ = p₂)
      {v : TangentSpace I p₁} {w : TangentSpace I p₂} (hv : HEq v w) :
      HEq (-v) (-w) := by
    cases hpq
    cases eq_of_heq hv
    rfl
  let Φq : Diffeomorph 𝓘(ℝ, TangentSpace I q) I (TangentSpace I q) M ∞ :=
    (hM.isLocalDiffeomorph_riemannianExp q).diffeomorphOfBijective
      (hM.bijective_riemannianExp q)
  have hΦq_coe : (Φq : TangentSpace I q → M) = TauCeti.Manifold.riemannianExp I M q :=
    IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _
  have hΦq_symm (x : M) : Φq.symm x = PaperLib.Manifold.minGeodesicLog I q x := by
    apply (hM.bijective_riemannianExp q).injective
    have h1 : (Φq : TangentSpace I q → M) (Φq.symm x) = x := Φq.apply_symm_apply x
    rw [hΦq_coe] at h1
    exact h1.trans (hM.riemannianExp_minGeodesicLog q x).symm
  let x_of (s : ℝ) : M := TauCeti.Manifold.riemannianExp I M m (s • u)
  let F (s t : ℝ) : M := TauCeti.Manifold.riemannianExp I M q (t • Φq.symm (x_of s))
  have hexp_md (p : M) :
      ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (TauCeti.Manifold.riemannianExp I M p) := by
    rw [← contMDiffOn_univ, ← TauCeti.Manifold.expDomain_eq_univ_of_completeSpace p]
    exact TauCeti.Manifold.contMDiffOn_riemannianExp p
  have hx_md : ContMDiff 𝓘(ℝ, ℝ) I ∞ x_of := by
    refine (hexp_md m).comp ?_
    exact contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
  have hF_md : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) := by
    refine (hexp_md q).comp ?_
    have h_v : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, TangentSpace I q) ∞
        (fun z : ℝ × ℝ ↦ Φq.symm (x_of z.1)) :=
      Φq.symm.contMDiff.comp (hx_md.comp (contMDiff_iff_contDiff.mpr contDiff_fst))
    have h_t : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × ℝ ↦ z.2) :=
      contMDiff_iff_contDiff.mpr contDiff_snd
    exact contMDiff_iff_contDiff.mpr
      ((contMDiff_iff_contDiff.mp h_t).smul (contMDiff_iff_contDiff.mp h_v))
  have hF_deriv := TauCeti.Manifold.hasDerivAt_energy (F := F) (a := 0) (b := 1)
    (fun t _ ↦ (hF_md (0, t)).of_le (by simp))
  have henergy_eq : ∀ s : ℝ, TauCeti.Manifold.energy I (F s) 0 1 = dist (x_of s) q ^ 2 / 2 := by
    intro s
    have hFs_eq : F s = TauCeti.Manifold.maximalGeodesic I M q (Φq.symm (x_of s)) := by
      ext t
      exact TauCeti.Manifold.riemannianExp_smul q (Φq.symm (x_of s)) t
    have h0mem : (0 : ℝ) ∈ TauCeti.Manifold.geodesicInterval I M q (Φq.symm (x_of s)) :=
      TauCeti.Manifold.zero_mem_geodesicInterval
    have h1mem : (1 : ℝ) ∈ TauCeti.Manifold.geodesicInterval I M q (Φq.symm (x_of s)) := by
      rw [TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain,
        TauCeti.Manifold.expDomain_eq_univ_of_completeSpace q]
      exact mem_univ _
    rw [hFs_eq, TauCeti.Manifold.energy_maximalGeodesic h0mem h1mem, sub_zero, one_mul,
      hΦq_symm (x_of s),
      PaperLib.Manifold.norm_minGeodesicLog (hM.hasUniqueMinGeodesic q (x_of s)),
      dist_comm q (x_of s)]
  have hF_left : TauCeti.Manifold.variationField I F 0 = 0 := by
    refine TauCeti.Manifold.variationField_eq_zero (Eventually.of_forall fun s ↦ ?_)
    simp [F, zero_smul, TauCeti.Manifold.riemannianExp_zero]
  have hF_acc : ∀ t ∈ uIcc (0 : ℝ) 1,
      CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection I M) (F 0) t =
        0 := by
    intro t _
    have hF0_eq : F 0 = TauCeti.Manifold.maximalGeodesic I M q (Φq.symm (x_of 0)) := by
      ext r
      exact TauCeti.Manifold.riemannianExp_smul q (Φq.symm (x_of 0)) r
    have htmem : t ∈ TauCeti.Manifold.geodesicInterval I M q (Φq.symm (x_of 0)) := by
      rw [TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain,
        TauCeti.Manifold.expDomain_eq_univ_of_completeSpace q]
      exact mem_univ _
    rw [hF0_eq]
    exact TauCeti.Manifold.acceleration_maximalGeodesic_eq_zero htmem
  have hF0_1_eq : F 0 1 = m := by
    simp only [F, one_smul, x_of, zero_smul, TauCeti.Manifold.riemannianExp_zero]
    rw [← hΦq_coe]
    exact Φq.apply_symm_apply m
  have h_s1_eq : (fun s ↦ F s 1) = x_of := by
    ext s
    simp only [F, one_smul]
    rw [← hΦq_coe]
    exact Φq.apply_symm_apply (x_of s)
  have hvar1 : HEq (TauCeti.Manifold.variationField I F 1) u := by
    rw [TauCeti.Manifold.variationField_apply]
    have h1 : HEq (TauCeti.Manifold.curveVelocity I (fun s ↦ F s 1) 0)
        (TauCeti.Manifold.curveVelocity I x_of 0) := by
      rw [h_s1_eq]
      exact HEq.rfl
    exact h1.trans (heq_of_eq (TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero m u))
  have hF0_rev : F 0 = fun t ↦ PaperLib.Manifold.minGeodesic I m q (1 - t) := by
    ext t
    calc F 0 t
        = TauCeti.Manifold.riemannianExp I M q (t • PaperLib.Manifold.minGeodesicLog I q m) := by
          simp only [F, x_of, zero_smul, TauCeti.Manifold.riemannianExp_zero, hΦq_symm]
      _ = PaperLib.Manifold.minGeodesic I q m t := by
          rw [TauCeti.Manifold.riemannianExp_smul, PaperLib.Manifold.minGeodesic_def]
      _ = PaperLib.Manifold.minGeodesic I m q (1 - t) :=
          PaperLib.Manifold.minGeodesic_symm (hM.hasUniqueMinGeodesic m q) t
  have hvel1 : HEq (TauCeti.Manifold.curveVelocity I (F 0) 1)
      (-PaperLib.Manifold.minGeodesicLog I m q) := by
    let φ : ℝ → ℝ := fun t ↦ (-1 : ℝ) * t + 1
    have hF0_φ : F 0 = PaperLib.Manifold.minGeodesic I m q ∘ φ := by
      ext t
      rw [hF0_rev]
      dsimp only [Function.comp_apply, φ]
      ring_nf
    have hφ1 : HasDerivAt φ (-1) 1 := by
      simpa only [φ, neg_mul, one_mul] using
        ((hasDerivAt_id' (1 : ℝ)).const_mul (-1 : ℝ)).add_const (1 : ℝ)
    have hgeo := PaperLib.Manifold.isGeodesicCurve_minGeodesic (I := I) m q
    have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I (PaperLib.Manifold.minGeodesic I m q) (φ 1) :=
      hgeo.contMDiff_infty.contMDiffAt.mdifferentiableAt (by simp)
    have hcomp : TauCeti.Manifold.curveVelocity I (PaperLib.Manifold.minGeodesic I m q ∘ φ) 1 =
        (-1 : ℝ) • TauCeti.Manifold.curveVelocity I (PaperLib.Manifold.minGeodesic I m q) (φ 1) :=
      TauCeti.Manifold.curveVelocity_comp hφ1 hdiff
    have hfrom := TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic_univ (I := I) m
      (PaperLib.Manifold.minGeodesicLog I m q)
    have hvel0 : HEq (TauCeti.Manifold.curveVelocity I (PaperLib.Manifold.minGeodesic I m q) 0)
        (PaperLib.Manifold.minGeodesicLog I m q) := by
      have htot := hfrom.initial_eq
      rw [TauCeti.Manifold.curveVelocityWithin_univ, ← PaperLib.Manifold.minGeodesic_def] at htot
      exact (TotalSpace.ext_iff.mp htot).2
    have hφ1_val : φ 1 = 0 := by simp [φ]
    have h_eq : TauCeti.Manifold.curveVelocity I (F 0) 1 =
        TauCeti.Manifold.curveVelocity I (PaperLib.Manifold.minGeodesic I m q ∘ φ) 1 := by
      rw [hF0_φ]
    rw [h_eq, hcomp, neg_one_smul]
    have h0 : HEq (-TauCeti.Manifold.curveVelocity I (PaperLib.Manifold.minGeodesic I m q) (φ 1))
        (-TauCeti.Manifold.curveVelocity I (PaperLib.Manifold.minGeodesic I m q) 0) := by
      rw [hφ1_val]
    exact h0.trans (heq_neg_of_eq (PaperLib.Manifold.minGeodesic_zero m q) hvel0)
  have hinner_b :
      inner ℝ (TauCeti.Manifold.variationField I F 1) (TauCeti.Manifold.curveVelocity I (F 0) 1) =
        -inner ℝ u (PaperLib.Manifold.minGeodesicLog I m q) := by
    rw [inner_eq_of_eq hF0_1_eq hvar1 hvel1, inner_neg_right]
  have hderiv_half :
      HasDerivAt (fun s ↦ dist (x_of s) q ^ 2 / 2)
        (-inner ℝ u (PaperLib.Manifold.minGeodesicLog I m q)) 0 := by
    have h1 := hF_deriv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (henergy_eq s).symm)
    have hzero_int :
        (∫ t in (0 : ℝ)..1,
          inner ℝ (TauCeti.Manifold.variationField I F t)
            (CovariantDerivative.acceleration
              (CovariantDerivative.leviCivitaConnection I M) (F 0) t)) = 0 := by
      rw [intervalIntegral.integral_congr fun t ht ↦ by rw [hF_acc t ht, inner_zero_right]]
      simp
    rw [hF_left, inner_zero_left, hzero_int, hinner_b, sub_zero, sub_zero] at h1
    exact h1
  refine ((hderiv_half.const_mul (2 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)).congr_deriv (by ring)
  dsimp only [x_of]
  ring

/-- **First-order optimality condition for weighted Fréchet means** on Hadamard manifolds: if $m$
is a weighted Fréchet mean of $z$ with weights $w$, then
$\sum_j w_j \log_m(z_j) = 0$. -/
theorem sum_smul_minGeodesicLog_eq_zero_of_isWeightedFrechetMean
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ}
    {w : Fin n → ℝ} {z : Fin n → M} {m : M} (hm : IsWeightedFrechetMean w z m) :
    ∑ j, w j • PaperLib.Manifold.minGeodesicLog I m (z j) = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  set g : TangentSpace I m := ∑ j, w j • PaperLib.Manifold.minGeodesicLog I m (z j)
  have hmin : IsLocalMin
      (fun s : ℝ ↦ weightedFrechetEnergy w z (TauCeti.Manifold.riemannianExp I M m (s • g))) 0 :=
    Eventually.of_forall fun s ↦ by
      simpa only [zero_smul, TauCeti.Manifold.riemannianExp_zero] using
        hm (TauCeti.Manifold.riemannianExp I M m (s • g))
  have hderiv :
      HasDerivAt
        (fun s : ℝ ↦ weightedFrechetEnergy w z (TauCeti.Manifold.riemannianExp I M m (s • g)))
        (-2 * inner ℝ g g) 0 := by
    have hsum :
        HasDerivAt
          (fun s : ℝ ↦
            ∑ j, w j * dist (TauCeti.Manifold.riemannianExp I M m (s • g)) (z j) ^ 2)
          (∑ j, w j * (-2 * inner ℝ g (PaperLib.Manifold.minGeodesicLog I m (z j)))) 0 :=
      (HasDerivAt.sum fun j _ ↦
        (hasDerivAt_dist_sq_riemannianExp_smul hM m (z j) g).const_mul (w j)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp only [Finset.sum_apply])
    refine hsum.congr_deriv ?_
    simp only [g, inner_sum, inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h0 : (-2 : ℝ) * inner ℝ g g = 0 := hmin.hasDerivAt_eq_zero hderiv
  linarith

/-- **Sturm's Jensen inequality** (Sturm 2003, Theorem 6.2): for a geodesically convex
function $f : M \to \mathbb{R}$ on a Hadamard manifold and convex weights $w$,
$f(\mathrm{mean}_w(z)) \le \sum_j w_j f(z_j)$. -/
theorem le_sum_mul_of_geodesicallyConvex
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {f : M → ℝ}
    (hf_conv : ∀ ⦃γ : ℝ → M⦄ ⦃a b : M⦄, TauCeti.IsGeodesicSegment γ a b →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f (γ t) ≤ (1 - t) * f a + t * f b)
    {w : Fin n → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (z : Fin n → M) :
    f (weightedFrechetMean w z) ≤ ∑ j, w j * f (z j) := by
  have _ := hM.complete
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace I
  let _ := hM.toIsCATZeroSpace
  have hf_cont : Continuous f := RiemannianGeometry.continuous_of_geodesicallyConvex hM hf_conv
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let E_epi : Set (WithLp 2 (M × ℝ)) := {p | f p.fst ≤ p.snd}
  have hfst_cont : Continuous (fun p : WithLp 2 (M × ℝ) ↦ p.fst) :=
    continuous_fst.comp (WithLp.homeomorphProd 2 M ℝ).continuous
  have hsnd_cont : Continuous (fun p : WithLp 2 (M × ℝ) ↦ p.snd) :=
    continuous_snd.comp (WithLp.homeomorphProd 2 M ℝ).continuous
  have hE_closed : IsClosed E_epi := isClosed_le (hf_cont.comp hfst_cont) hsnd_cont
  have hE_conv : Metric.IsGeodesicallyConvex E_epi := by
    rw [Metric.isGeodesicallyConvex_iff]
    intro γ a b hγ ha hb t ht
    obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a.fst b.fst
    obtain ⟨γ₂, hγ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a.snd b.snd
    let η : ℝ → WithLp 2 (M × ℝ) := fun s ↦ WithLp.toLp 2 (γ₁ s, γ₂ s)
    have hη : TauCeti.IsGeodesicSegment η a b := by
      refine ⟨WithLp.ofLp_injective 2 (Prod.ext hγ₁.source hγ₂.source),
        WithLp.ofLp_injective 2 (Prod.ext hγ₁.target hγ₂.target), fun s hs r hr ↦ ?_⟩
      set ps : WithLp 2 (M × ℝ) := η s
      set pr : WithLp 2 (M × ℝ) := η r
      have hsq : dist ps pr ^ 2 = (|s - r| * dist a b) ^ 2 := by
        rw [PaperLib.WithLp.prod_dist_sq_eq, mul_pow, PaperLib.WithLp.prod_dist_sq_eq]
        change dist (γ₁ s) (γ₁ r) ^ 2 + dist (γ₂ s) (γ₂ r) ^ 2 = _
        rw [hγ₁.dist_eq s hs r hr, hγ₂.dist_eq s hs r hr]
        ring
      nlinarith [dist_nonneg (x := ps) (y := pr),
        mul_nonneg (abs_nonneg (s - r)) (dist_nonneg (x := a) (y := b))]
    have hγt : γ t = η t := hγ.eqOn hη ht
    have hγ₂_line : γ₂ t = (1 - t) * a.snd + t * b.snd := by
      rw [hγ₂.eq_lineMap ht, AffineMap.lineMap_apply_ring']
      ring
    change f (γ t).fst ≤ (γ t).snd
    rw [hγt]
    change f (γ₁ t) ≤ γ₂ t
    rw [hγ₂_line]
    calc f (γ₁ t) ≤ (1 - t) * f a.fst + t * f b.fst := hf_conv hγ₁ t ht
      _ ≤ (1 - t) * a.snd + t * b.snd := by
          gcongr
          · exact sub_nonneg.mpr ht.2
          · exact ha
          · exact ht.1
          · exact hb
  let Z : Fin n → WithLp 2 (M × ℝ) := fun j ↦ WithLp.toLp 2 (z j, f (z j))
  have hZ_mem : ∀ j, Z j ∈ E_epi := fun j ↦ by
    change f (z j) ≤ f (z j)
    exact le_rfl
  let m₁ := weightedFrechetMean w z
  let m₂ := ∑ j, w j * f (z j)
  have hm₁ : IsWeightedFrechetMean w z m₁ :=
    isWeightedFrechetMean_weightedFrechetMean hM hw_nonneg hw_sum z
  have hm₂ : IsWeightedFrechetMean w (fun j ↦ f (z j)) m₂ := by
    intro x₂
    have hquad (y : ℝ) : weightedFrechetEnergy w (fun j ↦ f (z j)) y =
        (y - m₂) ^ 2 + ((∑ j, w j * f (z j) ^ 2) - m₂ ^ 2) := by
      rw [weightedFrechetEnergy_def]
      simp only [Real.dist_eq, sq_abs]
      calc ∑ j, w j * (y - f (z j)) ^ 2
          = ∑ j, (w j * y ^ 2 - 2 * y * (w j * f (z j)) + w j * f (z j) ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j, w j) * y ^ 2 - 2 * y * (∑ j, w j * f (z j)) + ∑ j, w j * f (z j) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
              ← Finset.mul_sum]
        _ = (y - m₂) ^ 2 + ((∑ j, w j * f (z j) ^ 2) - m₂ ^ 2) := by
            rw [hw_sum, one_mul]
            change y ^ 2 - 2 * y * m₂ + ∑ j, w j * f (z j) ^ 2 = _
            ring
    rw [hquad m₂, hquad x₂, sub_self, zero_pow two_ne_zero, zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hm_prod : IsWeightedFrechetMean w Z (WithLp.toLp 2 (m₁, m₂)) := by
    intro p
    have hsplit (q : WithLp 2 (M × ℝ)) :
        weightedFrechetEnergy w Z q =
          weightedFrechetEnergy w z q.fst + weightedFrechetEnergy w (fun j ↦ f (z j)) q.snd := by
      rw [weightedFrechetEnergy_def, weightedFrechetEnergy_def, weightedFrechetEnergy_def,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PaperLib.WithLp.prod_dist_sq_eq, mul_add]
      rfl
    rw [hsplit (WithLp.toLp 2 (m₁, m₂)), hsplit p]
    exact add_le_add (hm₁ p.fst) (hm₂ p.snd)
  have hm_eq : WithLp.toLp 2 (m₁, m₂) = weightedFrechetMean w Z :=
    eq_weightedFrechetMean_of_isWeightedFrechetMean_catZero hw_nonneg hw_sum hm_prod
  have hmem := weightedFrechetMean_mem_catZero hw_nonneg hw_sum hE_closed hE_conv hZ_mem
  rw [← hm_eq] at hmem
  exact hmem

end HadamardFrechet

/-! ### 3. Fréchet Variance and Chen–Sun Variance Contraction -/

section FrechetVariance

variable {X : Type*} [Dist X]

/-- The **equal-weight Fréchet mean** of $z : \mathrm{Fin}\, n \to X$. -/
def frechetMean {n : ℕ} [NeZero n] (z : Fin n → X) : X :=
  weightedFrechetMean (fun _ ↦ (n : ℝ)⁻¹) z

/-- Definitional unfolding identity for `Optimization.frechetMean`. -/
theorem frechetMean_def {n : ℕ} [NeZero n] (z : Fin n → X) :
    frechetMean z = weightedFrechetMean (fun _ ↦ (n : ℝ)⁻¹) z := by
  rw [frechetMean]

/-- The **Fréchet variance** $\frac{1}{n} \sum_i d(\bar z, z_i)^2$ of $z : \mathrm{Fin}\, n \to X$,
where $\bar z = \mathrm{frechetMean}\, z$. -/
def frechetVariance {n : ℕ} [NeZero n] (z : Fin n → X) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, dist (frechetMean z) (z i) ^ 2

/-- Definitional unfolding identity for `Optimization.frechetVariance`. -/
theorem frechetVariance_def {n : ℕ} [NeZero n] (z : Fin n → X) :
    frechetVariance z = (n : ℝ)⁻¹ * ∑ i, dist (frechetMean z) (z i) ^ 2 := by
  rw [frechetVariance]

end FrechetVariance

section SpectralGap

private theorem norm_toEuclideanLin_le_of_doublyStochastic {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖W.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h_row : ∀ i : Fin n,
      ‖(W.toEuclideanLin v) i‖ ^ 2 ≤ ∑ j : Fin n, W i j * ‖v j‖ ^ 2 := by
    intro i
    set a : ℝ := ∑ j : Fin n, W i j * v j
    have ha_eq : (W.toEuclideanLin v) i = a := by
      change Matrix.mulVec W v.ofLp i = a
      simp only [Matrix.mulVec_apply, a]
      rfl
    have hnonneg : 0 ≤ ∑ j : Fin n, W i j * (v j - a) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hW) (sq_nonneg _)
    have hexp : ∑ j : Fin n, W i j * (v j - a) ^ 2 =
        (∑ j : Fin n, W i j * v j ^ 2) - a ^ 2 := by
      calc ∑ j, W i j * (v j - a) ^ 2
          = (∑ j, W i j * v j ^ 2) - 2 * a * (∑ j, W i j * v j) + (∑ j, W i j) * a ^ 2 := by
            simp only [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.sum_mul, Finset.mul_sum]
            congr 1; congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j, W i j * v j ^ 2) - a ^ 2 := by
            rw [sum_row_of_mem_doublyStochastic hW i, one_mul]
            change (∑ j, W i j * v j ^ 2) - 2 * a * a + a ^ 2 = _
            ring
    rw [ha_eq, Real.norm_eq_abs, sq_abs]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  calc ∑ i, ‖(W.toEuclideanLin v) i‖ ^ 2
      ≤ ∑ i, ∑ j, W i j * ‖v j‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ h_row i
    _ = ∑ j, (∑ i, W i j) * ‖v j‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    _ = ∑ j, ‖v j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [sum_col_of_mem_doublyStochastic hW j, one_mul]

private theorem norm_toEuclideanLin_sq_le_singularValue_one_sq {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW_symm : W.IsSymm)
    (hW_ds : W ∈ doublyStochastic ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n))
    (hu_sum : ∑ j, u j = 0) :
    ‖W.toEuclideanLin u‖ ^ 2 ≤ ((Matrix.toEuclideanLin W).singularValues 1) ^ 2 * ‖u‖ ^ 2 := by
  by_cases hn2 : 2 ≤ n
  · by_cases hu0 : u = 0
    · simp [hu0]
    · set T := W.toEuclideanLin
      have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn2)
      have hT_symm : T.IsSymmetric :=
        Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hW_symm)
      set G := LinearMap.adjoint T ∘ₗ T
      have hG_symm : G.IsSymmetric := T.isSymmetric_adjoint_comp_self
      have hG_inner (x : EuclideanSpace ℝ (Fin n)) : RCLike.re ⟪G x, x⟫_ℝ = ‖T x‖ ^ 2 := by
        change inner ℝ ((LinearMap.adjoint T) (T x)) x = ‖T x‖ ^ 2
        rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      set e₀ : EuclideanSpace ℝ (Fin n) := (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [e₀, PiLp.smul_apply, smul_eq_mul, mul_one, Real.norm_eq_abs,
          sq_abs, inv_pow, Real.sq_sqrt hn_pos.le, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ hn_pos.ne'
      have he₀_norm : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀]
      have hTe₀ : T e₀ = e₀ := by
        ext i
        change ∑ j, W i j * e₀.ofLp j = e₀.ofLp i
        simp only [e₀, PiLp.smul_apply, smul_eq_mul, mul_one]
        rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hW_ds i, one_mul]
      set e₁ : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
      have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
      have he₁_norm : ‖e₁‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
          inv_mul_cancel₀ hu_norm]
      have he₀_u : inner ℝ e₀ u = 0 := by
        rw [PiLp.inner_apply]
        simp only [e₀, PiLp.smul_apply, smul_eq_mul, mul_one,
          RCLike.inner_apply, conj_trivial]
        rw [← Finset.sum_mul, hu_sum, zero_mul]
      have he₀_e₁ : inner ℝ e₀ e₁ = 0 := by
        rw [inner_smul_right, he₀_u, mul_zero]
      have horth : Orthonormal ℝ ![e₀, e₁] := by
        rw [orthonormal_iff_ite]
        intro i j
        fin_cases i <;> fin_cases j <;> simp [he₀_norm, he₁_norm, he₀_e₁, real_inner_comm]
      let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
        Submodule.span ℝ (Set.range ![e₀, e₁])
      have hrange : Set.range ![e₀, e₁] = {e₀, e₁} := by
        ext z
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      have hV_dim : Module.finrank ℝ V = (⟨1, hn2⟩ : Fin n).val + 1 := by
        rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]
      obtain ⟨x, hxV, hx_norm, hx_le⟩ :=
        hG_symm.exists_unit_vector_re_inner_le_eigenvalue hn ⟨1, hn2⟩ V hV_dim
      have hxV' : x ∈ Submodule.span ℝ ({e₀, e₁} : Set (EuclideanSpace ℝ (Fin n))) := by
        simpa only [V, hrange] using hxV
      obtain ⟨c0, c1, rfl⟩ := Submodule.mem_span_pair.mp hxV'
      have hc_sq : c0 ^ 2 + c1 ^ 2 = 1 := by
        have h1 : ‖c0 • e₀ + c1 • e₁‖ ^ 2 = 1 := by rw [hx_norm, one_pow]
        have hn0 : ‖c0 • e₀‖ = |c0| := by
          rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
        have hn1 : ‖c1 • e₁‖ = |c1| := by
          rw [norm_smul, he₁_norm, mul_one, Real.norm_eq_abs]
        rw [norm_add_sq_real, hn0, hn1, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
          he₀_e₁, mul_zero, mul_zero, mul_zero, add_zero] at h1
        exact h1
      have he₀_Te₁ : inner ℝ e₀ (T e₁) = 0 := by
        rw [← hT_symm e₀ e₁, hTe₀, he₀_e₁]
      have hTx_sq : ‖T (c0 • e₀ + c1 • e₁)‖ ^ 2 = c0 ^ 2 + c1 ^ 2 * ‖T e₁‖ ^ 2 := by
        have hTlin : T (c0 • e₀ + c1 • e₁) = c0 • e₀ + c1 • T e₁ := by
          rw [map_add, show T (c0 • e₀) = c0 • T e₀ from map_smul T c0 e₀,
            show T (c1 • e₁) = c1 • T e₁ from map_smul T c1 e₁, hTe₀]
        have hn0 : ‖c0 • e₀‖ = |c0| := by
          rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
        have hn1 : ‖c1 • T e₁‖ = |c1| * ‖T e₁‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        rw [hTlin, norm_add_sq_real, hn0, hn1, sq_abs, mul_pow, sq_abs, inner_smul_left,
          inner_smul_right, he₀_Te₁, mul_zero, mul_zero, mul_zero, add_zero]
      have hTe₁_le : ‖T e₁‖ ^ 2 ≤ 1 := by
        calc ‖T e₁‖ ^ 2 ≤ ‖e₁‖ ^ 2 := norm_toEuclideanLin_le_of_doublyStochastic hW_ds e₁
          _ = 1 := by rw [he₁_norm, one_pow]
      have hTe₁_bound : ‖T e₁‖ ^ 2 ≤ (T.singularValues 1) ^ 2 := by
        have h1 : ‖T e₁‖ ^ 2 = (c0 ^ 2 + c1 ^ 2) * ‖T e₁‖ ^ 2 := by rw [hc_sq, one_mul]
        have h2 : c0 ^ 2 * ‖T e₁‖ ^ 2 ≤ c0 ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hTe₁_le (sq_nonneg _)
        have h3 : ‖T e₁‖ ^ 2 ≤ RCLike.re ⟪G (c0 • e₀ + c1 • e₁), c0 • e₀ + c1 • e₁⟫_ℝ := by
          rw [hG_inner, hTx_sq]
          linarith
        have h4 : hG_symm.eigenvalues hn ⟨1, hn2⟩ = (T.singularValues 1) ^ 2 := by
          exact (T.sq_singularValues_fin hn ⟨1, hn2⟩).symm
        exact h3.trans (hx_le.trans_eq h4)
      have hTu : ‖T u‖ ^ 2 = ‖u‖ ^ 2 * ‖T e₁‖ ^ 2 := by
        have hu_eq : u = ‖u‖ • e₁ := by simp [e₁, smul_inv_smul₀ hu_norm]
        conv_lhs => rw [hu_eq, map_smul, norm_smul, mul_pow, Real.norm_of_nonneg (norm_nonneg u)]
      rw [hTu, mul_comm]
      exact mul_le_mul_of_nonneg_right hTe₁_bound (sq_nonneg _)
  · have hn_le : n ≤ 1 := by omega
    have hu0 : u = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn_le with rfl | rfl
      · ext i; exact Fin.elim0 i
      · ext i
        fin_cases i
        simpa using hu_sum
    simp [hu0]

end SpectralGap

section VarianceContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- The Fréchet variance of $z : \mathrm{Fin}\, n \to M$ is bounded above by the average squared
distance to any basepoint $p \in M$. -/
theorem frechetVariance_le_average_dist_sq
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    (p : M) (z : Fin n → M) :
    frechetVariance z ≤ (n : ℝ)⁻¹ * ∑ i, dist p (z i) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hw_nonneg : ∀ _ : Fin n, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ ↦ inv_nonneg.mpr hn_pos.le
  have hw_sum : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have hm := isWeightedFrechetMean_weightedFrechetMean hM hw_nonneg hw_sum z p
  simpa only [frechetVariance_def, frechetMean_def, weightedFrechetEnergy_def, ← Finset.mul_sum]
    using hm

/-- **Chen–Sun variance contraction lemma** (Chen & Sun 2024, Lemma 3): on a Hadamard manifold,
if $W$ is a symmetric doubly stochastic $n \times n$ matrix and $x_i$ is the $W_i$-weighted Fréchet
mean of $y_1, \dots, y_n$, then $\mathrm{Var}(x) \le \sigma_2(W)^2\, \mathrm{Var}(y)$, where
$\sigma_2(W) = \sigma_1(W)$ in $0$-based indexing is the second singular value of $W$. -/
theorem frechetVariance_weightedFrechetMean_le_sq_mul
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW_symm : W.IsSymm)
    (hW_ds : W ∈ doublyStochastic ℝ (Fin n)) (y : Fin n → M) :
    frechetVariance (fun i ↦ weightedFrechetMean (fun j ↦ W i j) y) ≤
      ((Matrix.toEuclideanLin W).singularValues 1) ^ 2 * frechetVariance y := by
  set x : Fin n → M := fun i ↦ weightedFrechetMean (fun j ↦ W i j) y
  set p : M := frechetMean y
  set v : Fin n → TangentSpace I p := fun j ↦ PaperLib.Manifold.minGeodesicLog I p (y j)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hv_sum : ∑ j, v j = 0 := by
    have hw_nonneg : ∀ _ : Fin n, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ ↦ inv_nonneg.mpr hn_pos.le
    have hw_sum : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
    have hp_mean : IsWeightedFrechetMean (fun _ : Fin n ↦ (n : ℝ)⁻¹) y p :=
      isWeightedFrechetMean_weightedFrechetMean hM hw_nonneg hw_sum y
    have h0 := sum_smul_minGeodesicLog_eq_zero_of_isWeightedFrechetMean hM hp_mean
    rw [← Finset.smul_sum] at h0
    exact (smul_eq_zero.mp h0).resolve_left (inv_ne_zero hn_pos.ne')
  have hdist_x : ∀ i, dist p (x i) ^ 2 ≤ ‖∑ j, W i j • v j‖ ^ 2 := by
    intro i
    have hw_nonneg : ∀ j, 0 ≤ W i j := fun _ ↦ nonneg_of_mem_doublyStochastic hW_ds
    have hw_sum : ∑ j, W i j = 1 := sum_row_of_mem_doublyStochastic hW_ds i
    have hxi_mean : IsWeightedFrechetMean (fun j ↦ W i j) y (x i) :=
      isWeightedFrechetMean_weightedFrechetMean hM hw_nonneg hw_sum y
    have hsturm := weightedFrechetEnergy_ge_add_dist_sq hM hw_nonneg hw_sum hxi_mean p
    have hcos : ∀ j, dist p (x i) ^ 2 + dist p (y j) ^ 2 -
        2 * inner ℝ (PaperLib.Manifold.minGeodesicLog I p (x i)) (v j) ≤ dist (x i) (y j) ^ 2 :=
      fun j ↦ hM.dist_sq_ge_add_sub_two_inner_minGeodesicLog p (x i) (y j)
    have hcos_sum :
        dist p (x i) ^ 2 + weightedFrechetEnergy (fun j ↦ W i j) y p -
          2 * inner ℝ (PaperLib.Manifold.minGeodesicLog I p (x i)) (∑ j, W i j • v j) ≤
          weightedFrechetEnergy (fun j ↦ W i j) y (x i) := by
      calc dist p (x i) ^ 2 + weightedFrechetEnergy (fun j ↦ W i j) y p -
              2 * inner ℝ (PaperLib.Manifold.minGeodesicLog I p (x i)) (∑ j, W i j • v j)
          = ∑ j, W i j * (dist p (x i) ^ 2 + dist p (y j) ^ 2 -
              2 * inner ℝ (PaperLib.Manifold.minGeodesicLog I p (x i)) (v j)) := by
            simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.sum_mul, hw_sum, one_mul, inner_sum, inner_smul_right,
              Finset.mul_sum, weightedFrechetEnergy_def]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ j, W i j * dist (x i) (y j) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcos j) (hw_nonneg j)
        _ = weightedFrechetEnergy (fun j ↦ W i j) y (x i) := rfl
    rw [dist_comm (x i) p] at hsturm
    have hinner_le :
        dist p (x i) ^ 2 ≤
          inner ℝ (PaperLib.Manifold.minGeodesicLog I p (x i)) (∑ j, W i j • v j) := by linarith
    have hcs := real_inner_le_norm (PaperLib.Manifold.minGeodesicLog I p (x i)) (∑ j, W i j • v j)
    rw [PaperLib.Manifold.norm_minGeodesicLog (hM.hasUniqueMinGeodesic p (x i))] at hcs
    have hprod : dist p (x i) ^ 2 ≤ dist p (x i) * ‖∑ j, W i j • v j‖ := hinner_le.trans hcs
    rcases (dist_nonneg (x := p) (y := x i)).eq_or_lt with hd0 | hdpos
    · rw [← hd0, zero_pow two_ne_zero]
      exact sq_nonneg _
    · have hle : dist p (x i) ≤ ‖∑ j, W i j • v j‖ := by nlinarith
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hdpos.le, abs_norm]; exact hle)
  set b := stdOrthonormalBasis ℝ (TangentSpace I p)
  have hspec_coord : ∀ k,
      ∑ i, inner ℝ (b k) (∑ j, W i j • v j) ^ 2 ≤
        ((Matrix.toEuclideanLin W).singularValues 1) ^ 2 * ∑ j, inner ℝ (b k) (v j) ^ 2 := by
    intro k
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ inner ℝ (b k) (v j))
    have hu_sum : ∑ j, u j = 0 := by
      simp only [u, ← inner_sum, hv_sum, inner_zero_right]
    have hbound := norm_toEuclideanLin_sq_le_singularValue_one_sq hW_symm hW_ds u hu_sum
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hbound
    have hL : ∀ i, ‖(Matrix.toEuclideanLin W) u i‖ ^ 2 = inner ℝ (b k) (∑ j, W i j • v j) ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      change ∑ j, W i j * inner ℝ (b k) (v j) = inner ℝ (b k) (∑ j, W i j • v j)
      simp only [inner_sum, inner_smul_right]
    have hR : ∀ j, ‖u j‖ ^ 2 = inner ℝ (b k) (v j) ^ 2 := fun j ↦ by
      rw [Real.norm_eq_abs, sq_abs]
    simpa only [hL, hR] using hbound
  have hnorm_sum :
      ∑ i, ‖∑ j, W i j • v j‖ ^ 2 ≤
        ((Matrix.toEuclideanLin W).singularValues 1) ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
    have hparseval (wvec : TangentSpace I p) :
        ∑ k, inner ℝ (b k) wvec ^ 2 = ‖wvec‖ ^ 2 := by
      have hp := b.sum_sq_norm_inner_right wvec
      simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using hp
    calc ∑ i, ‖∑ j, W i j • v j‖ ^ 2
        = ∑ i, ∑ k, inner ℝ (b k) (∑ j, W i j • v j) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (hparseval _).symm
      _ = ∑ k, ∑ i, inner ℝ (b k) (∑ j, W i j • v j) ^ 2 := Finset.sum_comm
      _ ≤ ∑ k, ((Matrix.toEuclideanLin W).singularValues 1) ^ 2 *
            ∑ j, inner ℝ (b k) (v j) ^ 2 := Finset.sum_le_sum fun k _ ↦ hspec_coord k
      _ = ((Matrix.toEuclideanLin W).singularValues 1) ^ 2 *
            ∑ k, ∑ j, inner ℝ (b k) (v j) ^ 2 := by rw [← Finset.mul_sum]
      _ = ((Matrix.toEuclideanLin W).singularValues 1) ^ 2 *
            ∑ j, ∑ k, inner ℝ (b k) (v j) ^ 2 := by rw [Finset.sum_comm]
      _ = ((Matrix.toEuclideanLin W).singularValues 1) ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ hparseval _
  have hv_norm : ∑ j, ‖v j‖ ^ 2 = ∑ j, dist p (y j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [PaperLib.Manifold.norm_minGeodesicLog (hM.hasUniqueMinGeodesic p (y j))]
  calc frechetVariance x
      ≤ (n : ℝ)⁻¹ * ∑ i, dist p (x i) ^ 2 := frechetVariance_le_average_dist_sq hM p x
    _ ≤ (n : ℝ)⁻¹ * ∑ i, ‖∑ j, W i j • v j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdist_x i) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * (((Matrix.toEuclideanLin W).singularValues 1) ^ 2 * ∑ j, ‖v j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hn_pos.le)
    _ = ((Matrix.toEuclideanLin W).singularValues 1) ^ 2 * frechetVariance y := by
        rw [hv_norm, frechetVariance_def]
        ring

end VarianceContraction

/-! ### 4. Non-Vacuity Witnesses on Euclidean Model Space -/

section EuclideanWitnesses

private theorem scaledBusemann_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (y : F)
    (v : TangentSpace 𝓘(ℝ, F) y) (x : F) :
    RiemannianGeometry.scaledBusemann 𝓘(ℝ, F) y v x =
      inner ℝ (NormedSpace.fromTangentSpace y v) (x - y) := by
  classical
  by_cases hv : v = 0
  · subst hv
    rw [RiemannianGeometry.scaledBusemann_zero, map_zero, inner_zero_left]
  · set v' : F := NormedSpace.fromTangentSpace y v
    have hv' : v' ≠ 0 := by
      intro h0
      exact hv ((NormedSpace.fromTangentSpace y).injective (h0.trans (map_zero _).symm))
    have hnorm_eq : ‖v‖ = ‖v'‖ := norm_tangentSpace_vectorSpace
    set u : F := ‖v'‖⁻¹ • v'
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v')),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]
    have hray : ∀ t : ℝ, RiemannianGeometry.geodesicRay 𝓘(ℝ, F) y (-v) t = y - t • u := fun t ↦ by
      rw [RiemannianGeometry.geodesicRay_def, TauCeti.Manifold.riemannianExp_model_space, map_smul,
        map_smul, map_neg, norm_neg, hnorm_eq, sub_eq_add_neg, ← smul_neg, smul_neg]
    set a : F := x - y
    set c : ℝ := inner ℝ a u
    have hlim : Tendsto (fun t : ℝ ↦ dist x (RiemannianGeometry.geodesicRay 𝓘(ℝ, F) y (-v) t) - t)
        atTop (𝓝 c) := by
      have hid : ∀ᶠ t : ℝ in atTop,
          dist x (RiemannianGeometry.geodesicRay 𝓘(ℝ, F) y (-v) t) - t =
            (‖a‖ ^ 2 / t + 2 * c) / (‖t⁻¹ • a + u‖ + 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [hray t, dist_eq_norm, show x - (y - t • u) = a + t • u by simp [a]; abel]
        have hsum_pos : 0 < ‖a + t • u‖ + t := add_pos_of_nonneg_of_pos (norm_nonneg _) ht
        have hden_pos : 0 < ‖t⁻¹ • a + u‖ + 1 := by positivity
        have h_mul : (‖a + t • u‖ - t) * (‖a + t • u‖ + t) = ‖a‖ ^ 2 + 2 * t * c := by
          rw [mul_comm, ← sq_sub_sq, norm_add_sq_real, norm_smul, hu_norm, mul_one,
            Real.norm_of_nonneg ht.le, inner_smul_right]
          change ‖a‖ ^ 2 + 2 * (t * c) + t ^ 2 - t ^ 2 = ‖a‖ ^ 2 + 2 * t * c
          ring
        have hscale : ‖a + t • u‖ = t * ‖t⁻¹ • a + u‖ := by
          have hvec : a + t • u = t • (t⁻¹ • a + u) := by
            rw [smul_add, smul_inv_smul₀ ht.ne']
          rw [hvec, norm_smul, Real.norm_of_nonneg ht.le]
        rw [eq_div_iff hden_pos.ne']
        have hdiv : ‖a + t • u‖ - t = (‖a‖ ^ 2 + 2 * t * c) / (‖a + t • u‖ + t) :=
          (eq_div_iff hsum_pos.ne').mpr h_mul
        rw [hdiv, hscale]
        field_simp [ht.ne', hden_pos.ne']
      have hnum : Tendsto (fun t : ℝ ↦ ‖a‖ ^ 2 / t + 2 * c) atTop (𝓝 (0 + 2 * c)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
      have hden_vec : Tendsto (fun t : ℝ ↦ t⁻¹ • a + u) atTop (𝓝 (0 + u)) := by
        have h0 : Tendsto (fun t : ℝ ↦ t⁻¹ • a) atTop (𝓝 ((0 : ℝ) • a)) :=
          tendsto_inv_atTop_zero.smul_const a
        rw [zero_smul] at h0
        exact h0.add tendsto_const_nhds
      have hden : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • a + u‖ + 1) atTop (𝓝 (‖u‖ + 1)) := by
        simpa only [zero_add] using hden_vec.norm.add tendsto_const_nhds
      have hlim' : Tendsto (fun t : ℝ ↦ (‖a‖ ^ 2 / t + 2 * c) / (‖t⁻¹ • a + u‖ + 1))
          atTop (𝓝 ((0 + 2 * c) / (‖u‖ + 1))) :=
        hnum.div hden (by rw [hu_norm]; norm_num)
      rw [hu_norm, show (0 + 2 * c) / (1 + 1) = c by ring] at hlim'
      exact hlim'.congr' (EventuallyEq.symm hid)
    have hM_euc := RiemannianGeometry.isHadamardManifold_model_space F
    have hbus : Metric.busemannRay (RiemannianGeometry.geodesicRay 𝓘(ℝ, F) y (-v)) x = c :=
      tendsto_nhds_unique
        (Metric.tendsto_dist_sub_busemannRay
          (RiemannianGeometry.isIsometricRay_geodesicRay hM_euc (neg_ne_zero.mpr hv)) x)
        hlim
    rw [RiemannianGeometry.scaledBusemann_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hv),
      hbus, hnorm_eq]
    change ‖v'‖ * inner ℝ (x - y) (‖v'‖⁻¹ • v') = inner ℝ v' (x - y)
    rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv'), one_mul,
      real_inner_comm]

/-- For every dimension $d$ and basepoint $z \in \mathbb{R}^d$, the distance function
$x \mapsto d(x, z)$ is horospherically convex on the Euclidean model space. -/
theorem isHorosphericallyConvex_dist_model_space (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    IsHorosphericallyConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ dist x z) := by
  rw [isHorosphericallyConvex_iff]
  intro y
  by_cases hy : y = z
  · subst hy
    refine ⟨0, (mem_horosphericalSubdifferential_iff _).mpr fun x ↦ ?_⟩
    rw [RiemannianGeometry.scaledBusemann_zero, dist_self, sub_zero]
    exact dist_nonneg
  · set v' : EuclideanSpace ℝ (Fin d) := ‖y - z‖⁻¹ • (y - z)
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v',
      (mem_horosphericalSubdifferential_iff _).mpr fun x ↦ ?_⟩
    rw [scaledBusemann_model_space, ContinuousLinearEquiv.apply_symm_apply]
    have hyz_ne : ‖y - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
    have hid : inner ℝ (y - z) (x - y) = inner ℝ (y - z) (x - z) - ‖y - z‖ ^ 2 := by
      rw [show x - y = (x - z) - (y - z) by abel, inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs : inner ℝ (y - z) (x - z) ≤ ‖y - z‖ * ‖x - z‖ := real_inner_le_norm (y - z) (x - z)
    have hle : inner ℝ (y - z) (x - y) ≤ ‖y - z‖ * (‖x - z‖ - ‖y - z‖) := by linarith
    calc inner ℝ v' (x - y)
        = ‖y - z‖⁻¹ * inner ℝ (y - z) (x - y) := by simp [v', inner_smul_left]
      _ ≤ ‖y - z‖⁻¹ * (‖y - z‖ * (‖x - z‖ - ‖y - z‖)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (norm_nonneg _))
      _ = dist x z - dist y z := by
          rw [dist_eq_norm, dist_eq_norm, ← mul_assoc, inv_mul_cancel₀ hyz_ne, one_mul]

/-- For every dimension $d$ and basepoint $z \in \mathbb{R}^d$, the half squared distance
$x \mapsto \frac{1}{2} d(x, z)^2$ is $1$-strongly horospherically convex on the Euclidean model
space. -/
theorem isStronglyHorosphericallyConvex_half_dist_sq_model_space
    (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    IsStronglyHorosphericallyConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 1
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * dist x z ^ 2) := by
  rw [isStronglyHorosphericallyConvex_iff]
  refine ⟨one_pos, fun y ↦ ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (y - z), ?_⟩⟩
  rw [mem_strongHorosphericalSubdifferential_iff]
  intro x
  have hexp : TauCeti.Manifold.riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) y
      (-(1 / (1 : ℝ)) • (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (y - z)) = z := by
    rw [TauCeti.Manifold.riemannianExp_model_space, map_smul,
      ContinuousLinearEquiv.apply_symm_apply, div_one, neg_one_smul]
    abel
  have hnorm : ‖(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (y - z)‖ = dist y z := by
    rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply, dist_eq_norm]
  rw [hexp, hnorm, dist_comm z x]
  ring_nf
  exact le_rfl

end EuclideanWitnesses

end Optimization

end
