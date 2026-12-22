module

public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Probability.EmpiricalProcess.DudleyContinuity
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Unit Hypercube CDFs and Continuous $F_\mu$-Pinned Gaussian Bridge Laws

This module develops cumulative distribution functions on the $l$-dimensional unit hypercube
`Cube01 l := Fin l → unitInterval`, $1$-Lipschitz marginal regularity `HasLipschitzCubeMarginals`,
the pinned bridge covariance kernel `pinnedBridgeCov`, existence and uniqueness of the continuous
$F_\mu$-pinned Gaussian bridge probability measure `pinnedBridgeLaw` on `C(Cube01 l, ℝ)` under
bare continuity of `cubeCdf μ` (via Rüschendorf's distributional transform and Dudley sample-path
continuity), and its univariate uniform specialization to the standard Brownian bridge.

## Main declarations

- **Hypercube quadrants, CDFs, marginals, and bridge kernels**:
  `ProbabilityTheory.Cube01`, `ProbabilityTheory.cubeQuadrant`,
  `ProbabilityTheory.cubeQuadrantIndicator`, `ProbabilityTheory.cubeCdf`,
  `ProbabilityTheory.cubeMarginalCdf`, `ProbabilityTheory.cubeMarginalMap`,
  `ProbabilityTheory.cubeMarginalUnitCdf`, `ProbabilityTheory.cubeMarginalUnitCdf_def`,
  `ProbabilityTheory.measurable_cubeCoordReal`, `ProbabilityTheory.isUnitCdf_cubeMarginalUnitCdf`,
  `ProbabilityTheory.cubeMarginalUnitCdf_coe`,
  `ProbabilityTheory.pinnedBridgeCov`, `ProbabilityTheory.covariance_cubeQuadrantIndicator`,
  `ProbabilityTheory.isCovarianceKernel_pinnedBridgeCov`,
  `ProbabilityTheory.HasLipschitzCubeMarginals`,
  `ProbabilityTheory.hasLipschitzCubeMarginals_volume`,
  `ProbabilityTheory.not_hasLipschitzCubeMarginals_dirac_one`.
- **Continuous $F_\mu$-pinned Gaussian bridge law**:
  `ProbabilityTheory.existsUnique_pinnedBridgeLaw`, `ProbabilityTheory.pinnedBridgeLaw`,
  `ProbabilityTheory.isGaussianProcess_eval_pinnedBridgeLaw`,
  `ProbabilityTheory.integral_eval_pinnedBridgeLaw`,
  `ProbabilityTheory.covariance_eval_pinnedBridgeLaw`,
  `ProbabilityTheory.hasLaw_eval_pinnedBridgeLaw`, `ProbabilityTheory.eq_pinnedBridgeLaw_iff`.
- **Univariate uniform Brownian bridge specialization**:
  `ProbabilityTheory.continuousMapCube01OneEquiv`,
  `ProbabilityTheory.map_brownianBridge_one_eq_pinnedBridgeLaw_volume`,
  `ProbabilityTheory.map_continuousMapCube01OneEquiv_pinnedBridgeLaw_volume_eq_stdWienerChord`,
  `ProbabilityTheory.hasLaw_norm_brownianBridge_one_pinnedBridgeLaw_volume`.

## References

* Youri Davydov, Arkady Tempelman, *Randomized limit theorems for stationary ergodic random
  processes and fields*, arXiv:2201.08981 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Unit Hypercube CDFs and Pinned Bridge Covariance Kernels -/

section CubeCdfAndKernel

/-- The $l$-dimensional unit hypercube `[0, 1]^l`, modeled canonically as `Fin l → unitInterval`
with its $L^\infty$ product metric, product lattice, Borel $\sigma$-algebra, and uniform product
Lebesgue probability measure `volume`. -/
abbrev Cube01 (l : ℕ) : Type := Fin l → I

/-- Closed lower quadrant `[0, x] = {z ∈ [0, 1]^l | ∀ r, z r ≤ x r}` in `Cube01 l`. -/
def cubeQuadrant {l : ℕ} (x : Cube01 l) : Set (Cube01 l) :=
  {z : Cube01 l | ∀ r : Fin l, z r ≤ x r}

/-- Definitional unfolding of `cubeQuadrant`. -/
theorem cubeQuadrant_def {l : ℕ} (x : Cube01 l) :
    cubeQuadrant x = {z : Cube01 l | ∀ r : Fin l, z r ≤ x r} := rfl

@[simp, grind =]
theorem mem_cubeQuadrant {l : ℕ} {x z : Cube01 l} :
    z ∈ cubeQuadrant x ↔ ∀ r : Fin l, z r ≤ x r := Iff.rfl

@[simp, grind =]
theorem cubeQuadrant_one {l : ℕ} : cubeQuadrant (1 : Cube01 l) = Set.univ := by
  ext z; simp [unitInterval.le_one']

theorem cubeQuadrant_inf {l : ℕ} (x y : Cube01 l) :
    cubeQuadrant (x ⊓ y) = cubeQuadrant x ∩ cubeQuadrant y := by
  ext z; simp [le_inf_iff, forall_and]

theorem cubeQuadrant_mono {l : ℕ} {x y : Cube01 l} (hxy : x ≤ y) :
    cubeQuadrant x ⊆ cubeQuadrant y :=
  fun _ hz r ↦ (hz r).trans (hxy r)

theorem isClosed_cubeQuadrant {l : ℕ} (x : Cube01 l) : IsClosed (cubeQuadrant x) := by
  rw [cubeQuadrant_def, Set.ofPred_forall]
  exact isClosed_iInter fun r ↦ isClosed_le (continuous_apply r) continuous_const

theorem measurableSet_cubeQuadrant {l : ℕ} (x : Cube01 l) : MeasurableSet (cubeQuadrant x) :=
  (isClosed_cubeQuadrant x).measurableSet

/-- Real-valued indicator function $\mathbf{1}_{[0, x]}(z)$ of the closed lower quadrant
`cubeQuadrant x` on `Cube01 l`. -/
def cubeQuadrantIndicator {l : ℕ} (x z : Cube01 l) : ℝ :=
  (cubeQuadrant x).indicator (fun _ ↦ (1 : ℝ)) z

theorem cubeQuadrantIndicator_def {l : ℕ} (x z : Cube01 l) :
    cubeQuadrantIndicator x z = (cubeQuadrant x).indicator (fun _ ↦ (1 : ℝ)) z := rfl

@[simp, grind =]
theorem cubeQuadrantIndicator_of_mem {l : ℕ} {x z : Cube01 l} (hz : z ∈ cubeQuadrant x) :
    cubeQuadrantIndicator x z = 1 := by
  simp [cubeQuadrantIndicator, hz]

@[simp, grind =]
theorem cubeQuadrantIndicator_of_notMem {l : ℕ} {x z : Cube01 l} (hz : z ∉ cubeQuadrant x) :
    cubeQuadrantIndicator x z = 0 := by
  simp [cubeQuadrantIndicator, hz]

@[fun_prop]
theorem measurable_cubeQuadrantIndicator {l : ℕ} (x : Cube01 l) :
    Measurable (cubeQuadrantIndicator x) :=
  measurable_const.indicator (measurableSet_cubeQuadrant x)

theorem cubeQuadrantIndicator_nonneg {l : ℕ} (x z : Cube01 l) :
    0 ≤ cubeQuadrantIndicator x z := by
  by_cases hz : z ∈ cubeQuadrant x <;> simp [hz]

theorem cubeQuadrantIndicator_le_one {l : ℕ} (x z : Cube01 l) :
    cubeQuadrantIndicator x z ≤ 1 := by
  by_cases hz : z ∈ cubeQuadrant x <;> simp [hz]

theorem cubeQuadrantIndicator_one {l : ℕ} (z : Cube01 l) :
    cubeQuadrantIndicator (1 : Cube01 l) z = 1 := by
  simp [cubeQuadrantIndicator]

theorem cubeQuadrantIndicator_mul {l : ℕ} (x y z : Cube01 l) :
    cubeQuadrantIndicator x z * cubeQuadrantIndicator y z =
      cubeQuadrantIndicator (x ⊓ y) z := by
  by_cases hx : z ∈ cubeQuadrant x <;> by_cases hy : z ∈ cubeQuadrant y <;>
    simp [cubeQuadrant_inf, hx, hy]

theorem cubeQuadrantIndicator_mono {l : ℕ} {x y : Cube01 l} (hxy : x ≤ y) (z : Cube01 l) :
    cubeQuadrantIndicator x z ≤ cubeQuadrantIndicator y z :=
  Set.indicator_le_indicator_of_subset (cubeQuadrant_mono hxy) (fun _ ↦ zero_le_one) z

theorem memLp_cubeQuadrantIndicator {l : ℕ} (μ : Measure (Cube01 l)) [IsFiniteMeasure μ]
    (x : Cube01 l) (p : ℝ≥0∞) :
    MemLp (cubeQuadrantIndicator x) p μ :=
  MemLp.of_bound (measurable_cubeQuadrantIndicator x).aestronglyMeasurable 1 <|
    ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (cubeQuadrantIndicator_nonneg x z)]
      exact cubeQuadrantIndicator_le_one x z

/-- Cumulative distribution function $F_\mu(x) = \mu_{\mathbb{R}}([0, x])$ of a Borel measure `μ`
on `Cube01 l`. -/
def cubeCdf {l : ℕ} (μ : Measure (Cube01 l)) (x : Cube01 l) : ℝ :=
  μ.real (cubeQuadrant x)

theorem cubeCdf_def {l : ℕ} (μ : Measure (Cube01 l)) (x : Cube01 l) :
    cubeCdf μ x = μ.real (cubeQuadrant x) := rfl

theorem cubeCdf_nonneg {l : ℕ} (μ : Measure (Cube01 l)) (x : Cube01 l) : 0 ≤ cubeCdf μ x :=
  measureReal_nonneg

theorem cubeCdf_le_one {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ]
    (x : Cube01 l) : cubeCdf μ x ≤ 1 :=
  measureReal_le_one

@[simp, grind =]
theorem cubeCdf_one {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ] :
    cubeCdf μ 1 = 1 := by
  simp [cubeCdf]

theorem monotone_cubeCdf {l : ℕ} (μ : Measure (Cube01 l)) [IsFiniteMeasure μ] :
    Monotone (cubeCdf μ) :=
  fun _ _ hxy ↦ measureReal_mono (cubeQuadrant_mono hxy)

theorem integral_cubeQuadrantIndicator {l : ℕ} (μ : Measure (Cube01 l))
    (x : Cube01 l) :
    ∫ z, cubeQuadrantIndicator x z ∂μ = cubeCdf μ x := by
  simp [cubeQuadrantIndicator, integral_indicator_const, measurableSet_cubeQuadrant, cubeCdf]

@[simp, grind =]
theorem cubeCdf_dirac {l : ℕ} (y x : Cube01 l) :
    cubeCdf (Measure.dirac y) x = cubeQuadrantIndicator x y := by
  rw [cubeCdf, measureReal_def, Measure.dirac_apply' y (measurableSet_cubeQuadrant x)]
  by_cases hy : y ∈ cubeQuadrant x <;> simp [hy]

@[simp, grind =]
theorem cubeCdf_volume {l : ℕ} (x : Cube01 l) :
    cubeCdf (volume : Measure (Cube01 l)) x = ∏ r : Fin l, (x r : ℝ) := by
  have hpi : cubeQuadrant x = Set.univ.pi fun r : Fin l ↦ Set.Iic (x r) := by
    ext z; simp [Pi.le_def]
  rw [cubeCdf, measureReal_def, hpi, show (volume : Measure (Cube01 l)) =
      Measure.pi (fun _ : Fin l ↦ (volume : Measure I)) from rfl, Measure.pi_pi]
  simp_rw [_root_.unitInterval.volume_Iic]
  rw [← ENNReal.ofReal_prod_of_nonneg fun r _ ↦ (x r).property.1,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun r _ ↦ (x r).property.1)]

@[fun_prop]
theorem continuous_cubeCdf_volume {l : ℕ} :
    Continuous (cubeCdf (volume : Measure (Cube01 l))) := by
  have heq : cubeCdf (volume : Measure (Cube01 l)) = fun x ↦ ∏ r : Fin l, (x r : ℝ) :=
    funext cubeCdf_volume
  rw [heq]
  fun_prop

/-- The $r$-th one-dimensional marginal distribution function
$F_\mu^{(r)}(t) = \mu_{\mathbb{R}}\{z \in [0, 1]^l \mid z_r \le t\}$ of `μ` on `unitInterval`. -/
def cubeMarginalCdf {l : ℕ} (μ : Measure (Cube01 l)) (r : Fin l) (t : I) : ℝ :=
  cubeCdf μ (Function.update 1 r t)

theorem cubeMarginalCdf_def {l : ℕ} (μ : Measure (Cube01 l)) (r : Fin l) (t : I) :
    cubeMarginalCdf μ r t = cubeCdf μ (Function.update 1 r t) := rfl

theorem cubeQuadrant_update_one {l : ℕ} (r : Fin l) (t : I) :
    cubeQuadrant (Function.update (1 : Cube01 l) r t) = {z : Cube01 l | z r ≤ t} := by
  ext z
  simp only [mem_cubeQuadrant, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ by simpa using h r, fun h i ↦ ?_⟩
  by_cases hir : i = r
  · subst hir; simpa using h
  · simp [Function.update_of_ne hir, unitInterval.le_one']

theorem cubeMarginalCdf_eq_measureReal {l : ℕ} (μ : Measure (Cube01 l)) (r : Fin l) (t : I) :
    cubeMarginalCdf μ r t = μ.real {z : Cube01 l | z r ≤ t} := by
  rw [cubeMarginalCdf, cubeCdf, cubeQuadrant_update_one]

theorem cubeMarginalCdf_mem_Icc {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ]
    (r : Fin l) (t : I) :
    cubeMarginalCdf μ r t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cubeCdf_nonneg μ _, cubeCdf_le_one μ _⟩

@[simp, grind =]
theorem cubeMarginalCdf_one {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ]
    (r : Fin l) :
    cubeMarginalCdf μ r 1 = 1 := by
  simp [cubeMarginalCdf]

theorem monotone_cubeMarginalCdf {l : ℕ} (μ : Measure (Cube01 l)) [IsFiniteMeasure μ]
    (r : Fin l) :
    Monotone (cubeMarginalCdf μ r) :=
  fun _ _ hab ↦ monotone_cubeCdf μ fun i ↦ by
    by_cases hir : i = r
    · subst hir; simpa using hab
    · simp [Function.update_of_ne hir]

theorem continuous_cubeMarginalCdf {l : ℕ} {μ : Measure (Cube01 l)}
    (hcont : Continuous (cubeCdf μ)) (r : Fin l) :
    Continuous (cubeMarginalCdf μ r) :=
  hcont.comp <| continuous_pi fun i ↦ by
    by_cases hir : i = r
    · subst hir; simpa using continuous_id'
    · simpa [Function.update_of_ne hir] using continuous_const

/-- Coordinatewise marginal CDF map $\psi_\mu : [0, 1]^l \to [0, 1]^l$,
$\psi_\mu(x)_r = F_\mu^{(r)}(x_r)$, for a Borel probability measure `μ` on `Cube01 l`. -/
def cubeMarginalMap {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ]
    (x : Cube01 l) : Cube01 l :=
  fun r ↦ ⟨cubeMarginalCdf μ r (x r), cubeMarginalCdf_mem_Icc μ r (x r)⟩

theorem cubeMarginalMap_def {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ]
    (x : Cube01 l) :
    cubeMarginalMap μ x =
      fun r ↦ ⟨cubeMarginalCdf μ r (x r), cubeMarginalCdf_mem_Icc μ r (x r)⟩ := rfl

@[simp, grind =]
theorem cubeMarginalMap_coe_apply {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ]
    (x : Cube01 l) (r : Fin l) :
    (cubeMarginalMap μ x r : ℝ) = cubeMarginalCdf μ r (x r) := rfl

@[simp, grind =]
theorem cubeMarginalMap_one {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ] :
    cubeMarginalMap μ 1 = 1 := by
  ext r; simp

theorem cubeMarginalMap_inf {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ]
    (x y : Cube01 l) :
    cubeMarginalMap μ (x ⊓ y) = cubeMarginalMap μ x ⊓ cubeMarginalMap μ y := by
  ext r
  exact (monotone_cubeMarginalCdf μ r).map_min

theorem continuous_cubeMarginalMap {l : ℕ} {μ : Measure (Cube01 l)} [IsProbabilityMeasure μ]
    (hcont : Continuous (cubeCdf μ)) :
    Continuous (cubeMarginalMap μ) :=
  continuous_pi fun r ↦
    ((continuous_cubeMarginalCdf hcont r).comp (continuous_apply r)).subtype_mk _

/-- Pinned bridge covariance kernel $K_F(x, y) = F(x \wedge y) - F(x) F(y)$ associated with a
function $F : [0, 1]^l \to \mathbb{R}$. -/
def pinnedBridgeCov {l : ℕ} (F : Cube01 l → ℝ) (x y : Cube01 l) : ℝ :=
  F (x ⊓ y) - F x * F y

theorem pinnedBridgeCov_def {l : ℕ} (F : Cube01 l → ℝ) (x y : Cube01 l) :
    pinnedBridgeCov F x y = F (x ⊓ y) - F x * F y := rfl

theorem pinnedBridgeCov_symm {l : ℕ} (F : Cube01 l → ℝ) (x y : Cube01 l) :
    pinnedBridgeCov F x y = pinnedBridgeCov F y x := by
  rw [pinnedBridgeCov, pinnedBridgeCov, inf_comm, mul_comm]

theorem pinnedBridgeCov_self {l : ℕ} (F : Cube01 l → ℝ) (x : Cube01 l) :
    pinnedBridgeCov F x x = F x * (1 - F x) := by
  rw [pinnedBridgeCov, inf_idem]; ring

@[simp, grind =]
theorem pinnedBridgeCov_one_right {l : ℕ} {F : Cube01 l → ℝ} (h1 : F 1 = 1) (x : Cube01 l) :
    pinnedBridgeCov F x 1 = 0 := by
  have hx1 : x ⊓ 1 = x := inf_eq_left.mpr fun _ ↦ unitInterval.le_one'
  rw [pinnedBridgeCov, hx1, h1, mul_one, sub_self]

@[simp, grind =]
theorem pinnedBridgeCov_one_left {l : ℕ} {F : Cube01 l → ℝ} (h1 : F 1 = 1) (y : Cube01 l) :
    pinnedBridgeCov F 1 y = 0 := by
  rw [pinnedBridgeCov_symm, pinnedBridgeCov_one_right h1]

/-- Under any Borel probability measure `μ` on `Cube01 l`, the covariance of quadrant indicators
equals `pinnedBridgeCov (cubeCdf μ) x y`. -/
theorem covariance_cubeQuadrantIndicator {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ]
    (x y : Cube01 l) :
    cov[cubeQuadrantIndicator x, cubeQuadrantIndicator y; μ] =
      pinnedBridgeCov (cubeCdf μ) x y := by
  rw [covariance_eq_sub (memLp_cubeQuadrantIndicator μ x 2) (memLp_cubeQuadrantIndicator μ y 2)]
  simp_rw [Pi.mul_apply, cubeQuadrantIndicator_mul, integral_cubeQuadrantIndicator, pinnedBridgeCov]

/-- For every Borel probability measure `μ` on `Cube01 l`, `pinnedBridgeCov (cubeCdf μ)` is a
positive-semidefinite covariance kernel. -/
theorem isCovarianceKernel_pinnedBridgeCov {l : ℕ} (μ : Measure (Cube01 l))
    [IsProbabilityMeasure μ] :
    IsCovarianceKernel (pinnedBridgeCov (cubeCdf μ)) := by
  have heq : pinnedBridgeCov (cubeCdf μ) =
      fun x y ↦ cov[cubeQuadrantIndicator x, cubeQuadrantIndicator y; μ] := by
    ext x y; exact (covariance_cubeQuadrantIndicator μ x y).symm
  rw [heq]
  exact isCovarianceKernel_covariance μ fun x ↦ memLp_cubeQuadrantIndicator μ x 2

/-- A Borel measure `μ` on `Cube01 l` has **$1$-Lipschitz one-dimensional marginals** if for every
coordinate `r : Fin l` and `a ≤ b` in `unitInterval`, `μ.real {z | a < z r ∧ z r ≤ b} ≤ b - a`. -/
def HasLipschitzCubeMarginals {l : ℕ} (μ : Measure (Cube01 l)) : Prop :=
  ∀ (r : Fin l) {a b : I}, a ≤ b →
    μ.real {z : Cube01 l | a < z r ∧ z r ≤ b} ≤ (b : ℝ) - (a : ℝ)

theorem hasLipschitzCubeMarginals_def {l : ℕ} (μ : Measure (Cube01 l)) :
    HasLipschitzCubeMarginals μ ↔
      ∀ (r : Fin l) {a b : I}, a ≤ b →
        μ.real {z : Cube01 l | a < z r ∧ z r ≤ b} ≤ (b : ℝ) - (a : ℝ) := Iff.rfl

theorem hasLipschitzCubeMarginals_of_uniform_marginals {l : ℕ} {μ : Measure (Cube01 l)}
    [IsFiniteMeasure μ] (hunif : ∀ (r : Fin l) (t : I), cubeMarginalCdf μ r t = (t : ℝ)) :
    HasLipschitzCubeMarginals μ := by
  intro r a b hab
  have hsub : {z : Cube01 l | a < z r ∧ z r ≤ b} =
      {z : Cube01 l | z r ≤ b} \ {z : Cube01 l | z r ≤ a} := by
    ext z; simp [not_le, and_comm]
  have hmono : {z : Cube01 l | z r ≤ a} ⊆ {z : Cube01 l | z r ≤ b} :=
    fun _ hz ↦ hz.trans hab
  have hm_a : MeasurableSet {z : Cube01 l | z r ≤ a} :=
    (isClosed_le (continuous_apply r) continuous_const).measurableSet
  rw [hsub, measureReal_sdiff hmono hm_a, ← cubeMarginalCdf_eq_measureReal,
    ← cubeMarginalCdf_eq_measureReal, hunif r b, hunif r a]

/-- Positive non-vacuity witness: Lebesgue product measure `volume` on `Cube01 l` has $1$-Lipschitz
marginals. -/
theorem hasLipschitzCubeMarginals_volume {l : ℕ} :
    HasLipschitzCubeMarginals (volume : Measure (Cube01 l)) :=
  hasLipschitzCubeMarginals_of_uniform_marginals fun r t ↦ by
    rw [cubeMarginalCdf, cubeCdf_volume]
    have hprod : ∏ i : Fin l, ((Function.update (1 : Cube01 l) r t i) : ℝ) = (t : ℝ) := by
      rw [Finset.prod_eq_single r]
      · simp
      · intro i _ hir; simp [Function.update_of_ne hir]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    exact hprod

/-- Negative non-tautology witness: for `l ≥ 1`, the Dirac point mass at `(1 : Cube01 l)` fails
`HasLipschitzCubeMarginals` because its $1$-dimensional marginals jump by `1` at `1`. -/
theorem not_hasLipschitzCubeMarginals_dirac_one {l : ℕ} (hl : 1 ≤ l) :
    ¬ HasLipschitzCubeMarginals (Measure.dirac (1 : Cube01 l)) := by
  intro h
  let r₀ : Fin l := ⟨0, hl⟩
  let a : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hle : a ≤ (1 : I) := a.property.2
  have hbound := h r₀ hle
  have hmem : (1 : Cube01 l) ∈ {z : Cube01 l | a < z r₀ ∧ z r₀ ≤ 1} := by
    refine ⟨?_, le_rfl⟩
    change (1 / 2 : ℝ) < (1 : ℝ); norm_num
  have hm : MeasurableSet {z : Cube01 l | a < z r₀ ∧ z r₀ ≤ 1} :=
    (measurableSet_lt measurable_const (measurable_pi_apply r₀)).inter
      (measurableSet_le (measurable_pi_apply r₀) measurable_const)
  rw [measureReal_def, Measure.dirac_apply' (1 : Cube01 l) hm, Set.indicator_of_mem hmem] at hbound
  simp only [Pi.one_apply, ENNReal.toReal_one] at hbound
  change (1 : ℝ) ≤ (1 : ℝ) - (1 / 2 : ℝ) at hbound
  linarith

theorem cubeCdf_sub_le_of_hasLipschitzCubeMarginals {l : ℕ} {μ : Measure (Cube01 l)}
    [IsFiniteMeasure μ] (hlip : HasLipschitzCubeMarginals μ) {x y : Cube01 l} (hxy : x ≤ y) :
    cubeCdf μ y - cubeCdf μ x ≤ ∑ r : Fin l, ((y r : ℝ) - (x r : ℝ)) := by
  rw [cubeCdf, cubeCdf, ← measureReal_sdiff (cubeQuadrant_mono hxy) (measurableSet_cubeQuadrant x)]
  have hsub : cubeQuadrant y \ cubeQuadrant x ⊆
      ⋃ r : Fin l, {z : Cube01 l | x r < z r ∧ z r ≤ y r} := by
    intro z ⟨hzy, hzx⟩
    simp only [mem_cubeQuadrant, not_forall, not_le] at hzy hzx
    obtain ⟨r, hxr⟩ := hzx
    exact Set.mem_iUnion.mpr ⟨r, hxr, hzy r⟩
  calc μ.real (cubeQuadrant y \ cubeQuadrant x)
    _ ≤ μ.real (⋃ r : Fin l, {z : Cube01 l | x r < z r ∧ z r ≤ y r}) := measureReal_mono hsub
    _ ≤ ∑ r : Fin l, μ.real {z : Cube01 l | x r < z r ∧ z r ≤ y r} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ r : Fin l, ((y r : ℝ) - (x r : ℝ)) := Finset.sum_le_sum fun r _ ↦ hlip r (hxy r)

theorem integral_sub_cubeQuadrantIndicator_sq_le {l : ℕ} {μ : Measure (Cube01 l)}
    [IsFiniteMeasure μ] (hlip : HasLipschitzCubeMarginals μ) (x y : Cube01 l) :
    ∫ z, (cubeQuadrantIndicator x z - cubeQuadrantIndicator y z) ^ 2 ∂μ ≤
      (l : ℝ) * dist x y := by
  let S : Set (Cube01 l) :=
    ⋃ r : Fin l, {z : Cube01 l | min (x r) (y r) < z r ∧ z r ≤ max (x r) (y r)}
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun r ↦
    (measurableSet_lt measurable_const (measurable_pi_apply r)).inter
      (measurableSet_le (measurable_pi_apply r) measurable_const)
  have hpt : ∀ z : Cube01 l,
      (cubeQuadrantIndicator x z - cubeQuadrantIndicator y z) ^ 2 ≤
        S.indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
    by_cases hzx : z ∈ cubeQuadrant x <;> by_cases hzy : z ∈ cubeQuadrant y
    · simp only [cubeQuadrantIndicator, hzx, hzy, Set.indicator_of_mem, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
    · have hzS : z ∈ S := by
        simp only [mem_cubeQuadrant, not_forall, not_le] at hzx hzy
        obtain ⟨r, hr⟩ := hzy
        exact Set.mem_iUnion.mpr ⟨r, lt_of_le_of_lt (min_le_right _ _) hr,
          (hzx r).trans (le_max_left _ _)⟩
      simp [cubeQuadrantIndicator, hzx, hzy, hzS]
    · have hzS : z ∈ S := by
        simp only [mem_cubeQuadrant, not_forall, not_le] at hzx hzy
        obtain ⟨r, hr⟩ := hzx
        exact Set.mem_iUnion.mpr ⟨r, lt_of_le_of_lt (min_le_left _ _) hr,
          (hzy r).trans (le_max_right _ _)⟩
      simp [cubeQuadrantIndicator, hzx, hzy, hzS]
    · simp only [cubeQuadrantIndicator, hzx, hzy, Set.indicator_of_notMem, not_false_eq_true,
        sub_self, ne_eq, OfNat.ofNat_ne_zero, zero_pow]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hint_lhs :
      Integrable (fun z ↦ (cubeQuadrantIndicator x z - cubeQuadrantIndicator y z) ^ 2) μ :=
    ((memLp_cubeQuadrantIndicator μ x 2).sub (memLp_cubeQuadrantIndicator μ y 2)).integrable_sq
  have hint_rhs : Integrable (S.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  calc ∫ z, (cubeQuadrantIndicator x z - cubeQuadrantIndicator y z) ^ 2 ∂μ
    _ ≤ ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) z ∂μ := integral_mono hint_lhs hint_rhs hpt
    _ = μ.real S := by simp [integral_indicator_const, hS_meas]
    _ ≤ ∑ r : Fin l, μ.real {z : Cube01 l | min (x r) (y r) < z r ∧ z r ≤ max (x r) (y r)} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ r : Fin l, (((max (x r) (y r) : I) : ℝ) - ((min (x r) (y r) : I) : ℝ)) :=
        Finset.sum_le_sum fun r _ ↦ hlip r min_le_max
    _ ≤ ∑ _r : Fin l, dist x y := Finset.sum_le_sum fun r _ ↦ by
        have hmx : (((max (x r) (y r) : I) : ℝ) - ((min (x r) (y r) : I) : ℝ)) =
            |(x r : ℝ) - (y r : ℝ)| := by
          rcases le_total (x r) (y r) with hle | hle
          · have hle' : (x r : ℝ) ≤ (y r : ℝ) := hle
            rw [max_eq_right hle, min_eq_left hle, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr hle')]
          · have hle' : (y r : ℝ) ≤ (x r : ℝ) := hle
            rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle')]
        rw [hmx]
        exact dist_le_pi_dist x y r
    _ = (l : ℝ) * dist x y := by simp

theorem variance_sub_cubeQuadrantIndicator_le {l : ℕ} {μ : Measure (Cube01 l)}
    [IsProbabilityMeasure μ] (hlip : HasLipschitzCubeMarginals μ) (x y : Cube01 l) :
    Var[fun z ↦ cubeQuadrantIndicator x z - cubeQuadrantIndicator y z; μ] ≤
      (l : ℝ) * dist x y :=
  (variance_le_expectation_sq
    ((measurable_cubeQuadrantIndicator x).sub
      (measurable_cubeQuadrantIndicator y)).aestronglyMeasurable).trans
    (integral_sub_cubeQuadrantIndicator_sq_le hlip x y)

end CubeCdfAndKernel

/-! ### 2. Continuous $F_\mu$-Pinned Gaussian Bridge Law and Brownian Bridge Specialization -/

section PinnedGaussianBridge

private structure HolderCube01 (l : ℕ) where
  val : Cube01 l

private instance {l : ℕ} : Nonempty (HolderCube01 l) := ⟨⟨0⟩⟩

private lemma sqrt_add_le_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private instance {l : ℕ} : MetricSpace (HolderCube01 l) where
  dist a b := √((max 1 l : ℝ) * dist a.val b.val)
  dist_self a := by simp
  dist_comm a b := by simp [dist_comm]
  dist_triangle a b c := by
    have hM : (0 : ℝ) ≤ (max 1 l : ℝ) := by positivity
    calc √((max 1 l : ℝ) * dist a.val c.val)
      _ ≤ √((max 1 l : ℝ) * dist a.val b.val + (max 1 l : ℝ) * dist b.val c.val) :=
          Real.sqrt_le_sqrt (by nlinarith [dist_triangle a.val b.val c.val])
      _ ≤ √((max 1 l : ℝ) * dist a.val b.val) + √((max 1 l : ℝ) * dist b.val c.val) :=
          sqrt_add_le_aux (mul_nonneg hM dist_nonneg) (mul_nonneg hM dist_nonneg)
  eq_of_dist_eq_zero {a b} h := by
    have hM : (0 : ℝ) < (max 1 l : ℝ) := by positivity
    have hmul : (max 1 l : ℝ) * dist a.val b.val = 0 :=
      (Real.sqrt_eq_zero (mul_nonneg hM.le dist_nonneg)).mp h
    have hd : dist a.val b.val = 0 := (mul_eq_zero.mp hmul).resolve_left hM.ne'
    cases a; cases b; simpa using eq_of_dist_eq_zero hd

private lemma holderCube01_dist_sq {l : ℕ} (a b : HolderCube01 l) :
    dist a b ^ 2 = (max 1 l : ℝ) * dist a.val b.val :=
  Real.sq_sqrt (mul_nonneg (by positivity) dist_nonneg)

private lemma continuous_toHolderCube01 {l : ℕ} :
    Continuous (fun x : Cube01 l ↦ (⟨x⟩ : HolderCube01 l)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hM : (0 : ℝ) < (max 1 l : ℝ) := by positivity
  refine ⟨ε ^ 2 / (max 1 l : ℝ), div_pos (sq_pos_of_pos hε) hM, fun y hy ↦ ?_⟩
  change √((max 1 l : ℝ) * dist y x) < ε
  rw [← Real.sqrt_sq hε.le]
  exact Real.sqrt_lt_sqrt (mul_nonneg hM.le dist_nonneg)
    ((lt_div_iff₀' hM).mp hy)

private lemma dudleyEntropyLinteg_holderCube01_lt_top (l : ℕ) :
    dudleyEntropyLinteg (Set.univ : Set (HolderCube01 l)) 1 < ⊤ := by
  let M : ℝ := (max 1 l : ℝ)
  have hM_pos : 0 < M := by positivity
  have hM_ge_one : 1 ≤ M := by simp [M]
  let K : ℝ := √((l : ℝ) * 2 * √(3 * M))
  have hcov : ∀ ε : ℝ, ε ∈ Set.Ioc (0 : ℝ) 1 →
      (metricEntropy (Set.univ : Set (HolderCube01 l)) ε) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (K * ε ^ (-(1 / 2 : ℝ))) := fun ε hε ↦ by
    have hε0 : 0 < ε := hε.1
    let η : ℝ := ε ^ 2 / M
    have hη0 : 0 < η := div_pos (sq_pos_of_pos hε0) hM_pos
    have hη1 : η ≤ 1 :=
      (div_le_one hM_pos).mpr (((sq_le_one_iff₀ hε0.le).mpr hε.2).trans hM_ge_one)
    let m : ℕ := Nat.floor (1 / η) + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hinv_le : (m : ℝ)⁻¹ ≤ η := by
      have h1 : 1 < (m : ℝ) * η :=
        (div_lt_iff₀ hη0).mp (by simpa [m] using Nat.lt_floor_add_one (1 / η))
      rw [inv_le_iff_one_le_mul₀ hm_pos]; linarith
    have hm_le : (m : ℝ) + 1 ≤ 3 * M / ε ^ 2 := by
      have hfl : (Nat.floor (1 / η) : ℝ) ≤ 1 / η := Nat.floor_le (by positivity)
      have h1 : (1 : ℝ) ≤ 1 / η := (one_le_div hη0).mpr hη1
      have h3 : 1 / η + 2 * (1 / η) = 3 * M / ε ^ 2 := by
        dsimp [η]; field_simp [hM_pos.ne', hε0.ne']; ring
      simp only [m]; push_cast; linarith
    let grid : (Fin l → Fin (m + 1)) → HolderCube01 l := fun idx ↦
      ⟨fun r ↦ ⟨(idx r : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) hm_pos.le,
        (div_le_one hm_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ (idx r).isLt)⟩⟩
    have hcover : Metric.IsCover (Real.toNNReal ε) Set.univ (Set.range grid) := fun z _ ↦ by
      let idx : Fin l → Fin (m + 1) := fun r ↦
        ⟨min (Nat.floor ((m : ℝ) * (z.val r : ℝ))) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
      refine ⟨grid idx, ⟨idx, rfl⟩, ?_⟩
      change edist z (grid idx) ≤ (Real.toNNReal ε : ℝ≥0∞)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      change √(M * dist z.val (grid idx).val) ≤ ε
      have hdist_le : dist z.val (grid idx).val ≤ η := by
        refine (dist_pi_le_iff hη0.le).mpr fun r ↦ ?_
        change |(z.val r : ℝ) - (idx r : ℝ) / (m : ℝ)| ≤ η
        let kr : ℕ := min (Nat.floor ((m : ℝ) * (z.val r : ℝ))) m
        have hkr_le : (kr : ℝ) ≤ (m : ℝ) * (z.val r : ℝ) := by
          rcases le_or_gt (Nat.floor ((m : ℝ) * (z.val r : ℝ))) m with hle | hgt
          · simpa [kr, min_eq_left hle] using Nat.floor_le (mul_nonneg hm_pos.le
              (z.val r).property.1)
          · have : (m : ℝ) < (Nat.floor ((m : ℝ) * (z.val r : ℝ)) : ℝ) := by exact_mod_cast hgt
            simp only [kr, min_eq_right hgt.le]
            linarith [Nat.floor_le (mul_nonneg hm_pos.le (z.val r).property.1)]
        have hmx_le : (m : ℝ) * (z.val r : ℝ) ≤ (kr : ℝ) + 1 := by
          rcases le_or_gt (Nat.floor ((m : ℝ) * (z.val r : ℝ))) m with hle | hgt
          · simp only [kr, min_eq_left hle]
            exact (Nat.lt_floor_add_one ((m : ℝ) * (z.val r : ℝ))).le
          · simp only [kr, min_eq_right hgt.le]; nlinarith [(z.val r).property.2]
        have hnn : 0 ≤ (z.val r : ℝ) - (kr : ℝ) / (m : ℝ) := by
          rw [sub_nonneg, div_le_iff₀ hm_pos]; linarith
        have hle_inv : (z.val r : ℝ) - (kr : ℝ) / (m : ℝ) ≤ (m : ℝ)⁻¹ := by
          rw [inv_eq_one_div, sub_le_iff_le_add', ← add_div, le_div_iff₀ hm_pos]; linarith
        change |(z.val r : ℝ) - (kr : ℝ) / (m : ℝ)| ≤ η
        rw [abs_of_nonneg hnn]; exact hle_inv.trans hinv_le
      calc √(M * dist z.val (grid idx).val)
        _ ≤ √(M * η) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdist_le hM_pos.le)
        _ = ε := by dsimp [η]; rw [mul_div_cancel₀ _ hM_pos.ne', Real.sqrt_sq hε0.le]
    have hN_le : Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set (HolderCube01 l)) ≤
        ((m + 1) ^ l : ℕ) :=
      (hcover.coveringNumber_le_encard (Set.subset_univ _)).trans <| by
        rw [← Set.image_univ]; exact (Set.encard_image_le grid Set.univ).trans_eq (by simp)
    have hN_ne : Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set (HolderCube01 l)) ≠ ⊤ :=
      (hN_le.trans_lt (ENat.natCast_lt_top _)).ne
    have hlog_le : Real.log ((Metric.coveringNumber (Real.toNNReal ε)
        (Set.univ : Set (HolderCube01 l))).toNat : ℝ) ≤
        ((l : ℝ) * 2 * √(3 * M)) * ε ^ (-1 : ℝ) := by
      rcases Nat.eq_zero_or_pos
          (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set (HolderCube01 l))).toNat with
          h0 | hpos
      · simp only [h0, Nat.cast_zero, Real.log_zero]; positivity
      · have htoNat_le : ((Metric.coveringNumber (Real.toNNReal ε)
            (Set.univ : Set (HolderCube01 l))).toNat : ℝ) ≤ ((m : ℝ) + 1) ^ l := by
          have hnat : (Metric.coveringNumber (Real.toNNReal ε)
              (Set.univ : Set (HolderCube01 l))).toNat ≤ (m + 1) ^ l :=
            (ENat.toNat_le_toNat hN_le (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
          exact_mod_cast hnat
        have hlog_u : Real.log (3 * M / ε ^ 2) ≤ 2 * √(3 * M) / ε := by
          have hu_pos : 0 < √(3 * M) / ε := div_pos (Real.sqrt_pos.mpr (by positivity)) hε0
          have hsq_u : (√(3 * M) / ε) ^ 2 = 3 * M / ε ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity)]
          rw [← hsq_u, Real.log_pow, Nat.cast_ofNat, mul_div_assoc]
          have hle1 : Real.log (√(3 * M) / ε) ≤ √(3 * M) / ε :=
            (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
          linarith
        calc Real.log ((Metric.coveringNumber (Real.toNNReal ε)
              (Set.univ : Set (HolderCube01 l))).toNat : ℝ)
          _ ≤ Real.log (((m : ℝ) + 1) ^ l) :=
              Real.log_le_log (by exact_mod_cast hpos) htoNat_le
          _ = (l : ℝ) * Real.log ((m : ℝ) + 1) := Real.log_pow _ l
          _ ≤ (l : ℝ) * Real.log (3 * M / ε ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hm_le) (Nat.cast_nonneg l)
          _ ≤ (l : ℝ) * (2 * √(3 * M) / ε) :=
              mul_le_mul_of_nonneg_left hlog_u (Nat.cast_nonneg l)
          _ = ((l : ℝ) * 2 * √(3 * M)) * ε ^ (-1 : ℝ) := by
              rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
    rw [metricEntropy_eq_ofReal_log hN_ne,
      ENNReal.ofReal_rpow_of_nonneg (Real.log_natCast_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow]
    refine ENNReal.ofReal_le_ofReal ?_
    calc √(Real.log ((Metric.coveringNumber (Real.toNNReal ε)
          (Set.univ : Set (HolderCube01 l))).toNat : ℝ))
      _ ≤ √(((l : ℝ) * 2 * √(3 * M)) * ε ^ (-1 : ℝ)) := Real.sqrt_le_sqrt hlog_le
      _ = K * √(ε ^ (-1 : ℝ)) := Real.sqrt_mul (by positivity) _
      _ = K * ε ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε0.le]; norm_num
  have hint : IntegrableOn (fun ε : ℝ ↦ K * ε ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).1).const_mul K
  calc dudleyEntropyLinteg (Set.univ : Set (HolderCube01 l)) 1
    _ ≤ ∫⁻ ε in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (K * ε ^ (-(1 / 2 : ℝ))) :=
        setLIntegral_mono' measurableSet_Ioc hcov
    _ = ENNReal.ofReal (∫ ε in Set.Ioc (0 : ℝ) 1, K * ε ^ (-(1 / 2 : ℝ))) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦
            mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε.1.le _))).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma isGaussianProcess_and_moments_map_of_ae_eval {l : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {K : Cube01 l → Cube01 l → ℝ}
    {X : Cube01 l → Ω → ℝ} {Φ : Ω → C(Cube01 l, ℝ)} (hΦ : AEMeasurable Φ P)
    (hGP : IsGaussianProcess X P) (hmean : ∀ x, ∫ ω, X x ω ∂P = 0)
    (hcov : ∀ x y, cov[X x, X y; P] = K x y) (hae : ∀ x, (fun ω ↦ Φ ω x) =ᵐ[P] X x) :
    IsGaussianProcess (fun x (f : C(Cube01 l, ℝ)) ↦ f x) (P.map Φ) ∧
    (∀ x : Cube01 l, ∫ f, f x ∂(P.map Φ) = 0) ∧
    (∀ x y : Cube01 l, cov[fun f : C(Cube01 l, ℝ) ↦ f x, fun f ↦ f y; P.map Φ] = K x y) := by
  refine ⟨⟨fun J ↦ ?_⟩, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hJ_meas : Measurable (fun f : C(Cube01 l, ℝ) ↦ J.restrict (f ·)) :=
      Measurable.of_eval fun j ↦ ContinuousMap.measurable_eval j.val
    have hJ_ae : ((fun f : C(Cube01 l, ℝ) ↦ J.restrict (f ·)) ∘ Φ) =ᵐ[P]
        fun ω ↦ J.restrict (fun x ↦ X x ω) := by
      filter_upwards [(ae_ball_iff J.countable_toSet).mpr fun x _ ↦ hae x] with ω hω
      ext j; exact hω j.val j.property
    refine ⟨hJ_meas.aemeasurable, ?_⟩
    change IsGaussian ((P.map Φ).map (fun f : C(Cube01 l, ℝ) ↦ J.restrict (f ·)))
    rw [AEMeasurable.map_map_of_aemeasurable hJ_meas.aemeasurable hΦ, Measure.map_congr hJ_ae]
    exact (hGP.hasGaussianLaw J).isGaussian_map
  · rw [integral_map hΦ (ContinuousMap.measurable_eval x).aestronglyMeasurable]
    exact (integral_congr_ae (hae x)).trans (hmean x)
  · rw [covariance_map (ContinuousMap.measurable_eval x).aestronglyMeasurable
        (ContinuousMap.measurable_eval y).aestronglyMeasurable hΦ]
    exact (TauCeti.covariance_congr_ae (hae x) (hae y)).trans (hcov x y)

private lemma exists_pinnedBridgeLaw_of_hasLipschitzCubeMarginals {l : ℕ}
    (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ] (hlip : HasLipschitzCubeMarginals μ) :
    ∃ W : ProbabilityMeasure C(Cube01 l, ℝ),
      IsGaussianProcess (fun x (f : C(Cube01 l, ℝ)) ↦ f x) (W : Measure C(Cube01 l, ℝ)) ∧
      (∀ x : Cube01 l, ∫ f, f x ∂(W : Measure C(Cube01 l, ℝ)) = 0) ∧
      (∀ x y : Cube01 l,
        cov[fun f : C(Cube01 l, ℝ) ↦ f x, fun f ↦ f y; (W : Measure C(Cube01 l, ℝ))] =
          pinnedBridgeCov (cubeCdf μ) x y) := by
  let K := pinnedBridgeCov (cubeCdf μ)
  have hK := isCovarianceKernel_pinnedBridgeCov μ
  let P₀ : Measure (Cube01 l → ℝ) := gaussianProcessLaw 0 K hK
  have hGP₀ : IsGaussianProcess (fun x (ω : Cube01 l → ℝ) ↦ ω x) P₀ :=
    isGaussianProcess_eval_gaussianProcessLaw 0 K hK
  have : IsProbabilityMeasure P₀ := hGP₀.isProbabilityMeasure
  let X : HolderCube01 l → (Cube01 l → ℝ) → ℝ := fun z ω ↦ ω z.val
  have hX_inc : IsSubgaussianIncrementProcess X 1 P₀ := by
    refine ⟨fun z ↦ measurable_pi_apply z.val, fun a b ↦ ?_⟩
    classical
    let J : Finset (Cube01 l) := {a.val, b.val}
    let L : (J → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) (⟨a.val, by simp [J]⟩ : J) -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) (⟨b.val, by simp [J]⟩ : J)
    have hgauss : HasGaussianLaw (fun ω ↦ X a ω - X b ω) P₀ := by
      rw [show (fun ω ↦ X a ω - X b ω) = L ∘ J.restrict by ext ω; simp [X, L]]
      exact (hGP₀.hasGaussianLaw J).map L
    have hmean : P₀[fun ω ↦ X a ω - X b ω] = 0 := by
      rw [integral_sub (hGP₀.hasGaussianLaw_eval a.val).integrable
          (hGP₀.hasGaussianLaw_eval b.val).integrable,
        integral_eval_gaussianProcessLaw, integral_eval_gaussianProcessLaw]; simp
    have hlaw : HasLaw (fun ω ↦ X a ω - X b ω)
        (gaussianReal 0 Var[fun ω ↦ X a ω - X b ω; P₀].toNNReal) P₀ :=
      ⟨((measurable_pi_apply a.val).sub (measurable_pi_apply b.val)).aemeasurable,
        by rw [hgauss.map_eq_gaussianReal, hmean]⟩
    have hvar_eq : Var[fun ω ↦ X a ω - X b ω; P₀] =
        Var[fun z ↦ cubeQuadrantIndicator a.val z - cubeQuadrantIndicator b.val z; μ] := by
      have hsub1 : (fun ω ↦ X a ω - X b ω) =
          (fun ω : Cube01 l → ℝ ↦ ω a.val) - (fun ω ↦ ω b.val) := rfl
      have hsub2 : (fun z ↦ cubeQuadrantIndicator a.val z - cubeQuadrantIndicator b.val z) =
          cubeQuadrantIndicator a.val - cubeQuadrantIndicator b.val := rfl
      rw [hsub1, hsub2,
        variance_sub (hGP₀.hasGaussianLaw_eval a.val).memLp_two
          (hGP₀.hasGaussianLaw_eval b.val).memLp_two,
        variance_sub (memLp_cubeQuadrantIndicator μ a.val 2)
          (memLp_cubeQuadrantIndicator μ b.val 2),
        variance_eval_gaussianProcessLaw, variance_eval_gaussianProcessLaw,
        covariance_eval_gaussianProcessLaw,
        ← covariance_self (measurable_cubeQuadrantIndicator a.val).aemeasurable,
        ← covariance_self (measurable_cubeQuadrantIndicator b.val).aemeasurable,
        covariance_cubeQuadrantIndicator, covariance_cubeQuadrantIndicator,
        covariance_cubeQuadrantIndicator]
    have hvar_le : Var[fun ω ↦ X a ω - X b ω; P₀].toNNReal ≤ (1 * nnDist a b) ^ 2 := by
      rw [one_mul, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (variance_nonneg _ _)]
      calc Var[fun ω ↦ X a ω - X b ω; P₀]
        _ ≤ (l : ℝ) * dist a.val b.val := hvar_eq ▸ variance_sub_cubeQuadrantIndicator_le hlip _ _
        _ ≤ (max 1 l : ℝ) * dist a.val b.val :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 1 l) dist_nonneg
        _ = ((nnDist a b : ℝ≥0) : ℝ) ^ 2 := by rw [coe_nnDist, holderCube01_dist_sq]
    exact hlaw.hasSubgaussianMGF_gaussianReal_zero.mono hvar_le
  have hX_bdd : ∀ z : HolderCube01 l, HasSubgaussianMGF (X z) ((1 : ℝ≥0) ^ 2) P₀ := fun z ↦ by
    have hlaw : HasLaw (X z) (gaussianReal 0 (K z.val z.val).toNNReal) P₀ := by
      simpa [X] using hasLaw_eval_gaussianProcessLaw 0 K hK z.val
    refine hlaw.hasSubgaussianMGF_gaussianReal_zero.mono ?_
    rw [one_pow, Real.toNNReal_le_one]
    change pinnedBridgeCov (cubeCdf μ) z.val z.val ≤ 1
    rw [pinnedBridgeCov_self]; nlinarith [cubeCdf_nonneg μ z.val, cubeCdf_le_one μ z.val]
  obtain ⟨Y, hmod, huc, _, _, _, _⟩ :=
    hX_inc.exists_continuous_modification_of_dudley (dudleyEntropyLinteg_holderCube01_lt_top l)
      hX_bdd
  let Φ : (Cube01 l → ℝ) → C(Cube01 l, ℝ) := fun ω ↦
    ⟨fun x ↦ Y ⟨x⟩ ω, (huc ω).continuous.comp continuous_toHolderCube01⟩
  have hΦ_ae : AEMeasurable Φ P₀ :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun x _ ↦
      (measurable_pi_apply x).aemeasurable.congr (hmod ⟨x⟩).symm
  exact ⟨⟨P₀.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ_ae).mpr inferInstance⟩,
    isGaussianProcess_and_moments_map_of_ae_eval hΦ_ae hGP₀
      (fun x ↦ integral_eval_gaussianProcessLaw 0 K hK x)
      (fun x y ↦ covariance_eval_gaussianProcessLaw 0 K hK x y) (fun x ↦ hmod ⟨x⟩)⟩

/-- Real-extended $r$-th marginal distribution function `cdf (μ.map fun z ↦ (z r : ℝ))` on `ℝ`
associated with a Borel measure `μ` on `Cube01 l`. -/
def cubeMarginalUnitCdf {l : ℕ} (μ : Measure (Cube01 l)) (r : Fin l) : ℝ → ℝ :=
  cdf (μ.map fun z : Cube01 l ↦ (z r : ℝ))

/-- Definitional unfolding of `cubeMarginalUnitCdf`. -/
lemma cubeMarginalUnitCdf_def {l : ℕ} (μ : Measure (Cube01 l)) (r : Fin l) :
    cubeMarginalUnitCdf μ r = cdf (μ.map fun z : Cube01 l ↦ (z r : ℝ)) := rfl

/-- Measurability of the real-valued $r$-th coordinate projection `z ↦ (z r : ℝ)` on `Cube01 l`. -/
@[fun_prop]
lemma measurable_cubeCoordReal {l : ℕ} (r : Fin l) :
    Measurable (fun z : Cube01 l ↦ (z r : ℝ)) :=
  continuous_subtypeVal.measurable.comp (measurable_pi_apply r)

/-- For every Borel probability measure `μ` on `Cube01 l`, `cubeMarginalUnitCdf μ r` is a unit
CDF on `ℝ`. -/
lemma isUnitCdf_cubeMarginalUnitCdf {l : ℕ} (μ : Measure (Cube01 l))
    [IsProbabilityMeasure μ] (r : Fin l) :
    IsUnitCdf (cubeMarginalUnitCdf μ r) := by
  have hm := measurable_cubeCoordReal r
  have : IsProbabilityMeasure (μ.map fun z : Cube01 l ↦ (z r : ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [isUnitCdf_def]
  refine ⟨monotone_cdf _, (cdf _).right_continuous, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hemp : (fun z : Cube01 l ↦ (z r : ℝ)) ⁻¹' Set.Iic x = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦ ((z r).property.1.trans hz).not_gt hx
    rw [cubeMarginalUnitCdf_def, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic, hemp,
      measureReal_empty]
  · have huniv : (fun z : Cube01 l ↦ (z r : ℝ)) ⁻¹' Set.Iic x = Set.univ :=
      Set.eq_univ_of_forall fun z ↦ (z r).property.2.trans hx
    rw [cubeMarginalUnitCdf_def, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic, huniv,
      probReal_univ]

/-- On `unitInterval`, `cubeMarginalUnitCdf μ r (t : ℝ)` equals `cubeMarginalCdf μ r t`. -/
lemma cubeMarginalUnitCdf_coe {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ]
    (r : Fin l) (t : I) :
    cubeMarginalUnitCdf μ r (t : ℝ) = cubeMarginalCdf μ r t := by
  have hm := measurable_cubeCoordReal r
  have : IsProbabilityMeasure (μ.map fun z : Cube01 l ↦ (z r : ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [cubeMarginalUnitCdf_def, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic,
    cubeMarginalCdf_eq_measureReal]; rfl

private lemma exists_sklar_pit_coupling {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ] :
    ∃ (P_pit : Measure (Cube01 l × (Fin l → ℝ))) (_ : IsProbabilityMeasure P_pit)
      (U : Cube01 l × (Fin l → ℝ) → Cube01 l),
      MeasurePreserving Prod.fst P_pit μ ∧ Measurable U ∧
      HasLipschitzCubeMarginals (P_pit.map U) ∧
      (∀ᵐ p ∂P_pit, ∀ x : Cube01 l,
        cubeQuadrantIndicator x p.1 = cubeQuadrantIndicator (cubeMarginalMap μ x) (U p)) ∧
      (∀ x : Cube01 l, cubeCdf μ x = cubeCdf (P_pit.map U) (cubeMarginalMap μ x)) := by
  let ν : Measure (Fin l → ℝ) := Measure.pi fun _ : Fin l ↦ unitUniformMeasure
  let P_pit : Measure (Cube01 l × (Fin l → ℝ)) := μ.prod ν
  let F : Fin l → ℝ → ℝ := cubeMarginalUnitCdf μ
  have hF (r : Fin l) : IsUnitCdf (F r) := isUnitCdf_cubeMarginalUnitCdf μ r
  let Y : Fin l → Cube01 l × (Fin l → ℝ) → ℝ := fun r p ↦ (p.1 r : ℝ)
  let Θ : Fin l → Cube01 l × (Fin l → ℝ) → ℝ := fun r p ↦ p.2 r
  have hY_meas (r : Fin l) : Measurable (Y r) := (measurable_cubeCoordReal r).comp measurable_fst
  have hΘ_meas (r : Fin l) : Measurable (Θ r) := (measurable_pi_apply r).comp measurable_snd
  have hmp_fst : MeasurePreserving Prod.fst P_pit μ := measurePreserving_fst
  have hY_cdf (r : Fin l) (y : ℝ) : P_pit.real {p | Y r p ≤ y} = F r y := by
    have hm := measurable_cubeCoordReal r
    have : IsProbabilityMeasure (μ.map fun z : Cube01 l ↦ (z r : ℝ)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    change P_pit.real (Prod.fst ⁻¹' ((fun z : Cube01 l ↦ (z r : ℝ)) ⁻¹' Set.Iic y)) = _
    rw [← map_measureReal_apply measurable_fst (hm measurableSet_Iic), hmp_fst.map_eq,
      show F r y = cdf (μ.map fun z : Cube01 l ↦ (z r : ℝ)) y from rfl, cdf_eq_real,
      map_measureReal_apply hm measurableSet_Iic]
  have hΘ_law (r : Fin l) : P_pit.map (Θ r) = unitUniformMeasure :=
    ((measurePreserving_eval (fun _ : Fin l ↦ unitUniformMeasure) r).comp
      measurePreserving_snd).map_eq
  let U : Cube01 l × (Fin l → ℝ) → Cube01 l := fun p r ↦
    Set.projIcc 0 1 zero_le_one (distributionalTransform (F r) (Y r p) (Θ r p))
  have hU_meas : Measurable U :=
    measurable_pi_iff.mpr fun r ↦ continuous_projIcc.measurable.comp
      ((measurable_distributionalTransform (hF r)).comp ((hY_meas r).prodMk (hΘ_meas r)))
  have : IsProbabilityMeasure (P_pit.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU_meas.aemeasurable).mpr inferInstance
  have haeΘ : ∀ᵐ p ∂P_pit, ∀ r : Fin l, Θ r p ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun r ↦ (ae_map_iff (hΘ_meas r).aemeasurable measurableSet_Icc).mp
      (hΘ_law r ▸ ae_mem_Icc_unitUniformMeasure)
  have hae_U : ∀ᵐ p ∂P_pit, ∀ r : Fin l,
      (U p r : ℝ) = distributionalTransform (F r) (Y r p) (Θ r p) := by
    filter_upwards [haeΘ] with p hp r
    exact congrArg Subtype.val <| Set.projIcc_of_mem zero_le_one
      (distributionalTransform_mem_Icc (hF r) (Y r p) (hp r))
  have hunif (r : Fin l) (t : I) : cubeMarginalCdf (P_pit.map U) r t = (t : ℝ) := by
    rw [cubeMarginalCdf_eq_measureReal,
      map_measureReal_apply hU_meas
        (isClosed_le (continuous_apply r) continuous_const).measurableSet]
    have hae_ev : (U ⁻¹' {z : Cube01 l | z r ≤ t}) =ᵐ[P_pit]
        {p | distributionalTransform (F r) (Y r p) (Θ r p) ≤ (t : ℝ)} := by
      filter_upwards [hae_U] with p hp
      change (U p r : ℝ) ≤ (t : ℝ) ↔ _
      rw [hp r]
    rw [measureReal_congr hae_ev]
    exact distributionalTransform_measureReal_le (hF r) (hY_meas r) (hΘ_meas r)
      (hY_cdf r) (hΘ_law r) (indepFun_prod (measurable_cubeCoordReal r)
          (measurable_pi_apply r)) t.property
  have hae_ind : ∀ᵐ p ∂P_pit, ∀ x : Cube01 l,
      cubeQuadrantIndicator x p.1 = cubeQuadrantIndicator (cubeMarginalMap μ x) (U p) := by
    filter_upwards [hae_U, ae_all_iff.mpr fun r ↦
      ae_unitQuantile_distributionalTransform_eq (hF r) (hY_meas r) (hΘ_meas r)
        (hY_cdf r) (hΘ_law r)] with p hpU hprec x
    have hiff : p.1 ∈ cubeQuadrant x ↔ U p ∈ cubeQuadrant (cubeMarginalMap μ x) :=
      forall_congr' fun r ↦ by
        change Y r p ≤ (x r : ℝ) ↔ (U p r : ℝ) ≤ cubeMarginalCdf μ r (x r)
        rw [← hprec r, ← hpU r, unitQuantile_le_iff (hF r) (U p r).property.2 (x r).property,
          show F r (x r : ℝ) = cubeMarginalCdf μ r (x r) from cubeMarginalUnitCdf_coe μ r (x r)]
    by_cases hx : p.1 ∈ cubeQuadrant x
    · simp [hx, hiff.mp hx]
    · simp [hx, mt hiff.mpr hx]
  refine ⟨P_pit, inferInstance, U, hmp_fst, hU_meas,
    hasLipschitzCubeMarginals_of_uniform_marginals hunif, hae_ind, fun x ↦ ?_⟩
  have hlhs : cubeCdf μ x = ∫ p, cubeQuadrantIndicator x p.1 ∂P_pit := by
    rw [← integral_cubeQuadrantIndicator, ← hmp_fst.map_eq,
      integral_map measurable_fst.aemeasurable
        (measurable_cubeQuadrantIndicator x).aestronglyMeasurable]
  rw [hlhs, ← integral_cubeQuadrantIndicator,
    integral_map hU_meas.aemeasurable
      (measurable_cubeQuadrantIndicator (cubeMarginalMap μ x)).aestronglyMeasurable]
  exact integral_congr_ae (hae_ind.mono fun p hp ↦ hp x)

/-- **Existence and Uniqueness of the Continuous $F_\mu$-Pinned Gaussian Bridge Law**: for any Borel
probability measure `μ` on `Cube01 l` with `Continuous (cubeCdf μ)` (requiring zero extra
atomlessness assumptions at `0`), there exists a unique Borel probability measure `W` on
`C(Cube01 l, ℝ)` under which point evaluations form a centered Gaussian process with covariance
`pinnedBridgeCov (cubeCdf μ)`. -/
theorem existsUnique_pinnedBridgeLaw {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ]
    (hcont : Continuous (cubeCdf μ)) :
    ∃! W : ProbabilityMeasure C(Cube01 l, ℝ),
      IsGaussianProcess (fun x (f : C(Cube01 l, ℝ)) ↦ f x) (W : Measure C(Cube01 l, ℝ)) ∧
      (∀ x : Cube01 l, ∫ f, f x ∂(W : Measure C(Cube01 l, ℝ)) = 0) ∧
      (∀ x y : Cube01 l,
        cov[fun f : C(Cube01 l, ℝ) ↦ f x, fun f ↦ f y; (W : Measure C(Cube01 l, ℝ))] =
          pinnedBridgeCov (cubeCdf μ) x y) := by
  obtain ⟨P_pit, _, U, _, hU_meas, hlip_C, _, hsklar⟩ := exists_sklar_pit_coupling μ
  have : IsProbabilityMeasure (P_pit.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU_meas.aemeasurable).mpr inferInstance
  obtain ⟨W_C, hGP_C, hmean_C, hcov_C⟩ :=
    exists_pinnedBridgeLaw_of_hasLipschitzCubeMarginals (P_pit.map U) hlip_C
  let ψ : C(Cube01 l, Cube01 l) := ⟨cubeMarginalMap μ, continuous_cubeMarginalMap hcont⟩
  let Ψ : C(Cube01 l, ℝ) → C(Cube01 l, ℝ) := fun g ↦ g.comp ψ
  have hΨ_meas : Measurable Ψ := (ContinuousMap.continuous_precomp ψ).measurable
  let W : ProbabilityMeasure C(Cube01 l, ℝ) :=
    ⟨(W_C : Measure C(Cube01 l, ℝ)).map Ψ,
      (Measure.isProbabilityMeasure_map_iff hΨ_meas.aemeasurable).mpr inferInstance⟩
  have hW_prop := isGaussianProcess_and_moments_map_of_ae_eval (K := pinnedBridgeCov (cubeCdf μ))
    hΨ_meas.aemeasurable (hGP_C.comp_right (cubeMarginalMap μ))
    (fun x ↦ hmean_C (cubeMarginalMap μ x))
    (fun x y ↦ by
      change cov[fun g : C(Cube01 l, ℝ) ↦ g (cubeMarginalMap μ x),
        fun g ↦ g (cubeMarginalMap μ y); (W_C : Measure C(Cube01 l, ℝ))] = _
      rw [hcov_C, pinnedBridgeCov, ← cubeMarginalMap_inf, ← hsklar (x ⊓ y), ← hsklar x,
        ← hsklar y, ← pinnedBridgeCov])
    (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  refine ⟨W, hW_prop, fun W' ⟨hGP', hmean', hcov'⟩ ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  rw [Measure.eq_iff_forall_finset_map_evalFinset_eq]; intro J
  obtain ⟨_, hmap₁⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (fun x ↦ ContinuousMap.measurable_eval x) hGP' (m := 0) hmean' hcov'
  obtain ⟨_, hmap₂⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (fun x ↦ ContinuousMap.measurable_eval x) hW_prop.1 (m := 0) hW_prop.2.1 hW_prop.2.2
  have hcomp : ContinuousMap.evalFinset J = J.restrict ∘ (fun (f : C(Cube01 l, ℝ)) x ↦ f x) := by
    ext f j; simp [ContinuousMap.evalFinset_apply]
  have hm_eval : Measurable (fun (f : C(Cube01 l, ℝ)) x ↦ f x) :=
    measurable_pi_iff.mpr fun x ↦ ContinuousMap.measurable_eval x
  rw [hcomp, ← Measure.map_map (Finset.measurable_restrict J) hm_eval,
    ← Measure.map_map (Finset.measurable_restrict J) hm_eval, hmap₁,
    show (W : Measure C(Cube01 l, ℝ)) = (W_C : Measure C(Cube01 l, ℝ)).map Ψ from rfl, hmap₂]

/-- The canonical continuous **$F_\mu$-pinned Gaussian bridge probability measure**
$\mathring{W}_{F_\mu}$ on `C(Cube01 l, ℝ)` for a Borel probability measure `μ` with continuous cube
distribution function `cubeCdf μ`. -/
def pinnedBridgeLaw {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ]
    (hcont : Continuous (cubeCdf μ)) : ProbabilityMeasure C(Cube01 l, ℝ) :=
  (existsUnique_pinnedBridgeLaw μ hcont).choose

theorem isGaussianProcess_eval_pinnedBridgeLaw {l : ℕ} (μ : Measure (Cube01 l))
    [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ)) :
    IsGaussianProcess (fun x (f : C(Cube01 l, ℝ)) ↦ f x)
      (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) :=
  (existsUnique_pinnedBridgeLaw μ hcont).choose_spec.1.1

theorem integral_eval_pinnedBridgeLaw {l : ℕ} (μ : Measure (Cube01 l))
    [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ)) (x : Cube01 l) :
    ∫ f, f x ∂(pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) = 0 :=
  (existsUnique_pinnedBridgeLaw μ hcont).choose_spec.1.2.1 x

theorem covariance_eval_pinnedBridgeLaw {l : ℕ} (μ : Measure (Cube01 l))
    [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ)) (x y : Cube01 l) :
    cov[fun f : C(Cube01 l, ℝ) ↦ f x, fun f ↦ f y;
      (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ))] =
        pinnedBridgeCov (cubeCdf μ) x y :=
  (existsUnique_pinnedBridgeLaw μ hcont).choose_spec.1.2.2 x y

theorem hasLaw_eval_pinnedBridgeLaw {l : ℕ} (μ : Measure (Cube01 l))
    [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ)) (x : Cube01 l) :
    HasLaw (fun f : C(Cube01 l, ℝ) ↦ f x)
      (gaussianReal 0 (pinnedBridgeCov (cubeCdf μ) x x).toNNReal)
      (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) := by
  have hgauss := (isGaussianProcess_eval_pinnedBridgeLaw μ hcont).hasGaussianLaw_eval x
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal, integral_eval_pinnedBridgeLaw,
    ← covariance_self hgauss.aemeasurable, covariance_eval_pinnedBridgeLaw]

/-- Characterization of `pinnedBridgeLaw μ hcont` as the unique centered Gaussian law on
`C(Cube01 l, ℝ)` with covariance `pinnedBridgeCov (cubeCdf μ)`. -/
theorem eq_pinnedBridgeLaw_iff {l : ℕ} (μ : Measure (Cube01 l)) [IsProbabilityMeasure μ]
    (hcont : Continuous (cubeCdf μ)) {W : ProbabilityMeasure C(Cube01 l, ℝ)} :
    W = pinnedBridgeLaw μ hcont ↔
      IsGaussianProcess (fun x (f : C(Cube01 l, ℝ)) ↦ f x) (W : Measure C(Cube01 l, ℝ)) ∧
      (∀ x : Cube01 l, ∫ f, f x ∂(W : Measure C(Cube01 l, ℝ)) = 0) ∧
      (∀ x y : Cube01 l,
        cov[fun f : C(Cube01 l, ℝ) ↦ f x, fun f ↦ f y; (W : Measure C(Cube01 l, ℝ))] =
          pinnedBridgeCov (cubeCdf μ) x y) :=
  ⟨by rintro rfl; exact (existsUnique_pinnedBridgeLaw μ hcont).choose_spec.1,
    (existsUnique_pinnedBridgeLaw μ hcont).choose_spec.2 W⟩

/-- Canonical linear isometric equivalence between `C(Cube01 1, ℝ)` and `C(unitInterval, ℝ)`. -/
def continuousMapCube01OneEquiv : C(Cube01 1, ℝ) ≃ₗᵢ[ℝ] C(I, ℝ) where
  toFun f := ⟨fun t : I ↦ f (fun _ ↦ t), f.continuous.comp (continuous_pi fun _ ↦ continuous_id')⟩
  invFun g := ⟨fun x : Cube01 1 ↦ g (x 0), g.continuous.comp (continuous_apply 0)⟩
  left_inv f := by ext x; change f (fun _ ↦ x 0) = f x; congr 1; ext i; rw [Subsingleton.elim i 0]
  right_inv g := by ext t; rfl
  map_add' _ _ := by ext t; rfl
  map_smul' _ _ := by ext t; rfl
  norm_map' f := le_antisymm
    ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun _ ↦ ContinuousMap.norm_coe_le_norm f _)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ by
      rw [show x = fun _ : Fin 1 ↦ x 0 by ext i; rw [Subsingleton.elim i 0]]
      exact ContinuousMap.norm_coe_le_norm
        (⟨fun t : I ↦ f (fun _ ↦ t),
          f.continuous.comp (continuous_pi fun _ ↦ continuous_id')⟩ : C(I, ℝ)) (x 0))

@[simp, grind =]
theorem continuousMapCube01OneEquiv_apply (f : C(Cube01 1, ℝ)) (t : I) :
    continuousMapCube01OneEquiv f t = f (fun _ ↦ t) := rfl

@[simp, grind =]
theorem continuousMapCube01OneEquiv_symm_apply (g : C(I, ℝ)) (x : Cube01 1) :
    continuousMapCube01OneEquiv.symm g x = g (x 0) := rfl

/-- **One-dimensional uniform specialization (`brownianBridge 1 W` path-law form)**: for any
standard Brownian motion `W : ℝ≥0 → Ω → ℝ` satisfying `IsBrownianReal W P`, the almost-surely
continuous unit-horizon bridge `brownianBridge 1 W` restricted to `Cube01 1` induces
`pinnedBridgeLaw (volume : Measure (Cube01 1)) continuous_cubeCdf_volume`. -/
theorem map_brownianBridge_one_eq_pinnedBridgeLaw_volume
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    ∃ (B : Ω → C(Cube01 1, ℝ)),
      AEMeasurable B P ∧
      (∀ᵐ ω ∂P, ∀ x : Cube01 1, B ω x = brownianBridge 1 W (Real.toNNReal (x 0 : ℝ)) ω) ∧
      P.map B = (pinnedBridgeLaw (volume : Measure (Cube01 1))
        continuous_cubeCdf_volume : Measure C(Cube01 1, ℝ)) := by
  have : IsProbabilityMeasure P := hW.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  classical
  have htoNN_cont : Continuous (fun x : Cube01 1 ↦ Real.toNNReal (x 0 : ℝ)) := by fun_prop
  let B : Ω → C(Cube01 1, ℝ) := fun ω ↦
    if h : Continuous (fun t ↦ brownianBridge 1 W t ω) then
      ⟨fun x ↦ brownianBridge 1 W (Real.toNNReal (x 0 : ℝ)) ω, h.comp htoNN_cont⟩
    else 0
  have hae_B : ∀ᵐ ω ∂P, ∀ x : Cube01 1,
      B ω x = brownianBridge 1 W (Real.toNNReal (x 0 : ℝ)) ω :=
    (ae_continuous_brownianBridge hW 1).mono fun ω hω x ↦ by simp [B, hω]
  have hGP_bb := isGaussianProcess_brownianBridge hW.toIsPreBrownianReal 1
  have hB_ae : AEMeasurable B P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun x _ ↦
      (hGP_bb.aemeasurable (Real.toNNReal (x 0 : ℝ))).congr (hae_B.mono fun _ hω ↦ (hω x).symm)
  refine ⟨B, hB_ae, hae_B, congrArg ProbabilityMeasure.toMeasure <|
    (eq_pinnedBridgeLaw_iff (volume : Measure (Cube01 1)) continuous_cubeCdf_volume
      (W := ⟨P.map B, (Measure.isProbabilityMeasure_map_iff hB_ae).mpr inferInstance⟩)).mpr ?_⟩
  exact isGaussianProcess_and_moments_map_of_ae_eval hB_ae
    (hGP_bb.comp_right (fun x : Cube01 1 ↦ Real.toNNReal (x 0 : ℝ)))
    (fun x ↦ integral_brownianBridge hW.toIsPreBrownianReal 1 _)
    (fun x y ↦ by
      change cov[brownianBridge 1 W (Real.toNNReal (x 0 : ℝ)),
        brownianBridge 1 W (Real.toNNReal (y 0 : ℝ)); P] = _
      rw [covariance_brownianBridge_of_le hW.toIsPreBrownianReal zero_lt_one
          (Real.toNNReal_le_one.mpr unitInterval.le_one')
          (Real.toNNReal_le_one.mpr unitInterval.le_one'),
        pinnedBridgeCov, cubeCdf_volume, Real.coe_toNNReal _ unitInterval.nonneg',
        Real.coe_toNNReal _ unitInterval.nonneg', NNReal.coe_one, div_one]
      simp)
    (fun x ↦ hae_B.mono fun _ hω ↦ hω x)

/-- **One-dimensional uniform specialization (`stdWienerMeasure` chord form)**: pushing
`pinnedBridgeLaw (volume : Measure (Cube01 1)) continuous_cubeCdf_volume` forward along
`continuousMapCube01OneEquiv` yields the chord-projected Wiener law
`w ↦ (t ↦ w t - t * w 1)` on `C(unitInterval, ℝ)`. -/
theorem map_continuousMapCube01OneEquiv_pinnedBridgeLaw_volume_eq_stdWienerChord :
    (pinnedBridgeLaw (volume : Measure (Cube01 1)) continuous_cubeCdf_volume :
      Measure C(Cube01 1, ℝ)).map continuousMapCube01OneEquiv =
      (stdWienerMeasure : Measure C(I, ℝ)).map
        (fun w : C(I, ℝ) ↦
          (⟨fun t : I ↦ w t - (t : ℝ) * w 1,
            w.continuous.sub (continuous_subtypeVal.mul continuous_const)⟩ : C(I, ℝ))) := by
  let chord : C(I, ℝ) → C(I, ℝ) := fun w ↦
    ⟨fun t : I ↦ w t - (t : ℝ) * w 1,
      w.continuous.sub (continuous_subtypeVal.mul continuous_const)⟩
  have hchord_cont : Continuous chord :=
    (LipschitzWith.of_dist_le_mul (K := 2) fun w₁ w₂ ↦
      (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ by
        rw [Real.dist_eq, show chord w₁ t - chord w₂ t =
            (w₁ t - w₂ t) - (t : ℝ) * (w₁ 1 - w₂ 1) by dsimp [chord]; ring]
        calc |(w₁ t - w₂ t) - (t : ℝ) * (w₁ 1 - w₂ 1)|
          _ ≤ |w₁ t - w₂ t| + |(t : ℝ)| * |w₁ 1 - w₂ 1| := by
              simpa [abs_mul] using abs_sub (w₁ t - w₂ t) ((t : ℝ) * (w₁ 1 - w₂ 1))
          _ ≤ dist w₁ w₂ + 1 * dist w₁ w₂ := add_le_add
              (Real.dist_eq (w₁ t) (w₂ t) ▸ ContinuousMap.dist_apply_le_dist t)
              (mul_le_mul (by rw [abs_of_nonneg t.property.1]; exact t.property.2)
                (Real.dist_eq (w₁ 1) (w₂ 1) ▸ ContinuousMap.dist_apply_le_dist 1)
                (abs_nonneg _) zero_le_one)
          _ = (2 : ℝ≥0) * dist w₁ w₂ := by push_cast; ring).continuous
  obtain ⟨B, hB_ae, hae_B, hB_map⟩ :=
    map_brownianBridge_one_eq_pinnedBridgeLaw_volume isBrownianReal_gluedWienerProcess
  have hlaw_w := hasLaw_unitIntervalRestrict_stdWienerMeasure
    isPreBrownianReal_gluedWienerProcess continuous_gluedWienerProcess
  have hae_eq : (continuousMapCube01OneEquiv ∘ B) =ᵐ[stdWienerInfinitePi]
      (chord ∘ unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess) := by
    filter_upwards [hae_B] with ω hω
    ext t
    have hle : Real.toNNReal (t : ℝ) ≤ 1 := Real.toNNReal_le_one.mpr t.property.2
    have ht_eq : (⟨t.val, t.property.1⟩ : ℝ≥0) = Real.toNNReal (t : ℝ) := by
      ext; exact (Real.coe_toNNReal _ t.property.1).symm
    have h1_eq : (⟨(1 : I).val, (1 : I).property.1⟩ : ℝ≥0) = 1 := by ext; simp
    change B ω (fun _ ↦ t) = _
    rw [hω (fun _ ↦ t), brownianBridge_of_le zero_lt_one hle, Real.coe_toNNReal _ t.property.1,
      NNReal.coe_one, div_one]
    change _ = unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess ω t -
      (t : ℝ) * unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess ω 1
    rw [unitIntervalRestrict_apply, unitIntervalRestrict_apply, ht_eq, h1_eq]; rfl
  rw [← hB_map, AEMeasurable.map_map_of_aemeasurable
      continuousMapCube01OneEquiv.continuous.measurable.aemeasurable hB_ae,
    Measure.map_congr hae_eq, ← AEMeasurable.map_map_of_aemeasurable
      hchord_cont.measurable.aemeasurable hlaw_w.aemeasurable, hlaw_w.map_eq]

/-- **One-dimensional uniform specialization (supremum-norm law)**: for any standard Brownian motion
`W : ℝ≥0 → Ω → ℝ` satisfying `IsBrownianReal W P`, the supremum
`ω ↦ ⨆ t : ℝ≥0, |brownianBridge 1 W t ω|` has the same law as `f ↦ ‖f‖` under
`pinnedBridgeLaw (volume : Measure (Cube01 1)) continuous_cubeCdf_volume`. -/
theorem hasLaw_norm_brownianBridge_one_pinnedBridgeLaw_volume
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    HasLaw (fun ω ↦ ⨆ t : ℝ≥0, |brownianBridge 1 W t ω|)
      ((pinnedBridgeLaw (volume : Measure (Cube01 1))
        continuous_cubeCdf_volume : Measure C(Cube01 1, ℝ)).map (fun f ↦ ‖f‖)) P := by
  obtain ⟨B, hB_ae, hae_B, hB_map⟩ := map_brownianBridge_one_eq_pinnedBridgeLaw_volume hW
  have hae_eq : (fun ω ↦ ⨆ t : ℝ≥0, |brownianBridge 1 W t ω|) =ᵐ[P] fun ω ↦ ‖B ω‖ := by
    filter_upwards [hae_B] with ω hω
    have hpt_le (t : ℝ≥0) : |brownianBridge 1 W t ω| ≤ ‖B ω‖ := by
      rcases lt_or_ge t 1 with hlt | hge
      · let x : Cube01 1 := fun _ ↦ ⟨(t : ℝ), t.coe_nonneg, by exact_mod_cast hlt.le⟩
        rw [show brownianBridge 1 W t ω = B ω x by rw [hω x]; simp [x], ← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (B ω) x
      · rw [brownianBridge_of_ge hge, abs_zero]; exact norm_nonneg (B ω)
    exact le_antisymm (ciSup_le hpt_le)
      ((ContinuousMap.norm_le _ (Real.iSup_nonneg fun _ ↦ abs_nonneg _)).mpr fun x ↦ by
        rw [Real.norm_eq_abs, hω x]
        exact le_ciSup ⟨‖B ω‖, by rintro _ ⟨t, rfl⟩; exact hpt_le t⟩ (Real.toNNReal (x 0 : ℝ)))
  have hnorm_ae : AEMeasurable (fun ω ↦ ‖B ω‖) P :=
    continuous_norm.measurable.comp_aemeasurable hB_ae
  refine ⟨hnorm_ae.congr hae_eq.symm, ?_⟩
  rw [Measure.map_congr hae_eq, ← hB_map]
  exact (AEMeasurable.map_map_of_aemeasurable continuous_norm.measurable.aemeasurable hB_ae).symm

end PinnedGaussianBridge

end ProbabilityTheory
