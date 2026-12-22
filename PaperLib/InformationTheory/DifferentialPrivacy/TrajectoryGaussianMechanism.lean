module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# The Gaussian Mechanism for Approximate Differential Privacy

This module develops the analytic, finite-dimensional, and infinite-horizon trajectory theory of
the Gaussian mechanism for $(\varepsilon, \delta)$-approximate differential privacy on top of
`InformationTheory.IsApproxIndistinguishable`, `ProbabilityTheory.gaussianReal`,
`MeasureTheory.Measure.quantile`, `MeasureTheory.Measure.infinitePi`, `EuclideanSpace`, and `lp`:

1. **Standard normal tail calibration and Gaussian mechanism noise scale**:
   certified lower bound $1 / 10 < 1 - \Phi(1)$ and quantile lower bound
   $1 < \Phi^{-1}(1 - \delta)$ for $\delta \in (0, 1 / 10]$, together with the Balle--Wang analytic
   Gaussian mechanism noise scale
   $\sigma / \Delta = \mathrm{gaussianMechanismScale}(\delta, \varepsilon) =
   \bigl(\Phi^{-1}(1 - \delta) + \sqrt{\Phi^{-1}(1 - \delta)^2 + 2\varepsilon}\bigr) /
   (2\varepsilon)$, including positivity, the tail-threshold identity
   $\varepsilon c - (2c)^{-1} = \Phi^{-1}(1 - \delta)$, and strict sub-Laplace reciprocal scale
   $c^{-1} < \varepsilon$ for $\delta \in (0, 1 / 10]$.
2. **Finite-dimensional product Gaussian $(\varepsilon, \delta)$-indistinguishability**:
   `InformationTheory.gaussianPiMeasure` on $\iota \to \mathbb{R}$ for finite $\iota$, privacy-loss
   decomposition into tail and bounded-likelihood events via 1D Gaussian affine projections and
   Radon--Nikodym densities, establishing $(\varepsilon, \delta)$-indistinguishability whenever
   $\|m_1 - m_2\|_2 \le \Delta$ and $\sigma \ge \Delta \cdot \mathrm{gaussianMechanismScale}(\delta,
   \varepsilon)$, paired with an explicit counterexample below the threshold.
3. **Infinite-horizon trajectory Gaussian mechanism**:
   `InformationTheory.TrajSeq`, `InformationTheory.TrajL2`, $\beta$-adjacency
   `InformationTheory.IsTrajAdjacent`, trajectory $\ell^2$-sensitivity
   `InformationTheory.trajSensitivity` and unit sensitivity `InformationTheory.unitTrajSensitivity`
   (equating `trajSensitivity β G = β * ‖G‖` for bounded linear operators $G$), infinite product
   Gaussian noise `InformationTheory.trajGaussianNoise` and mechanism
   `InformationTheory.trajGaussianMechanism` on
   $\mathbb{N} \times \mathrm{Fin}\,n_y \to \mathbb{R}$,
   and cylinder-algebra measure-density extension of $(\varepsilon, \delta)$-differential privacy
   to infinite-horizon $\ell^2$ trajectories.

## Main declarations

- `InformationTheory.one_tenth_lt_one_sub_cdf_gaussianReal_one`,
  `InformationTheory.one_lt_quantile_gaussianReal_one_sub_of_le_one_tenth`,
  `InformationTheory.gaussianMechanismScale`,
  `InformationTheory.gaussianMechanismScale_pos`,
  `InformationTheory.gaussianMechanismScale_tail_identity`,
  `InformationTheory.inv_gaussianMechanismScale_lt`:
  certified standard normal tail/quantile bounds and Balle--Wang analytic Gaussian mechanism scale.
- `InformationTheory.gaussianPiMeasure`, `InformationTheory.isProbabilityMeasure_gaussianPiMeasure`,
  `InformationTheory.gaussianPiMeasure_map_add_const`,
  `InformationTheory.isApproxIndistinguishable_gaussianPiMeasure`,
  `InformationTheory.exists_not_isApproxIndistinguishable_gaussianReal_below`:
  product Gaussian noise laws, $(\varepsilon, \delta)$-indistinguishability under $\ell_2$-mean
  shift bounds, and sub-threshold counterexample.
- `InformationTheory.TrajSeq`, `InformationTheory.TrajL2`, `InformationTheory.IsTrajAdjacent`,
  `InformationTheory.trajSensitivity`, `InformationTheory.unitTrajSensitivity`,
  `InformationTheory.trajSensitivity_continuousLinearMap`, `InformationTheory.trajGaussianNoise`,
  `InformationTheory.trajGaussianMechanism`,
  `InformationTheory.isApproxIndistinguishable_trajGaussianMechanism`,
  `InformationTheory.isTrajApproxDP_gaussianMechanism`,
  `InformationTheory.isTrajApproxDP_gaussianMechanism_linear`:
  infinite-horizon $\ell^2$ trajectory spaces, $\beta$-adjacency, sensitivity, and trajectory
  Gaussian differential privacy for nonlinear and continuous linear operators.

## References

* Raman Goyal, Dhrubajit Chowdhury, Shantanu Rane, *System Design Approach for Control of
  Differentially Private Dynamical Systems*, arXiv:2403.08065 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology symmDiff

namespace InformationTheory

/-! ### Standard normal tail calibration and Gaussian mechanism noise scale -/

section TailAndScale

/-- Certified lower bound $(1 / 10 : \mathbb{R}) < 1 - \Phi(1)$ for the standard normal upper tail,
obtained from the alternating power-series upper bound on $\Phi(1) - 1 / 2$ and $3.14 < \pi$. -/
theorem one_tenth_lt_one_sub_cdf_gaussianReal_one :
    (1 / 10 : ℝ) < 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 := by
  have hseries := TauCeti.Probability.cdf_gaussianReal_sub_half_le_mul_sum_range_two_mul_add_one
    (r := 1) (by norm_num) (by norm_num) 0
  simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, mul_one, div_one] at hseries
  have hsqrt : (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_d2]
  have hdiv : 1 / Real.sqrt (2 * Real.pi) < 2 / 5 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

private lemma quantile_gaussianReal_one_sub_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 2)) :
    0 < (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) := by
  by_contra! hle
  have hcdf := (Measure.quantile_le_iff (ProbabilityTheory.gaussianReal 0 1)
    (by linarith [hδ.2]) (by linarith [hδ.1])).mp hle
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hcdf
  linarith [hδ.2]

/-- For every $\delta \in (0, 1 / 10]$, the standard normal upper-tail quantile exceeds $1$:
$1 < \Phi^{-1}(1 - \delta)$. -/
theorem one_lt_quantile_gaussianReal_one_sub_of_le_one_tenth
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 (1 / 10)) :
    1 < (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) := by
  by_contra! hle
  have hcdf := (Measure.quantile_le_iff (ProbabilityTheory.gaussianReal 0 1)
    (by linarith [hδ.2]) (by linarith [hδ.1])).mp hle
  linarith [one_tenth_lt_one_sub_cdf_gaussianReal_one, hδ.2]

/-- Balle--Wang analytic Gaussian mechanism noise-to-sensitivity scale
$c(\delta, \varepsilon) := \bigl(\Phi^{-1}(1 - \delta) +
\sqrt{\Phi^{-1}(1 - \delta)^2 + 2\varepsilon}\bigr) / (2\varepsilon)$. -/
def gaussianMechanismScale (δ ε : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) +
    √((ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) ^ 2 + 2 * ε)) / (2 * ε)

/-- Unfolding formula for `InformationTheory.gaussianMechanismScale`. -/
lemma gaussianMechanismScale_def (δ ε : ℝ) :
    gaussianMechanismScale δ ε =
      ((ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) +
        √((ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) ^ 2 + 2 * ε)) / (2 * ε) := rfl

/-- For $\varepsilon > 0$ and $\delta \in (0, 1 / 2)$, the Gaussian mechanism noise scale
`gaussianMechanismScale δ ε` is strictly positive. -/
lemma gaussianMechanismScale_pos {δ ε : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 (1 / 2)) :
    0 < gaussianMechanismScale δ ε := by
  have hz : 0 < (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) :=
    quantile_gaussianReal_one_sub_pos hδ
  rw [gaussianMechanismScale_def]
  positivity

/-- Exact privacy-loss threshold identity for the Gaussian mechanism scale: for every
$\varepsilon > 0$, $\varepsilon \cdot \mathrm{gaussianMechanismScale}(\delta, \varepsilon) -
(2 \cdot \mathrm{gaussianMechanismScale}(\delta, \varepsilon))^{-1} = \Phi^{-1}(1 - \delta)$. -/
theorem gaussianMechanismScale_tail_identity {δ ε : ℝ} (hε : 0 < ε) :
    ε * gaussianMechanismScale δ ε - (2 * gaussianMechanismScale δ ε)⁻¹ =
      (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) := by
  generalize hz : (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) = z
  have hs_sq : √(z ^ 2 + 2 * ε) ^ 2 = z ^ 2 + 2 * ε := Real.sq_sqrt (by positivity)
  have hzs_pos : 0 < z + √(z ^ 2 + 2 * ε) := by
    have hlt : |z| < √(z ^ 2 + 2 * ε) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith)
    linarith [neg_abs_le z]
  rw [gaussianMechanismScale_def, hz]
  generalize √(z ^ 2 + 2 * ε) = s at hs_sq hzs_pos ⊢
  rw [show 2 * ((z + s) / (2 * ε)) = (z + s) / ε by field_simp [hε.ne'], inv_div]
  field_simp [hε.ne', hzs_pos.ne']
  linear_combination hs_sq

/-- For $\delta \in (0, 1 / 10]$ and $\varepsilon > 0$, the reciprocal Gaussian mechanism scale is
strictly smaller than $\varepsilon$: $(\mathrm{gaussianMechanismScale}(\delta, \varepsilon))^{-1} <
\varepsilon$. -/
theorem inv_gaussianMechanismScale_lt {δ ε : ℝ} (hδ : δ ∈ Set.Ioc 0 (1 / 10)) (hε : 0 < ε) :
    (gaussianMechanismScale δ ε)⁻¹ < ε := by
  have hz : 1 < (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) :=
    one_lt_quantile_gaussianReal_one_sub_of_le_one_tenth hδ
  have hs : 1 < √((ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) ^ 2 + 2 * ε) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hnum : 2 < (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) +
      √((ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) ^ 2 + 2 * ε) := by linarith
  have hscale : 1 / ε < gaussianMechanismScale δ ε := by
    rw [gaussianMechanismScale_def, div_lt_div_iff₀ hε (by positivity)]
    nlinarith
  have hpos_inv : 0 < 1 / ε := one_div_pos.mpr hε
  simpa using inv_strictAnti₀ hpos_inv hscale

end TailAndScale

/-! ### Finite-dimensional product Gaussian $(\varepsilon, \delta)$-indistinguishability -/

section FiniteProductGaussian

/-- Product Gaussian distribution $\bigotimes_{i \in \iota} \mathcal{N}(m_i, v)$ on
$\iota \to \mathbb{R}$ for a finite index type $\iota$. -/
def gaussianPiMeasure {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun i ↦ ProbabilityTheory.gaussianReal (m i) v

/-- Unfolding formula for `InformationTheory.gaussianPiMeasure`. -/
lemma gaussianPiMeasure_def {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ℝ≥0) :
    gaussianPiMeasure m v = Measure.pi fun i ↦ ProbabilityTheory.gaussianReal (m i) v := rfl

/-- For every mean vector $m : \iota \to \mathbb{R}$ and variance $v \in \mathbb{R}_{\ge 0}$,
`gaussianPiMeasure m v` is a probability measure. -/
instance isProbabilityMeasure_gaussianPiMeasure {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianPiMeasure m v) := by
  rw [gaussianPiMeasure_def]
  infer_instance

/-- Translating `gaussianPiMeasure m v` by a constant vector $y$ shifts the mean to $m + y$. -/
@[simp]
lemma gaussianPiMeasure_map_add_const {ι : Type*} [Fintype ι] (m y : ι → ℝ) (v : ℝ≥0) :
    (gaussianPiMeasure m v).map (· + y) = gaussianPiMeasure (m + y) v := by
  rw [gaussianPiMeasure_def, gaussianPiMeasure_def]
  have hpi := Measure.pi_map_pi
    (μ := fun i ↦ ProbabilityTheory.gaussianReal (m i) v)
    (f := fun i x ↦ x + y i) (fun _ ↦ (measurable_id.add_const _).aemeasurable)
  change (Measure.pi fun i ↦ ProbabilityTheory.gaussianReal (m i) v).map
      (fun x i ↦ x i + y i) =
    Measure.pi fun i ↦ ProbabilityTheory.gaussianReal ((m + y) i) v
  simpa [ProbabilityTheory.gaussianReal_map_add_const] using hpi

private lemma hasLaw_finset_sum_mul_gaussianPiMeasure {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (v : ℝ≥0) (c : ι → ℝ) (s : Finset ι) :
    HasLaw (fun y : ι → ℝ ↦ ∑ i ∈ s, c i * y i)
      (ProbabilityTheory.gaussianReal (∑ i ∈ s, c i * m i)
        (∑ i ∈ s, NNReal.mk (c i ^ 2) (sq_nonneg (c i)) * v))
      (gaussianPiMeasure m v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ProbabilityTheory.gaussianReal_zero_var]
    refine ⟨measurable_const.aemeasurable, ?_⟩
    simp only [Measure.map_const, measure_univ, one_smul]
  | insert a s ha ih =>
    have hmeas : Measurable (fun y : ι → ℝ ↦ ∑ i ∈ insert a s, c i * y i) := by
      refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
      exact measurable_const.mul (measurable_pi_apply i)
    refine ⟨hmeas.aemeasurable, ?_⟩
    have hfun : (fun y : ι → ℝ ↦ ∑ i ∈ insert a s, c i * y i) =
        (fun y : ι → ℝ ↦ c a * y a) + (fun y : ι → ℝ ↦ ∑ i ∈ s, c i * y i) := by
      ext y
      simp [Finset.sum_insert ha]
    have hXa : HasLaw (fun y : ι → ℝ ↦ c a * y a)
        (ProbabilityTheory.gaussianReal (c a * m a) (NNReal.mk (c a ^ 2) (sq_nonneg (c a)) * v))
        (gaussianPiMeasure m v) :=
      ProbabilityTheory.gaussianReal_const_mul
        (measurePreserving_eval (fun i ↦ ProbabilityTheory.gaussianReal (m i) v) a).hasLaw (c a)
    have hind : iIndepFun (fun i (y : ι → ℝ) ↦ c i * y i) (gaussianPiMeasure m v) := by
      rw [gaussianPiMeasure_def]
      exact iIndepFun_pi (X := fun i x ↦ c i * x) fun i ↦
        (measurable_const.mul measurable_id).aemeasurable
    have hind_sum : IndepFun (fun y : ι → ℝ ↦ c a * y a)
        (fun y : ι → ℝ ↦ ∑ i ∈ s, c i * y i) (gaussianPiMeasure m v) := by
      have h1 := hind.indepFun_finsetSum_of_notMem
        (fun i ↦ measurable_const.mul (measurable_pi_apply i)) ha
      have hsum_eq : (∑ j ∈ s, fun y : ι → ℝ ↦ c j * y j) = fun y ↦ ∑ i ∈ s, c i * y i := by
        ext y
        simp
      rw [← hsum_eq]
      exact h1.symm
    rw [hfun, ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hind_sum hXa ih,
      Finset.sum_insert ha, Finset.sum_insert ha]

private lemma gaussianReal_eq_withDensity_gaussianReal (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ProbabilityTheory.gaussianReal m₁ v =
      (ProbabilityTheory.gaussianReal m₂ v).withDensity
        (fun x ↦ ENNReal.ofReal
          (Real.exp ((m₁ - m₂) / (v : ℝ) * (x - (m₁ + m₂) / 2)))) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let r : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp ((m₁ - m₂) / (v : ℝ) * (x - (m₁ + m₂) / 2)))
  have hr_meas : Measurable r := by fun_prop
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero m₁ hv,
    ProbabilityTheory.gaussianReal_of_var_ne_zero m₂ hv,
    ← withDensity_mul _ (ProbabilityTheory.measurable_gaussianPDF m₂ v) hr_meas]
  congr 1
  ext x
  rw [Pi.mul_apply, ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDF_def,
    ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg m₂ v x)]
  refine congrArg ENNReal.ofReal ?_
  simp only [ProbabilityTheory.gaussianPDFReal_def]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  refine congrArg (fun t ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp t) ?_
  field_simp [hv_pos.ne']
  ring

private lemma gaussianPiMeasure_eq_withDensity {ι : Type*} [Fintype ι]
    (m₁ m₂ : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianPiMeasure m₁ v =
      (gaussianPiMeasure m₂ v).withDensity
        (fun y ↦ ENNReal.ofReal
          (Real.exp (∑ i, (m₁ i - m₂ i) / (v : ℝ) * (y i - (m₁ i + m₂ i) / 2)))) := by
  rw [gaussianPiMeasure_def, gaussianPiMeasure_def]
  have hfac : ∀ i, ProbabilityTheory.gaussianReal (m₁ i) v =
      (ProbabilityTheory.gaussianReal (m₂ i) v).withDensity
        (fun x ↦ ENNReal.ofReal
          (Real.exp ((m₁ i - m₂ i) / (v : ℝ) * (x - (m₁ i + m₂ i) / 2)))) :=
    fun i ↦ gaussianReal_eq_withDensity_gaussianReal (m₁ i) (m₂ i) hv
  have : ∀ i, SigmaFinite ((ProbabilityTheory.gaussianReal (m₂ i) v).withDensity
      (fun x ↦ ENNReal.ofReal
        (Real.exp ((m₁ i - m₂ i) / (v : ℝ) * (x - (m₁ i + m₂ i) / 2))))) := by
    intro i
    rw [← hfac i]
    infer_instance
  simp_rw [hfac]
  rw [TauCeti.pi_withDensity (fun i ↦ ProbabilityTheory.gaussianReal (m₂ i) v)
    (fun i ↦ by fun_prop)]
  congr 1
  ext y
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.exp_nonneg _)]

private lemma gaussianPiMeasure_measureReal_le {ι : Type*} [Fintype ι]
    {ε δ Δ σ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 (1 / 2)) (hΔ : 0 ≤ Δ)
    (hσ_pos : 0 < σ) (hσ : Δ * gaussianMechanismScale δ ε ≤ σ)
    (m₁ m₂ : ι → ℝ) (hm : ∑ i, (m₁ i - m₂ i) ^ 2 ≤ Δ ^ 2)
    {E : Set (ι → ℝ)} (hE : MeasurableSet E) :
    (gaussianPiMeasure m₁ ⟨σ ^ 2, sq_nonneg σ⟩).real E ≤
      Real.exp ε * (gaussianPiMeasure m₂ ⟨σ ^ 2, sq_nonneg σ⟩).real E + δ := by
  classical
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  set P : Measure (ι → ℝ) := gaussianPiMeasure m₁ v
  set Q : Measure (ι → ℝ) := gaussianPiMeasure m₂ v
  have hv_ne : v ≠ 0 := by
    intro h
    have hcoe : σ ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  let L : (ι → ℝ) → ℝ := fun y ↦
    ∑ i, (m₁ i - m₂ i) / σ ^ 2 * (y i - (m₁ i + m₂ i) / 2)
  have hL_meas : Measurable L := by
    refine Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
    exact measurable_const.mul ((measurable_pi_apply i).sub_const _)
  let A : Set (ι → ℝ) := { y | ε < L y }
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hL_meas
  have hP_tail : P.real A ≤ δ := by
    set dsq : ℝ := ∑ i, (m₁ i - m₂ i) ^ 2
    by_cases hdsq : dsq = 0
    · have hzero : ∀ i ∈ (Finset.univ : Finset ι), (m₁ i - m₂ i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hdsq
      have hL0 : ∀ y, L y = 0 := fun y ↦ Finset.sum_eq_zero fun i hi ↦ by
        have hmi : m₁ i - m₂ i = 0 := sq_eq_zero_iff.mp (hzero i hi)
        simp [hmi]
      have hA_empty : A = ∅ := by
        ext y
        simp [A, hL0 y, hε.not_gt]
      rw [hA_empty, measureReal_empty]
      exact hδ.1.le
    · have hdsq_pos : 0 < dsq := lt_of_le_of_ne
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hdsq)
      set d : ℝ := √dsq
      have hd_pos : 0 < d := Real.sqrt_pos.mpr hdsq_pos
      have hd_sq : d ^ 2 = dsq := Real.sq_sqrt hdsq_pos.le
      have hd_le : d ≤ Δ := by
        rw [← Real.sqrt_sq hΔ]
        exact Real.sqrt_le_sqrt hm
      let c : ι → ℝ := fun i ↦ (m₁ i - m₂ i) / σ ^ 2
      let b : ℝ := -∑ i, c i * ((m₁ i + m₂ i) / 2)
      have hL_eq : L = fun y ↦ (∑ i, c i * y i) + b := by
        ext y
        simp only [L, c, b, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hmean : (∑ i, c i * m₁ i) + b = dsq / (2 * σ ^ 2) := by
        simp only [c, b, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, dsq,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hvar_coe : ((∑ i : ι, NNReal.mk (c i ^ 2) (sq_nonneg (c i)) * v : ℝ≥0) : ℝ) =
          dsq / σ ^ 2 := by
        rw [NNReal.coe_sum]
        simp only [NNReal.coe_mul, dsq, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change c i ^ 2 * σ ^ 2 = (m₁ i - m₂ i) ^ 2 / σ ^ 2
        simp only [c]
        field_simp [hσ_pos.ne']
      let vL : ℝ≥0 := ⟨dsq / σ ^ 2, by positivity⟩
      have hvL_coe : (vL : ℝ) = dsq / σ ^ 2 := rfl
      have hvL_eq : (∑ i : ι, NNReal.mk (c i ^ 2) (sq_nonneg (c i)) * v) = vL :=
        NNReal.coe_injective hvar_coe
      have hvL_ne : vL ≠ 0 := by
        intro h
        have hcoe : dsq / σ ^ 2 = 0 := congrArg NNReal.toReal h
        have hdiv : 0 < dsq / σ ^ 2 := div_pos hdsq_pos (sq_pos_of_pos hσ_pos)
        linarith
      have hLaw_sum := hasLaw_finset_sum_mul_gaussianPiMeasure m₁ v c Finset.univ
      have hLaw_L : HasLaw L (ProbabilityTheory.gaussianReal (dsq / (2 * σ ^ 2)) vL) P := by
        rw [hL_eq, ← hmean, ← hvL_eq]
        exact ProbabilityTheory.gaussianReal_add_const hLaw_sum b
      have hA_eq : A = { y | L y ∈ Set.Ioi ε } := rfl
      rw [hA_eq, hLaw_L.measureReal_eq (p := fun z : ℝ ↦ z ∈ Set.Ioi ε) measurableSet_Ioi,
        Set.ofPred_mem_eq, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ hvL_ne ε]
      have hsqrt_vL : √(vL : ℝ) = d / σ := by
        rw [hvL_coe, Real.sqrt_div hdsq_pos.le, Real.sqrt_sq hσ_pos.le]
      have harg : (dsq / (2 * σ ^ 2) - ε) / √(vL : ℝ) =
          -(ε * (σ / d) - (2 * (σ / d))⁻¹) := by
        rw [hsqrt_vL, ← hd_sq]
        field_simp [hσ_pos.ne', hd_pos.ne']
        ring
      rw [harg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      set sc : ℝ := gaussianMechanismScale δ ε
      have hsc_pos : 0 < sc := gaussianMechanismScale_pos hε hδ
      have hsc_le : sc ≤ σ / d := by
        rw [le_div_iff₀ hd_pos, mul_comm sc d]
        have h1 : d * sc ≤ Δ * sc := mul_le_mul_of_nonneg_right hd_le hsc_pos.le
        have h2 : Δ * sc ≤ σ := hσ
        exact h1.trans h2
      have hthresh : (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) ≤
          ε * (σ / d) - (2 * (σ / d))⁻¹ := by
        rw [← gaussianMechanismScale_tail_identity hε]
        have h1 : ε * sc ≤ ε * (σ / d) := mul_le_mul_of_nonneg_left hsc_le hε.le
        have h2 : (2 * (σ / d))⁻¹ ≤ (2 * sc)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
        linarith
      have hcdf := (Measure.quantile_le_iff (ProbabilityTheory.gaussianReal 0 1)
        (by linarith [hδ.2]) (by linarith [hδ.1])).mp hthresh
      linarith
  have hP_body : P.real (E ∩ Aᶜ) ≤ Real.exp ε * Q.real E := by
    have hPQ : P = Q.withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (L y))) :=
      gaussianPiMeasure_eq_withDensity m₁ m₂ hv_ne
    have h_enn : P (E ∩ Aᶜ) ≤ ENNReal.ofReal (Real.exp ε) * Q E := by
      rw [hPQ, withDensity_apply _ (hE.inter hA_meas.compl)]
      calc
        ∫⁻ y in E ∩ Aᶜ, ENNReal.ofReal (Real.exp (L y)) ∂Q
            ≤ ∫⁻ _ in E ∩ Aᶜ, ENNReal.ofReal (Real.exp ε) ∂Q := by
          refine setLIntegral_mono_ae (by fun_prop) (ae_of_all Q fun y hy ↦ ?_)
          have hy_le : L y ≤ ε := not_lt.mp hy.2
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hy_le)
        _ = ENNReal.ofReal (Real.exp ε) * Q (E ∩ Aᶜ) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (Real.exp ε) * Q E := by
          gcongr
          exact Set.inter_subset_left
    have h_real := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q E)) h_enn
    rwa [← measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg ε), ← measureReal_def] at h_real
  have hsplit : P.real E = P.real (E ∩ A) + P.real (E ∩ Aᶜ) := by
    rw [← measureReal_inter_add_sdiff hA_meas, Set.sdiff_eq]
  have hP_EA : P.real (E ∩ A) ≤ δ :=
    (measureReal_mono Set.inter_subset_right).trans hP_tail
  linarith

/-- **Finite-dimensional Gaussian mechanism privacy theorem**: for $\varepsilon > 0$,
$\delta \in (0, 1 / 2)$, $\Delta \ge 0$, and $\sigma \ge \Delta \cdot
\mathrm{gaussianMechanismScale}(\delta, \varepsilon)$ ($\sigma > 0$), two product Gaussian
distributions on $\iota \to \mathbb{R}$ with variance $\sigma^2$ whose mean vectors satisfy
$\sum_{i \in \iota} (m_1(i) - m_2(i))^2 \le \Delta^2$ are
$(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_gaussianPiMeasure {ι : Type*} [Fintype ι]
    {ε δ Δ σ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 (1 / 2)) (hΔ : 0 ≤ Δ)
    (hσ_pos : 0 < σ) (hσ : Δ * gaussianMechanismScale δ ε ≤ σ)
    (m₁ m₂ : ι → ℝ) (hm : ∑ i, (m₁ i - m₂ i) ^ 2 ≤ Δ ^ 2) :
    IsApproxIndistinguishable ε δ
      (gaussianPiMeasure m₁ ⟨σ ^ 2, sq_nonneg σ⟩)
      (gaussianPiMeasure m₂ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have hm' : ∑ i, (m₂ i - m₁ i) ^ 2 ≤ Δ ^ 2 := by
    have heq : (∑ i, (m₂ i - m₁ i) ^ 2) = ∑ i, (m₁ i - m₂ i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rwa [heq]
  have _ : IsProbabilityMeasure (gaussianPiMeasure m₁ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    isProbabilityMeasure_gaussianPiMeasure m₁ _
  have _ : IsProbabilityMeasure (gaussianPiMeasure m₂ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    isProbabilityMeasure_gaussianPiMeasure m₂ _
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  exact ⟨gaussianPiMeasure_measureReal_le hε hδ hΔ hσ_pos hσ m₁ m₂ hm hE,
    gaussianPiMeasure_measureReal_le hε hδ hΔ hσ_pos hσ m₂ m₁ hm' hE⟩

/-- **Sub-threshold counterexample for the Gaussian mechanism**: at $\varepsilon = 1$,
$\delta = 1 / 100$, $\Delta = 1 / 10$, and
$\sigma = (1 / 100) \cdot \mathrm{gaussianMechanismScale}(1 / 100, 1) < \Delta \cdot
\mathrm{gaussianMechanismScale}(\delta, \varepsilon)$, the univariate Gaussian laws
$\mathcal{N}(\Delta, \sigma^2)$ and $\mathcal{N}(0, \sigma^2)$ fail
$(\varepsilon, \delta)$-indistinguishability. -/
theorem exists_not_isApproxIndistinguishable_gaussianReal_below :
    ∃ ε δ Δ σ : ℝ, 0 < ε ∧ δ ∈ Set.Ioo 0 (1 / 2) ∧ 0 < Δ ∧ 0 < σ ∧
      σ < Δ * gaussianMechanismScale δ ε ∧
      ¬ IsApproxIndistinguishable ε δ
        (ProbabilityTheory.gaussianReal Δ ⟨σ ^ 2, sq_nonneg σ⟩)
        (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
  set ε : ℝ := 1
  set δ : ℝ := 1 / 100
  set Δ : ℝ := 1 / 10
  set c : ℝ := gaussianMechanismScale δ ε
  set σ : ℝ := (1 / 100) * c
  have hε : 0 < ε := by norm_num
  have hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hc_pos : 0 < c := gaussianMechanismScale_pos hε hδ
  have hσ_pos : 0 < σ := by positivity
  have hσ_lt : σ < Δ * c := by
    simp only [σ, Δ]
    nlinarith
  refine ⟨ε, δ, Δ, σ, hε, hδ, by norm_num, hσ_pos, hσ_lt, fun hInd ↦ ?_⟩
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := by
    intro h
    have hcoe : σ ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hsqrt_v : √(v : ℝ) = σ := Real.sqrt_sq hσ_pos.le
  set x₀ : ℝ := Δ / 2 + σ ^ 2 / Δ
  let E : Set ℝ := Set.Ioi x₀
  have hE : MeasurableSet E := measurableSet_Ioi
  have hIndE := (hInd.approxIndistinguishableReal hE).1
  set z : ℝ := (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ)
  have hz_gt : 1 < z :=
    one_lt_quantile_gaussianReal_one_sub_of_le_one_tenth ⟨by norm_num, by norm_num⟩
  have hz_le : z ≤ 4 := by
    rw [Measure.quantile_le_iff (ProbabilityTheory.gaussianReal 0 1)
      (by simp only [δ]; norm_num) (by simp only [δ]; norm_num)]
    have hchern :=
      TauCeti.Probability.one_sub_cdf_gaussianReal_le_exp_div_two (r := 4) (by norm_num)
    have hexp2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
    have hexp8 : (256 : ℝ) < Real.exp 8 := by
      calc
        (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
        _ < (Real.exp 1) ^ 8 := pow_lt_pow_left₀ hexp2 (by norm_num) (by norm_num)
        _ = Real.exp ((8 : ℕ) * 1) := (Real.exp_natCast_mul 8 1).symm
        _ = Real.exp 8 := by norm_num
    have hexp_neg8 : Real.exp (-(4 : ℝ) ^ 2 / 2) < 1 / 256 := by
      rw [show -(4 : ℝ) ^ 2 / 2 = -8 by norm_num, Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num) hexp8
    simp only [δ]
    linarith
  have hs_lt : √(z ^ 2 + 2 * ε) < 17 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  have hc_lt : c < 33 / 8 := by
    change (z + √(z ^ 2 + 2 * ε)) / (2 * ε) < 33 / 8
    have hε1 : ε = 1 := rfl
    rw [hε1] at hs_lt ⊢
    linarith
  set t : ℝ := σ / Δ
  have ht_pos : 0 < t := div_pos hσ_pos (by norm_num)
  have ht_lt : t < 33 / 80 := by
    have ht_eq : t = c / 10 := by
      simp only [t, σ, Δ]
      ring
    linarith
  have hP_ge : 1 / 2 ≤ (ProbabilityTheory.gaussianReal Δ v).real E := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf Δ hv_ne x₀, hsqrt_v]
    have hargP : (Δ - x₀) / σ = (2 * t)⁻¹ - t := by
      simp only [x₀, t, Δ]
      field_simp [hσ_pos.ne']
      ring
    have hargP_nonneg : 0 ≤ (2 * t)⁻¹ - t := by
      have hinv : (40 / 33 : ℝ) < (2 * t)⁻¹ := by
        rw [← one_div, lt_div_iff₀ (by positivity)]
        linarith
      linarith
    rw [hargP, ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hargP_nonneg
  have hQ_le : Real.exp ε * (ProbabilityTheory.gaussianReal 0 v).real E < 4 / 9 := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv_ne x₀, hsqrt_v]
    have hargQ : (0 - x₀) / σ = -(t + (2 * t)⁻¹) := by
      simp only [x₀, t, Δ]
      field_simp [hσ_pos.ne']
      ring
    have hargQ_gt : (3 / 2 : ℝ) < t + (2 * t)⁻¹ := by
      set a : ℝ := 33 / 80
      have hdiff : t + (2 * t)⁻¹ - (a + (2 * a)⁻¹) =
          (a - t) * ((2 * a * t)⁻¹ - 1) := by
        field_simp [ht_pos.ne']
        ring
      have h2at_lt : 2 * a * t < 1 := by
        have h1 : 2 * a * t < 2 * a * a := by
          gcongr
        have h2 : 2 * a * a < 1 := by
          simp only [a]
          norm_num
        exact h1.trans h2
      have hfac2 : 0 < (2 * a * t)⁻¹ - 1 := by
        rw [sub_pos, one_lt_inv₀ (by positivity)]
        exact h2at_lt
      have hprod_pos : 0 < (a - t) * ((2 * a * t)⁻¹ - 1) :=
        mul_pos (sub_pos.mpr ht_lt) hfac2
      have ha_gt : (3 / 2 : ℝ) < a + (2 * a)⁻¹ := by
        simp only [a]
        norm_num
      linarith
    have hchern := TauCeti.Probability.one_sub_cdf_gaussianReal_le_exp_div_two
      (r := t + (2 * t)⁻¹) (by linarith)
    have hsq_gt : (9 / 4 : ℝ) < (t + (2 * t)⁻¹) ^ 2 := by nlinarith
    have hexp_prod : Real.exp ε * (Real.exp (-(t + (2 * t)⁻¹) ^ 2 / 2) / 2) =
        Real.exp (1 - (t + (2 * t)⁻¹) ^ 2 / 2) / 2 := by
      rw [mul_div_assoc', ← Real.exp_add]
      congr 2
      simp only [ε]
      ring
    have hexp_lt : Real.exp (1 - (t + (2 * t)⁻¹) ^ 2 / 2) < 8 / 9 := by
      have harg_lt : 1 - (t + (2 * t)⁻¹) ^ 2 / 2 < -(1 / 8 : ℝ) := by linarith
      have h1 : Real.exp (1 - (t + (2 * t)⁻¹) ^ 2 / 2) < Real.exp (-(1 / 8 : ℝ)) :=
        Real.exp_lt_exp.mpr harg_lt
      have h2 : Real.exp (-(1 / 8 : ℝ)) ≤ 8 / 9 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
      exact h1.trans_le h2
    have hstep1 : Real.exp ε *
        (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (t + (2 * t)⁻¹)) ≤
        Real.exp ε * (Real.exp (-(t + (2 * t)⁻¹) ^ 2 / 2) / 2) :=
      mul_le_mul_of_nonneg_left hchern (Real.exp_nonneg ε)
    rw [hargQ, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    linarith
  simp only [δ] at hIndE
  linarith

end FiniteProductGaussian

/-! ### Infinite-horizon trajectory Gaussian mechanism -/

section TrajectoryMechanism

/-- Infinite-horizon sequence space $\mathbb{N} \to \mathbb{R}^n$ of $n$-dimensional state or
output vectors. -/
abbrev TrajSeq (n : ℕ) : Type := ℕ → EuclideanSpace ℝ (Fin n)

/-- Infinite-horizon $\ell^2$ trajectory space
$\ell^2(\mathbb{N}; \mathbb{R}^n) := \mathrm{lp}(\lambda \_ : \mathbb{N} \mapsto
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n), 2)$. -/
abbrev TrajL2 (n : ℕ) : Type := lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin n)) 2

/-- Two $\ell^2$ trajectories $v, w \in \ell^2(\mathbb{N}; \mathbb{R}^n)$ are
$\beta$-adjacent if $\|v - w\|_{\ell^2} \le \beta$. -/
def IsTrajAdjacent {n : ℕ} (β : ℝ) (v w : TrajL2 n) : Prop :=
  ‖v - w‖ ≤ β

/-- Unfolding formula for `InformationTheory.IsTrajAdjacent`. -/
lemma isTrajAdjacent_def {n : ℕ} (β : ℝ) (v w : TrajL2 n) :
    IsTrajAdjacent β v w = (‖v - w‖ ≤ β) := rfl

/-- Characterization of `InformationTheory.IsTrajAdjacent`. -/
@[simp, grind =]
lemma isTrajAdjacent_iff {n : ℕ} (β : ℝ) (v w : TrajL2 n) :
    IsTrajAdjacent β v w ↔ ‖v - w‖ ≤ β := Iff.rfl

/-- Symmetry of trajectory $\beta$-adjacency. -/
lemma isTrajAdjacent_symm {n : ℕ} {β : ℝ} {v w : TrajL2 n} (h : IsTrajAdjacent β v w) :
    IsTrajAdjacent β w v := by
  rwa [isTrajAdjacent_iff, norm_sub_rev]

/-- Reflexivity of trajectory $\beta$-adjacency whenever $\beta \ge 0$. -/
lemma isTrajAdjacent_refl {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (v : TrajL2 n) :
    IsTrajAdjacent β v v := by
  simpa [isTrajAdjacent_iff] using hβ

/-- Trajectory $\beta$-sensitivity
$\Delta_\beta(G) := \sup \{ \|G(x) - G(x')\|_{\ell^2} \mid \|x - x'\|_{\ell^2} \le \beta \}$
of an operator $G : \ell^2(\mathbb{N}; \mathbb{R}^{n_x}) \to
\ell^2(\mathbb{N}; \mathbb{R}^{n_y})$. -/
def trajSensitivity {nₓ n_y : ℕ} (β : ℝ) (G : TrajL2 nₓ → TrajL2 n_y) : ℝ :=
  sSup { r : ℝ | ∃ x x', IsTrajAdjacent β x x' ∧ r = ‖G x - G x'‖ }

/-- Unfolding formula for `InformationTheory.trajSensitivity`. -/
lemma trajSensitivity_def {nₓ n_y : ℕ} (β : ℝ) (G : TrajL2 nₓ → TrajL2 n_y) :
    trajSensitivity β G =
      sSup { r : ℝ | ∃ x x', IsTrajAdjacent β x x' ∧ r = ‖G x - G x'‖ } := rfl

/-- Unit-radius trajectory $\ell^2$-sensitivity $\Delta_1(G)$ of an operator
$G : \ell^2(\mathbb{N}; \mathbb{R}^{n_x}) \to \ell^2(\mathbb{N}; \mathbb{R}^{n_y})$. -/
def unitTrajSensitivity {nₓ n_y : ℕ} (G : TrajL2 nₓ → TrajL2 n_y) : ℝ :=
  trajSensitivity 1 G

/-- Unfolding formula for `InformationTheory.unitTrajSensitivity`. -/
lemma unitTrajSensitivity_def {nₓ n_y : ℕ} (G : TrajL2 nₓ → TrajL2 n_y) :
    unitTrajSensitivity G = trajSensitivity 1 G := rfl

/-- When the image differences of $G$ over $\beta$-adjacent trajectories are bounded above,
$\|G(x) - G(x')\|_{\ell^2} \le \Delta_\beta(G)$ for all $\beta$-adjacent $x, x'$. -/
lemma norm_sub_le_trajSensitivity {nₓ n_y : ℕ} {β : ℝ} {G : TrajL2 nₓ → TrajL2 n_y}
    (hBdd : BddAbove { r : ℝ | ∃ u u', IsTrajAdjacent β u u' ∧ r = ‖G u - G u'‖ })
    {x x' : TrajL2 nₓ} (hAdj : IsTrajAdjacent β x x') :
    ‖G x - G x'‖ ≤ trajSensitivity β G :=
  le_csSup hBdd ⟨x, x', hAdj, rfl⟩

private lemma bddAbove_trajSensitivity_continuousLinearMap {nₓ n_y : ℕ}
    (G : TrajL2 nₓ →L[ℝ] TrajL2 n_y) (β : ℝ) :
    BddAbove { r : ℝ | ∃ x x', IsTrajAdjacent β x x' ∧ r = ‖G x - G x'‖ } := by
  refine ⟨max 0 β * ‖G‖, ?_⟩
  rintro r ⟨x, x', hAdj, rfl⟩
  rw [← map_sub]
  calc
    ‖G (x - x')‖ ≤ ‖G‖ * ‖x - x'‖ := G.le_opNorm (x - x')
    _ ≤ ‖G‖ * max 0 β :=
      mul_le_mul_of_nonneg_left (hAdj.trans (le_max_right 0 β))
        (ContinuousLinearMap.opNorm_nonneg G)
    _ = max 0 β * ‖G‖ := mul_comm _ _

/-- For any bounded linear operator $G : \ell^2(\mathbb{N}; \mathbb{R}^{n_x}) \to_L
\ell^2(\mathbb{N}; \mathbb{R}^{n_y})$ and $\beta \ge 0$, the $\beta$-sensitivity equals
$\beta \|G\|$. -/
theorem trajSensitivity_continuousLinearMap {nₓ n_y : ℕ}
    (G : TrajL2 nₓ →L[ℝ] TrajL2 n_y) {β : ℝ} (hβ : 0 ≤ β) :
    trajSensitivity β G = β * ‖G‖ := by
  rw [trajSensitivity_def]
  set S : Set ℝ := { r : ℝ | ∃ x x', IsTrajAdjacent β x x' ∧ r = ‖G x - G x'‖ }
  have hBdd : BddAbove S := bddAbove_trajSensitivity_continuousLinearMap G β
  have h0_mem : (0 : ℝ) ∈ S := ⟨0, 0, isTrajAdjacent_refl hβ 0, by simp⟩
  have hS_nonempty : S.Nonempty := ⟨0, h0_mem⟩
  have hle : sSup S ≤ β * ‖G‖ := by
    refine csSup_le hS_nonempty ?_
    rintro r ⟨x, x', hAdj, rfl⟩
    rw [← map_sub]
    calc
      ‖G (x - x')‖ ≤ ‖G‖ * ‖x - x'‖ := G.le_opNorm (x - x')
      _ ≤ ‖G‖ * β := mul_le_mul_of_nonneg_left hAdj (ContinuousLinearMap.opNorm_nonneg G)
      _ = β * ‖G‖ := mul_comm _ _
  have hge : β * ‖G‖ ≤ sSup S := by
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · simpa using le_csSup hBdd h0_mem
    · have hsSup_nonneg : 0 ≤ sSup S := le_csSup hBdd h0_mem
      rw [← le_div_iff₀' hβ_pos]
      refine ContinuousLinearMap.opNorm_le_iff (div_nonneg hsSup_nonneg hβ_pos.le) |>.mpr
        fun u ↦ ?_
      by_cases hu : u = 0
      · simp [hu]
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        set w : TrajL2 nₓ := (β / ‖u‖) • u
        have hw_adj : IsTrajAdjacent β w 0 := by
          rw [isTrajAdjacent_iff, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ β hu_pos.ne']
        have hGw_mem : (β / ‖u‖) * ‖G u‖ ∈ S := by
          refine ⟨w, 0, hw_adj, ?_⟩
          rw [map_zero, sub_zero, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hGw_le : (β / ‖u‖) * ‖G u‖ ≤ sSup S := le_csSup hBdd hGw_mem
        rw [div_mul_eq_mul_div, div_le_iff₀ hu_pos] at hGw_le
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀' hβ_pos).mpr hGw_le
  exact le_antisymm hle hge

/-- For any bounded linear operator $G : \ell^2(\mathbb{N}; \mathbb{R}^{n_x}) \to_L
\ell^2(\mathbb{N}; \mathbb{R}^{n_y})$, the unit-radius trajectory sensitivity equals the
operator norm: $\Delta_1(G) = \|G\|$. -/
lemma unitTrajSensitivity_continuousLinearMap {nₓ n_y : ℕ}
    (G : TrajL2 nₓ →L[ℝ] TrajL2 n_y) :
    unitTrajSensitivity G = ‖G‖ := by
  simpa [unitTrajSensitivity_def] using trajSensitivity_continuousLinearMap G zero_le_one

/-- Infinite-horizon i.i.d. centered Gaussian trajectory noise on
$\mathbb{N} \times \mathrm{Fin}\,n \to \mathbb{R}$ with coordinate variance $v$. -/
def trajGaussianNoise (n : ℕ) (v : ℝ≥0) : Measure (ℕ × Fin n → ℝ) :=
  Measure.infinitePi fun _ ↦ ProbabilityTheory.gaussianReal 0 v

/-- Unfolding formula for `InformationTheory.trajGaussianNoise`. -/
lemma trajGaussianNoise_def (n : ℕ) (v : ℝ≥0) :
    trajGaussianNoise n v = Measure.infinitePi fun _ ↦ ProbabilityTheory.gaussianReal 0 v := rfl

/-- `trajGaussianNoise n v` is a probability measure on $\mathbb{N} \times \mathrm{Fin}\,n \to
\mathbb{R}$. -/
instance isProbabilityMeasure_trajGaussianNoise (n : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (trajGaussianNoise n v) := by
  rw [trajGaussianNoise_def]
  infer_instance

/-- Infinite-horizon trajectory Gaussian mechanism mapping an input trajectory
$x \in \ell^2(\mathbb{N}; \mathbb{R}^{n_x})$ to the law of
$(k, j) \mapsto G(x)(k)_j + W_{k,j}$ with $W \sim \mathrm{trajGaussianNoise}(n_y, v)$. -/
def trajGaussianMechanism {nₓ n_y : ℕ} (G : TrajL2 nₓ → TrajL2 n_y) (v : ℝ≥0)
    (x : TrajL2 nₓ) : Measure (ℕ × Fin n_y → ℝ) :=
  (trajGaussianNoise n_y v).map fun w p ↦ (G x p.1) p.2 + w p

/-- Unfolding formula for `InformationTheory.trajGaussianMechanism`. -/
lemma trajGaussianMechanism_def {nₓ n_y : ℕ} (G : TrajL2 nₓ → TrajL2 n_y) (v : ℝ≥0)
    (x : TrajL2 nₓ) :
    trajGaussianMechanism G v x =
      (trajGaussianNoise n_y v).map fun w p ↦ (G x p.1) p.2 + w p := rfl

private lemma trajGaussianMechanism_eq_infinitePi {nₓ n_y : ℕ}
    (G : TrajL2 nₓ → TrajL2 n_y) (v : ℝ≥0) (x : TrajL2 nₓ) :
    trajGaussianMechanism G v x =
      Measure.infinitePi
        (fun p : ℕ × Fin n_y ↦ ProbabilityTheory.gaussianReal ((G x p.1) p.2) v) := by
  have hmap := Measure.infinitePi_map_pi
    (X := fun _ : ℕ × Fin n_y ↦ ℝ) (Y := fun _ : ℕ × Fin n_y ↦ ℝ)
    (μ := fun _ : ℕ × Fin n_y ↦ ProbabilityTheory.gaussianReal 0 v)
    (f := fun p z ↦ (G x p.1) p.2 + z)
    (fun p ↦ measurable_id.const_add ((G x p.1) p.2))
  rw [trajGaussianMechanism_def, trajGaussianNoise_def, hmap]
  refine congrArg Measure.infinitePi (funext fun p ↦ ?_)
  simpa using ProbabilityTheory.gaussianReal_map_const_add (μ := 0) (v := v) ((G x p.1) p.2)

/-- `trajGaussianMechanism G v x` is a probability measure on
$\mathbb{N} \times \mathrm{Fin}\,n_y \to \mathbb{R}$. -/
instance isProbabilityMeasure_trajGaussianMechanism {nₓ n_y : ℕ}
    (G : TrajL2 nₓ → TrajL2 n_y) (v : ℝ≥0) (x : TrajL2 nₓ) :
    IsProbabilityMeasure (trajGaussianMechanism G v x) := by
  rw [trajGaussianMechanism_eq_infinitePi]
  infer_instance

private lemma lp_norm_sq_eq_tsum {n : ℕ} (u : TrajL2 n) :
    ‖u‖ ^ 2 = ∑' k : ℕ, ‖u k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u
  simpa using h

private lemma trajGaussianMechanism_measureReal_le {nₓ n_y : ℕ}
    (G : TrajL2 nₓ → TrajL2 n_y) {ε δ Δ σ : ℝ}
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 (1 / 2)) (hΔ : 0 ≤ Δ)
    (hσ_pos : 0 < σ) (hσ : Δ * gaussianMechanismScale δ ε ≤ σ)
    {x x' : TrajL2 nₓ} (hG : ∑' k, ‖G x k - G x' k‖ ^ 2 ≤ Δ ^ 2)
    {E : Set (ℕ × Fin n_y → ℝ)} (hE : MeasurableSet E) :
    (trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩ x).real E ≤
      Real.exp ε * (trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩ x').real E + δ := by
  classical
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  set P : Measure (ℕ × Fin n_y → ℝ) := trajGaussianMechanism G v x
  set Q : Measure (ℕ × Fin n_y → ℝ) := trajGaussianMechanism G v x'
  have hPQ_fin : IsFiniteMeasure (P + Q) := ⟨by simp⟩
  have hDense : (P + Q).MeasureDense (measurableCylinders fun _ : ℕ × Fin n_y ↦ ℝ) :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite
      (P + Q) isSetAlgebra_measurableCylinders generateFrom_measurableCylinders.symm
  have h_approx : ∀ η : ℝ, 0 < η →
      P.real E ≤ Real.exp ε * Q.real E + δ + (Real.exp ε + 1) * η := by
    intro η hη
    obtain ⟨C, hC_mem, hC_lt⟩ := hDense.approx E hE (measure_ne_top (P + Q) E) η hη
    have hC_meas : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC_mem
    have hP_symm : P.real (E ∆ C) < η := by
      have h1 : P (E ∆ C) ≤ (P + Q) (E ∆ C) := Measure.le_add_right le_rfl (E ∆ C)
      exact ENNReal.toReal_lt_of_lt_ofReal (h1.trans_lt hC_lt)
    have hQ_symm : Q.real (E ∆ C) < η := by
      have h1 : Q (E ∆ C) ≤ (P + Q) (E ∆ C) := Measure.le_add_left le_rfl (E ∆ C)
      exact ENNReal.toReal_lt_of_lt_ofReal (h1.trans_lt hC_lt)
    have hP_diff : |P.real E - P.real C| < η :=
      (abs_measureReal_sub_le_measureReal_symmDiff
        hE.nullMeasurableSet hC_meas.nullMeasurableSet).trans_lt hP_symm
    have hQ_diff : |Q.real E - Q.real C| < η :=
      (abs_measureReal_sub_le_measureReal_symmDiff
        hE.nullMeasurableSet hC_meas.nullMeasurableSet).trans_lt hQ_symm
    obtain ⟨I, S, hS_meas, rfl⟩ := (mem_measurableCylinders C).mp hC_mem
    have hP_cyl : P.real (cylinder I S) =
        (gaussianPiMeasure (fun p : I ↦ (G x p.val.1) p.val.2) v).real S := by
      dsimp only [P]
      rw [cylinder, ← map_measureReal_apply (Finset.measurable_restrict I) hS_meas,
        trajGaussianMechanism_eq_infinitePi, Measure.infinitePi_map_restrict,
        gaussianPiMeasure_def]
    have hQ_cyl : Q.real (cylinder I S) =
        (gaussianPiMeasure (fun p : I ↦ (G x' p.val.1) p.val.2) v).real S := by
      dsimp only [Q]
      rw [cylinder, ← map_measureReal_apply (Finset.measurable_restrict I) hS_meas,
        trajGaussianMechanism_eq_infinitePi, Measure.infinitePi_map_restrict,
        gaussianPiMeasure_def]
    have hsum_le : ∑ p : I, ((G x p.val.1) p.val.2 - (G x' p.val.1) p.val.2) ^ 2 ≤ Δ ^ 2 := by
      set K : Finset ℕ := I.image Prod.fst
      have hsub : I ⊆ K ×ˢ Finset.univ := fun p hp ↦
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ p.2⟩
      have hsum1 : (∑ p : I, ((G x p.val.1) p.val.2 - (G x' p.val.1) p.val.2) ^ 2) =
          ∑ p ∈ I, ((G x p.1) p.2 - (G x' p.1) p.2) ^ 2 :=
        Finset.sum_attach I (fun p ↦ ((G x p.1) p.2 - (G x' p.1) p.2) ^ 2)
      have hsum2 : (∑ p ∈ I, ((G x p.1) p.2 - (G x' p.1) p.2) ^ 2) ≤
          ∑ p ∈ K ×ˢ (Finset.univ : Finset (Fin n_y)),
            ((G x p.1) p.2 - (G x' p.1) p.2) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      have hsum3 :
          (∑ p ∈ K ×ˢ (Finset.univ : Finset (Fin n_y)),
            ((G x p.1) p.2 - (G x' p.1) p.2) ^ 2) =
          ∑ k ∈ K, ‖G x k - G x' k‖ ^ 2 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hnorm := EuclideanSpace.real_norm_sq_eq (G x k - G x' k)
        simpa [PiLp.sub_apply] using hnorm.symm
      have hsumm : Summable (fun k : ℕ ↦ ‖G x k - G x' k‖ ^ 2) := by
        have hmem := (lp.memℓp (G x - G x')).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        simpa [FunLike.coe_sub] using hmem
      have hsum4 : (∑ k ∈ K, ‖G x k - G x' k‖ ^ 2) ≤ ∑' k, ‖G x k - G x' k‖ ^ 2 :=
        hsumm.sum_le_tsum K fun _ _ ↦ sq_nonneg _
      linarith
    have hPi := isApproxIndistinguishable_gaussianPiMeasure hε hδ hΔ hσ_pos hσ
      (fun p : I ↦ (G x p.val.1) p.val.2) (fun p : I ↦ (G x' p.val.1) p.val.2) hsum_le
    have hcyl_le : P.real (cylinder I S) ≤ Real.exp ε * Q.real (cylinder I S) + δ := by
      rw [hP_cyl, hQ_cyl]
      exact (hPi.approxIndistinguishableReal hS_meas).1
    have hPE : P.real E ≤ P.real (cylinder I S) + η := by
      linarith [(abs_lt.mp hP_diff).2]
    have hQC : Q.real (cylinder I S) ≤ Q.real E + η := by
      linarith [(abs_lt.mp hQ_diff).1]
    have hexp_pos : 0 ≤ Real.exp ε := Real.exp_nonneg ε
    nlinarith
  refine le_of_forall_pos_le_add fun θ hθ ↦ ?_
  have hη : 0 < θ / (Real.exp ε + 1) := div_pos hθ (by positivity)
  have h1 := h_approx (θ / (Real.exp ε + 1)) hη
  have hcancel : (Real.exp ε + 1) * (θ / (Real.exp ε + 1)) = θ :=
    mul_div_cancel₀ θ (by positivity)
  linarith

/-- **Infinite-horizon trajectory Gaussian mechanism privacy theorem**: for $\varepsilon > 0$,
$\delta \in (0, 1 / 2)$, $\Delta \ge 0$, and $\sigma \ge \Delta \cdot
\mathrm{gaussianMechanismScale}(\delta, \varepsilon)$ ($\sigma > 0$), if two trajectories
$x, x' \in \ell^2(\mathbb{N}; \mathbb{R}^{n_x})$ satisfy
$\sum_{k=0}^\infty \|G(x)(k) - G(x')(k)\|_2^2 \le \Delta^2$, then the trajectory Gaussian
mechanism outputs `trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩ x` and
`trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩ x'` are $(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_trajGaussianMechanism {nₓ n_y : ℕ}
    (G : TrajL2 nₓ → TrajL2 n_y) {ε δ Δ σ : ℝ}
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 (1 / 2)) (hΔ : 0 ≤ Δ)
    (hσ_pos : 0 < σ) (hσ : Δ * gaussianMechanismScale δ ε ≤ σ)
    {x x' : TrajL2 nₓ} (hG : ∑' k, ‖G x k - G x' k‖ ^ 2 ≤ Δ ^ 2) :
    IsApproxIndistinguishable ε δ
      (trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩ x)
      (trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩ x') := by
  have hG' : ∑' k, ‖G x' k - G x k‖ ^ 2 ≤ Δ ^ 2 := by
    have heq : (fun k ↦ ‖G x' k - G x k‖ ^ 2) = fun k ↦ ‖G x k - G x' k‖ ^ 2 :=
      funext fun k ↦ by rw [norm_sub_rev]
    rwa [heq]
  have _ : IsProbabilityMeasure (trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩ x) :=
    isProbabilityMeasure_trajGaussianMechanism G _ x
  have _ : IsProbabilityMeasure (trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩ x') :=
    isProbabilityMeasure_trajGaussianMechanism G _ x'
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  exact ⟨trajGaussianMechanism_measureReal_le G hε hδ hΔ hσ_pos hσ hG hE,
    trajGaussianMechanism_measureReal_le G hε hδ hΔ hσ_pos hσ hG' hE⟩

/-- **Trajectory $(\varepsilon, \delta)$-differential privacy for nonlinear $\ell^2$ operators**: if
the image differences of $G : \ell^2(\mathbb{N}; \mathbb{R}^{n_x}) \to
\ell^2(\mathbb{N}; \mathbb{R}^{n_y})$ over $\beta$-adjacent trajectories are bounded above and
$\sigma \ge \Delta_\beta(G) \cdot \mathrm{gaussianMechanismScale}(\delta, \varepsilon)$, then
`trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩` maps any $\beta$-adjacent pair $x, x'$ to
$(\varepsilon, \delta)$-indistinguishable distributions. -/
theorem isTrajApproxDP_gaussianMechanism {nₓ n_y : ℕ}
    (G : TrajL2 nₓ → TrajL2 n_y) {β ε δ σ : ℝ}
    (hBdd : BddAbove { r : ℝ | ∃ u u', IsTrajAdjacent β u u' ∧ r = ‖G u - G u'‖ })
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 (1 / 2))
    (hσ_pos : 0 < σ) (hσ : trajSensitivity β G * gaussianMechanismScale δ ε ≤ σ)
    {x x' : TrajL2 nₓ} (hAdj : IsTrajAdjacent β x x') :
    IsApproxIndistinguishable ε δ
      (trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩ x)
      (trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩ x') := by
  have hnorm : ‖G x - G x'‖ ≤ trajSensitivity β G := norm_sub_le_trajSensitivity hBdd hAdj
  have hsens_nonneg : 0 ≤ trajSensitivity β G := (norm_nonneg _).trans hnorm
  have htsum : ∑' k, ‖G x k - G x' k‖ ^ 2 ≤ trajSensitivity β G ^ 2 := by
    have heq : (∑' k, ‖G x k - G x' k‖ ^ 2) = ‖G x - G x'‖ ^ 2 := by
      simpa [FunLike.coe_sub] using (lp_norm_sq_eq_tsum (G x - G x')).symm
    rw [heq]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact isApproxIndistinguishable_trajGaussianMechanism G hε hδ hsens_nonneg hσ_pos hσ htsum

/-- **Trajectory $(\varepsilon, \delta)$-differential privacy for bounded linear operators**:
for any $G : \ell^2(\mathbb{N}; \mathbb{R}^{n_x}) \to_L \ell^2(\mathbb{N}; \mathbb{R}^{n_y})$,
calibrating the Gaussian noise scale by
$\sigma \ge \Delta_1(G)\,\beta\,\mathrm{gaussianMechanismScale}(\delta, \varepsilon)$
guarantees $(\varepsilon, \delta)$-indistinguishability across all $\beta$-adjacent input
trajectories. -/
theorem isTrajApproxDP_gaussianMechanism_linear {nₓ n_y : ℕ}
    (G : TrajL2 nₓ →L[ℝ] TrajL2 n_y) {β ε δ σ : ℝ}
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 (1 / 2))
    (hσ_pos : 0 < σ) (hσ : unitTrajSensitivity G * β * gaussianMechanismScale δ ε ≤ σ)
    {x x' : TrajL2 nₓ} (hAdj : IsTrajAdjacent β x x') :
    IsApproxIndistinguishable ε δ
      (trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩ x)
      (trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩ x') := by
  by_cases hβ : 0 ≤ β
  · have hBdd := bddAbove_trajSensitivity_continuousLinearMap G β
    have hsens : trajSensitivity β G = unitTrajSensitivity G * β := by
      rw [trajSensitivity_continuousLinearMap G hβ, unitTrajSensitivity_continuousLinearMap,
        mul_comm]
    rw [← hsens] at hσ
    exact isTrajApproxDP_gaussianMechanism G hBdd hε hδ hσ_pos hσ hAdj
  · exfalso
    have hnorm : 0 ≤ ‖x - x'‖ := norm_nonneg _
    have hle : ‖x - x'‖ ≤ β := hAdj
    linarith

end TrajectoryMechanism

end InformationTheory

end
