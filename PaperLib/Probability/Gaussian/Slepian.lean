module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.Metrizable.Basic

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Slepian's Gaussian Comparison Inequality

This module proves Slepian's Gaussian comparison inequality under standard Lean axioms, from the
smooth Gaussian-interpolation argument on standard product Gaussian spaces to general centered
finite-dimensional Gaussian vectors (`HasGaussianLaw`), finite-index Gaussian processes
(`IsGaussianProcess`), and continuous-trajectory Gaussian processes over finitely many nonempty
compact subsets of a pseudometrizable topological space.

## Main declarations

- `ProbabilityTheory.slepian_pi_gaussianReal_forall_le`,
  `ProbabilityTheory.slepian_pi_gaussianReal_forall_lt`: Slepian comparison for linear images of
  standard i.i.d. Gaussian vectors with matching marginal variances and ordered covariances.
- `ProbabilityTheory.slepian_hasGaussianLaw_forall_le`,
  `ProbabilityTheory.slepian_hasGaussianLaw_forall_lt`,
  `ProbabilityTheory.slepian_hasGaussianLaw_exists_ge`,
  `ProbabilityTheory.slepian_hasGaussianLaw_exists_gt`,
  `ProbabilityTheory.slepian_hasGaussianLaw_sup'_ge`: Slepian comparison for centered Gaussian
  random vectors `U : Ω₁ → I → ℝ` and `V : Ω₂ → I → ℝ`.
- `ProbabilityTheory.slepian_measure_forall_le`,
  `ProbabilityTheory.slepian_measure_forall_lt`,
  `ProbabilityTheory.slepian_measure_exists_ge`,
  `ProbabilityTheory.slepian_measure_exists_gt`,
  `ProbabilityTheory.slepian_measure_sup'_ge`: Slepian comparison for centered finite-index
  Gaussian processes `U : I → Ω₁ → ℝ` and `V : I → Ω₂ → ℝ`.
- `ProbabilityTheory.slepian_process_forall_sSup_le`,
  `ProbabilityTheory.slepian_process_forall_sSup_lt`,
  `ProbabilityTheory.slepian_process_exists_sSup_ge`,
  `ProbabilityTheory.slepian_process_exists_sSup_gt`: continuous-trajectory Slepian comparison
  for suprema over finitely many nonempty compact subsets of a pseudometrizable space.
- `ProbabilityTheory.slepian_witness_fin_two_correlated`,
  `ProbabilityTheory.slepian_witness_fin_two_strict`,
  `ProbabilityTheory.not_slepian_without_equal_variance`: non-degenerate two-dimensional Gaussian
  witnesses (including exact strict comparison `1 / 4 < 1 / 2`) and equal-variance sharpness
  counterexample.

## References

* Nikita Karagodin, Mikhail Lifshits, *On the distribution of the last exit time over a slowly
  growing linear boundary for a Gaussian process*, arXiv:2012.03222 (2020) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Smooth Gaussian product-indicator approximation and interpolation -/

section SmoothInterpolation

private def smoothStep (ε x : ℝ) : ℝ := gaussianQ (x / ε)

private def smoothStepDeriv (ε x : ℝ) : ℝ := -(ε⁻¹ * gaussianPDFReal 0 1 (x / ε))

private def smoothStepDeriv₂ (ε x : ℝ) : ℝ := (x / ε ^ 3) * gaussianPDFReal 0 1 (x / ε)

private lemma smoothStep_nonneg (ε x : ℝ) : 0 ≤ smoothStep ε x := (gaussianQ_pos (x / ε)).le

private lemma smoothStep_le_one (ε x : ℝ) : smoothStep ε x ≤ 1 := (gaussianQ_lt_one (x / ε)).le

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have : gaussianPDFReal 0 1 = fun u ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
    funext u; simp [gaussianPDFReal_def]
  rw [this]; fun_prop

private lemma gaussianPDFReal_zero_one_le (u : ℝ) :
    gaussianPDFReal 0 1 u ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))

private lemma abs_mul_gaussianPDFReal_zero_one_le (u : ℝ) :
    |u| * gaussianPDFReal 0 1 u ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
  have hu : |u| ≤ Real.exp (u ^ 2 / 2) :=
    (show |u| ≤ u ^ 2 / 2 + 1 by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]).trans
      (Real.add_one_le_exp _)
  have hmul : |u| * Real.exp (-u ^ 2 / 2) ≤ 1 := by
    rw [show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq
      (mul_inv_cancel₀ (Real.exp_pos _).ne')
  calc |u| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (|u| * Real.exp (-u ^ 2 / 2)) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _

private lemma smoothStepDeriv_nonpos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : smoothStepDeriv ε x ≤ 0 :=
  neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hε.le) (gaussianPDFReal_nonneg 0 1 (x / ε)))

private lemma abs_smoothStepDeriv_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |smoothStepDeriv ε x| ≤ ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [smoothStepDeriv, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hε),
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 (x / ε))]
  exact mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le (x / ε)) (inv_nonneg.mpr hε.le)

private lemma abs_smoothStepDeriv₂_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |smoothStepDeriv₂ ε x| ≤ (ε ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [smoothStepDeriv₂, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 (x / ε))]
  have hrew : |x / ε ^ 3| = (ε ^ 2)⁻¹ * |x / ε| := by
    rw [abs_div, abs_div, abs_of_pos (pow_pos hε 3), abs_of_pos hε]; field_simp [hε.ne']
  rw [hrew, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_mul_gaussianPDFReal_zero_one_le (x / ε))
    (inv_nonneg.mpr (sq_nonneg ε))

private lemma continuous_smoothStep (ε : ℝ) : Continuous (smoothStep ε) :=
  continuous_gaussianQ.comp (continuous_id.div_const ε)

private lemma continuous_smoothStepDeriv (ε : ℝ) : Continuous (smoothStepDeriv ε) :=
  (continuous_const.mul
    (continuous_gaussianPDFReal_zero_one.comp (continuous_id.div_const ε))).neg

private lemma continuous_smoothStepDeriv₂ (ε : ℝ) : Continuous (smoothStepDeriv₂ ε) :=
  (continuous_id.div_const (ε ^ 3)).mul
    (continuous_gaussianPDFReal_zero_one.comp (continuous_id.div_const ε))

private lemma hasDerivAt_smoothStep (ε x : ℝ) :
    HasDerivAt (smoothStep ε) (smoothStepDeriv ε x) x := by
  have h2 : HasDerivAt (smoothStep ε) (-gaussianPDFReal 0 1 (x / ε) * (1 / ε)) x :=
    (hasDerivAt_gaussianQ (x / ε)).comp x ((hasDerivAt_id x).div_const ε)
  exact h2.congr_deriv (by dsimp only [smoothStepDeriv]; rw [one_div]; ring)

private lemma hasDerivAt_smoothStepDeriv {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothStepDeriv ε) (smoothStepDeriv₂ ε x) x := by
  have h2 := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (x / ε)).comp x
    ((hasDerivAt_id x).div_const ε)
  have h3 : HasDerivAt (smoothStepDeriv ε)
      (-(ε⁻¹ * (-(x / ε - 0) / (1 : ℝ≥0) * gaussianPDFReal 0 1 (x / ε) * (1 / ε)))) x :=
    (h2.const_mul ε⁻¹).neg
  exact h3.congr_deriv (by
    dsimp only [smoothStepDeriv₂]
    simp only [NNReal.coe_one, sub_zero, div_one, one_div]
    field_simp [hε.ne'])

private def prodStep {I : Type*} [Fintype I] (ε : ℝ) (r z : I → ℝ) : ℝ :=
  ∏ i : I, smoothStep ε (z i - r i)

private def prodStepDeriv {I : Type*} [Fintype I] [DecidableEq I]
    (ε : ℝ) (r z : I → ℝ) (i : I) : ℝ :=
  smoothStepDeriv ε (z i - r i) * ∏ k ∈ Finset.univ.erase i, smoothStep ε (z k - r k)

private def prodStepDeriv₂ {I : Type*} [Fintype I] [DecidableEq I]
    (ε : ℝ) (r z : I → ℝ) (i j : I) : ℝ :=
  if i = j then
    smoothStepDeriv₂ ε (z i - r i) * ∏ k ∈ Finset.univ.erase i, smoothStep ε (z k - r k)
  else
    smoothStepDeriv ε (z i - r i) * smoothStepDeriv ε (z j - r j) *
      ∏ k ∈ (Finset.univ.erase i).erase j, smoothStep ε (z k - r k)

private def prodStepBound₂ (ε : ℝ) : ℝ :=
  max ((ε ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) ((ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2)

private lemma prod_smoothStep_nonneg {I : Type*} (s : Finset I) (ε : ℝ) (r z : I → ℝ) :
    0 ≤ ∏ k ∈ s, smoothStep ε (z k - r k) :=
  Finset.prod_nonneg fun k _ ↦ smoothStep_nonneg ε (z k - r k)

private lemma prod_smoothStep_le_one {I : Type*} (s : Finset I) (ε : ℝ) (r z : I → ℝ) :
    ∏ k ∈ s, smoothStep ε (z k - r k) ≤ 1 :=
  Finset.prod_le_one₀ (fun k _ ↦ smoothStep_nonneg ε (z k - r k))
    (fun k _ ↦ smoothStep_le_one ε (z k - r k))

private lemma abs_prodStepDeriv_le {I : Type*} [Fintype I] [DecidableEq I]
    {ε : ℝ} (hε : 0 < ε) (r z : I → ℝ) (i : I) :
    |prodStepDeriv ε r z i| ≤ ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [prodStepDeriv, abs_mul, abs_of_nonneg (prod_smoothStep_nonneg _ ε r z)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (prod_smoothStep_le_one _ ε r z)).trans
    (abs_smoothStepDeriv_le hε _)

private lemma prodStepDeriv₂_nonneg_of_ne {I : Type*} [Fintype I] [DecidableEq I]
    {ε : ℝ} (hε : 0 < ε) (r z : I → ℝ) {i j : I} (hij : i ≠ j) :
    0 ≤ prodStepDeriv₂ ε r z i j := by
  simp only [prodStepDeriv₂, hij, ↓reduceIte]
  exact mul_nonneg
    (mul_nonneg_of_nonpos_of_nonpos (smoothStepDeriv_nonpos hε _) (smoothStepDeriv_nonpos hε _))
    (prod_smoothStep_nonneg _ ε r z)

private lemma abs_prodStepDeriv₂_le {I : Type*} [Fintype I] [DecidableEq I]
    {ε : ℝ} (hε : 0 < ε) (r z : I → ℝ) (i j : I) :
    |prodStepDeriv₂ ε r z i j| ≤ prodStepBound₂ ε := by
  rw [prodStepDeriv₂]
  split_ifs with hij
  · rw [abs_mul, abs_of_nonneg (prod_smoothStep_nonneg _ ε r z)]
    exact ((mul_le_of_le_one_right (abs_nonneg _) (prod_smoothStep_le_one _ ε r z)).trans
      (abs_smoothStepDeriv₂_le hε _)).trans (le_max_left _ _)
  · rw [abs_mul, abs_mul, abs_of_nonneg (prod_smoothStep_nonneg _ ε r z)]
    have hprod : |smoothStepDeriv ε (z i - r i)| * |smoothStepDeriv ε (z j - r j)| ≤
        (ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2 := by
      rw [sq]
      exact mul_le_mul (abs_smoothStepDeriv_le hε _) (abs_smoothStepDeriv_le hε _) (abs_nonneg _)
        (mul_nonneg (inv_nonneg.mpr hε.le) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    exact ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (prod_smoothStep_le_one _ ε r z)).trans hprod).trans (le_max_right _ _)

private lemma hasDerivAt_prodStep {I : Type*} [Fintype I] [DecidableEq I]
    (ε : ℝ) (r : I → ℝ) {z : ℝ → I → ℝ} {z' : I → ℝ} {t₀ : ℝ}
    (hz : ∀ i : I, HasDerivAt (fun t ↦ z t i) (z' i) t₀) :
    HasDerivAt (fun t ↦ prodStep ε r (z t))
      (∑ i : I, prodStepDeriv ε r (z t₀) i * z' i) t₀ := by
  dsimp only [prodStep]
  have hfac (i : I) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t ↦ smoothStep ε (z t i - r i))
        (smoothStepDeriv ε (z t₀ i - r i) * z' i) t₀ :=
    HasDerivAt.comp (h₂ := smoothStep ε) t₀ (hasDerivAt_smoothStep ε (z t₀ i - r i))
      ((hz i).sub_const (r i))
  convert HasDerivAt.fun_finsetProd hfac using 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [prodStepDeriv, smul_eq_mul]; ring

private lemma hasDerivAt_prodStepDeriv {I : Type*} [Fintype I] [DecidableEq I]
    {ε : ℝ} (hε : 0 < ε) (r : I → ℝ) {z : ℝ → I → ℝ} {z' : I → ℝ} {t₀ : ℝ}
    (hz : ∀ i : I, HasDerivAt (fun t ↦ z t i) (z' i) t₀) (i : I) :
    HasDerivAt (fun t ↦ prodStepDeriv ε r (z t) i)
      (∑ j : I, prodStepDeriv₂ ε r (z t₀) i j * z' j) t₀ := by
  dsimp only [prodStepDeriv]
  have h1 : HasDerivAt (fun t ↦ smoothStepDeriv ε (z t i - r i))
      (smoothStepDeriv₂ ε (z t₀ i - r i) * z' i) t₀ :=
    HasDerivAt.comp (h₂ := smoothStepDeriv ε) t₀
      (hasDerivAt_smoothStepDeriv hε (z t₀ i - r i)) ((hz i).sub_const (r i))
  have h2 : HasDerivAt (fun t ↦ ∏ k ∈ Finset.univ.erase i, smoothStep ε (z t k - r k))
      (∑ j ∈ Finset.univ.erase i,
        (∏ k ∈ (Finset.univ.erase i).erase j, smoothStep ε (z t₀ k - r k)) •
          (smoothStepDeriv ε (z t₀ j - r j) * z' j)) t₀ :=
    HasDerivAt.fun_finsetProd fun j _ ↦
      HasDerivAt.comp (h₂ := smoothStep ε) t₀
        (hasDerivAt_smoothStep ε (z t₀ j - r j)) ((hz j).sub_const (r j))
  convert h1.fun_mul h2 using 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp only [prodStepDeriv₂, ↓reduceIte]; ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [prodStepDeriv₂, hij, ↓reduceIte, smul_eq_mul]; ring

private lemma integrable_abs_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp_of_integrable
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal a).const_mul |c a|).mono'
    (by fun_prop : Continuous fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ by rw [abs_mul])

private lemma abs_unit_comb_le {c s x y : ℝ} (hc : |c| ≤ 1) (hs : |s| ≤ 1) :
    |c * x + s * y| ≤ |x| + |y| :=
  calc |c * x + s * y| ≤ |c| * |x| + |s| * |y| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ 1 * |x| + 1 * |y| := by gcongr
    _ = |x| + |y| := by ring

private lemma continuous_prodStep {I α : Type*} [Fintype I] [TopologicalSpace α]
    (ε : ℝ) (r : I → ℝ) {f : α → I → ℝ} (hf : ∀ i, Continuous (fun x ↦ f x i)) :
    Continuous (fun x ↦ prodStep ε r (f x)) :=
  continuous_finsetProd Finset.univ fun i _ ↦
    (continuous_smoothStep ε).comp ((hf i).sub continuous_const)

private lemma continuous_prodStepDeriv {I α : Type*} [Fintype I] [DecidableEq I]
    [TopologicalSpace α] (ε : ℝ) (r : I → ℝ) {f : α → I → ℝ}
    (hf : ∀ i, Continuous (fun x ↦ f x i)) (i : I) :
    Continuous (fun x ↦ prodStepDeriv ε r (f x) i) :=
  ((continuous_smoothStepDeriv ε).comp ((hf i).sub continuous_const)).mul
    (continuous_finsetProd (Finset.univ.erase i) fun k _ ↦
      (continuous_smoothStep ε).comp ((hf k).sub continuous_const))

private lemma continuous_prodStepDeriv₂ {I α : Type*} [Fintype I] [DecidableEq I]
    [TopologicalSpace α] (ε : ℝ) (r : I → ℝ) {f : α → I → ℝ}
    (hf : ∀ i, Continuous (fun x ↦ f x i)) (i j : I) :
    Continuous (fun x ↦ prodStepDeriv₂ ε r (f x) i j) := by
  by_cases hij : i = j
  · subst hij
    have h1 : Continuous (fun x ↦ smoothStepDeriv₂ ε (f x i - r i)) :=
      (continuous_smoothStepDeriv₂ ε).comp ((hf i).sub continuous_const)
    have h2 : Continuous (fun x ↦ ∏ k ∈ Finset.univ.erase i, smoothStep ε (f x k - r k)) :=
      continuous_finsetProd (Finset.univ.erase i) fun k _ ↦
        (continuous_smoothStep ε).comp ((hf k).sub continuous_const)
    have heq : (fun x ↦ prodStepDeriv₂ ε r (f x) i i) =
        fun x ↦ smoothStepDeriv₂ ε (f x i - r i) *
          ∏ k ∈ Finset.univ.erase i, smoothStep ε (f x k - r k) := by
      funext x; simp [prodStepDeriv₂]
    rw [heq]; exact Continuous.mul h1 h2
  · have h1 : Continuous (fun x ↦ smoothStepDeriv ε (f x i - r i)) :=
      (continuous_smoothStepDeriv ε).comp ((hf i).sub continuous_const)
    have h2 : Continuous (fun x ↦ smoothStepDeriv ε (f x j - r j)) :=
      (continuous_smoothStepDeriv ε).comp ((hf j).sub continuous_const)
    have h3 : Continuous (fun x ↦
        ∏ k ∈ (Finset.univ.erase i).erase j, smoothStep ε (f x k - r k)) :=
      continuous_finsetProd ((Finset.univ.erase i).erase j) fun k _ ↦
        (continuous_smoothStep ε).comp ((hf k).sub continuous_const)
    have heq : (fun x ↦ prodStepDeriv₂ ε r (f x) i j) =
        fun x ↦ smoothStepDeriv ε (f x i - r i) * smoothStepDeriv ε (f x j - r j) *
          ∏ k ∈ (Finset.univ.erase i).erase j, smoothStep ε (f x k - r k) := by
      funext x; simp [prodStepDeriv₂, hij]
    rw [heq]; exact (Continuous.mul h1 h2).mul h3

private lemma integral_prodStep_ibp_factor {I ι : Type*} [Fintype I] [DecidableEq I] [Fintype ι]
    {ε : ℝ} (hε : 0 < ε) (r : I → ℝ) (C : I → ι → ℝ) (y : I → ℝ) (s : ℝ) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let W : (ι → ℝ) → I → ℝ := fun g j ↦ s * (∑ a : ι, C j a * g a) + y j
    ∫ g, (∑ i : I, ∑ a : ι, C i a * (g a * prodStepDeriv ε r (W g) i)) ∂μ =
      ∫ g, s * ∑ i : I, ∑ j : I,
        (∑ a : ι, C i a * C j a) * prodStepDeriv₂ ε r (W g) i j ∂μ := by
  classical
  intro μ W
  have hW_cont (j : I) : Continuous (fun g : ι → ℝ ↦ W g j) := by dsimp [W]; fun_prop
  have hD_cont (i : I) : Continuous (fun g : ι → ℝ ↦ prodStepDeriv ε r (W g) i) :=
    continuous_prodStepDeriv ε r hW_cont i
  have hD2_cont (i j : I) : Continuous (fun g : ι → ℝ ↦ prodStepDeriv₂ ε r (W g) i j) :=
    continuous_prodStepDeriv₂ ε r hW_cont i j
  have hLHS_int (i : I) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ C i a * (g a * prodStepDeriv ε r (W g) i)) μ :=
    (((integrable_abs_eval_pi_gaussianReal a).const_mul
        (ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)).mono'
      ((continuous_apply a).mul (hD_cont i)).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        dsimp only [Pi.mul_apply]
        rw [Real.norm_eq_abs, abs_mul, mul_comm (ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)]
        exact mul_le_mul_of_nonneg_left (abs_prodStepDeriv_le hε _ _ _)
          (abs_nonneg _))).const_mul _
  have hRHS_int (i j : I) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ prodStepDeriv₂ ε r (W g) i j * (s * C j a)) μ :=
    (integrable_const (prodStepBound₂ ε * |s * C j a|)).mono'
      ((hD2_cont i j).mul continuous_const).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_prodStepDeriv₂_le hε _ _ _ _) (abs_nonneg _))
  have hIBP (i : I) (a : ι) :
      ∫ g, g a * prodStepDeriv ε r (W g) i ∂μ =
        ∫ g, ∑ j : I, prodStepDeriv₂ ε r (W g) i j * (s * C j a) ∂μ := by
    refine TauCeti.Probability.integral_eval_mul_eq_integral_deriv_pi_gaussianReal a
      (M := ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)
      (B := ∑ j : I, prodStepBound₂ ε * |s * C j a|)
      (hD_cont i)
      (continuous_finsetSum Finset.univ fun j _ ↦ (hD2_cont i j).mul continuous_const)
      (fun g ↦ abs_prodStepDeriv_le hε _ _ _)
      (fun g ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_prodStepDeriv₂_le hε _ _ _ _) (abs_nonneg _)))
      (fun g t ↦ ?_)
    have hW_der (j : I) : HasDerivAt (fun u ↦ W (Function.update g a u) j) (s * C j a) t := by
      have hdecomp (u : ℝ) : ∑ a' : ι, C j a' * Function.update g a u a' =
          C j a * u + ∑ a' ∈ Finset.univ.erase a, C j a' * g a' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
      have hsum : HasDerivAt (fun u ↦ ∑ a' : ι, C j a' * Function.update g a u a') (C j a) t := by
        simp_rw [hdecomp]
        simpa using ((hasDerivAt_id t).const_mul (C j a)).add_const
          (∑ a' ∈ Finset.univ.erase a, C j a' * g a')
      exact (hsum.const_mul s).add_const (y j)
    exact hasDerivAt_prodStepDeriv hε r hW_der i
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun a _ ↦ hLHS_int i a]
  calc ∑ i : I, ∫ g, ∑ a : ι, C i a * (g a * prodStepDeriv ε r (W g) i) ∂μ
      = ∑ i : I, ∑ a : ι,
          ∫ g, C i a * ∑ j : I, prodStepDeriv₂ ε r (W g) i j * (s * C j a) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun a _ ↦ hLHS_int i a]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_const_mul, hIBP i a, ← integral_const_mul]
    _ = ∫ g, ∑ i : I, ∑ a : ι,
          C i a * ∑ j : I, prodStepDeriv₂ ε r (W g) i j * (s * C j a) ∂μ := by
        have hterm (i : I) (a : ι) : Integrable (fun g ↦
            C i a * ∑ j : I, prodStepDeriv₂ ε r (W g) i j * (s * C j a)) μ :=
          (integrable_finsetSum Finset.univ fun j _ ↦ hRHS_int i j a).const_mul _
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ hterm i a]
        exact Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum Finset.univ fun a _ ↦ hterm i a).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun g ↦ by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring)

private lemma integral_prodStep_le_of_cov_le {I ι₁ ι₂ : Type*}
    [Fintype I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hvar : ∀ i : I, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i j : I, ∑ a : ι₁, A i a * A j a ≤ ∑ b : ι₂, B i b * B j b)
    {ε : ℝ} (hε : 0 < ε) (r : I → ℝ) :
    ∫ g, prodStep ε r (fun i ↦ ∑ a : ι₁, A i a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, prodStep ε r (fun i ↦ ∑ b : ι₂, B i b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : I → (ι₁ → ℝ) → ℝ := fun i g ↦ ∑ a : ι₁, A i a * g a
  let Y : I → (ι₂ → ℝ) → ℝ := fun i h ↦ ∑ b : ι₂, B i b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → ℝ :=
    fun θ p i ↦ Real.cos θ * X i p.1 + Real.sin θ * Y i p.2
  let φ : ℝ → ℝ := fun θ ↦ ∫ p, prodStep ε r (Z θ p) ∂(μ₁.prod μ₂)
  have hZ_cont (θ : ℝ) (i : I) : Continuous (fun p ↦ Z θ p i) := by dsimp [Z, X, Y]; fun_prop
  have hP_cont (θ : ℝ) : Continuous (fun p ↦ prodStep ε r (Z θ p)) :=
    continuous_prodStep ε r (hZ_cont θ)
  have hD_cont (θ : ℝ) (i : I) : Continuous (fun p ↦ prodStepDeriv ε r (Z θ p) i) :=
    continuous_prodStepDeriv ε r (hZ_cont θ) i
  have hD2_cont (θ : ℝ) (i j : I) : Continuous (fun p ↦ prodStepDeriv₂ ε r (Z θ p) i j) :=
    continuous_prodStepDeriv₂ ε r (hZ_cont θ) i j
  have hP_int (θ : ℝ) : Integrable (fun p ↦ prodStep ε r (Z θ p)) (μ₁.prod μ₂) :=
    (integrable_const (1 : ℝ)).mono' (hP_cont θ).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      dsimp only [prodStep]
      rw [Real.norm_eq_abs, abs_of_nonneg (prod_smoothStep_nonneg _ ε r _)]
      exact prod_smoothStep_le_one _ ε r _)
  let C₁ : ℝ := ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
  have hC₁_nonneg : 0 ≤ C₁ :=
    mul_nonneg (inv_nonneg.mpr hε.le) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hbound_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      C₁ * ∑ i : I, (|X i p.1| + |Y i p.2|)) (μ₁.prod μ₂) :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      ((integrable_abs_linear_pi_gaussianReal (A i)).comp_fst (ν := μ₂)).add
        ((integrable_abs_linear_pi_gaussianReal (B i)).comp_snd (μ := μ₁))).const_mul C₁
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    ∑ i : I, prodStepDeriv ε r (Z θ p) i * (-Real.sin θ * X i p.1 + Real.cos θ * Y i p.2)
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ p, F' θ p ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous (F' θ) :=
      continuous_finsetSum Finset.univ fun i _ ↦ (hD_cont θ i).mul (by dsimp [X, Y]; fun_prop)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hP_cont t).aestronglyMeasurable)
      (hP_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ ↦ ?_) hbound_int
      (ae_of_all _ fun p t _ ↦ hasDerivAt_prodStep ε r fun i ↦
        ((Real.hasDerivAt_cos t).mul_const (X i p.1)).add
          ((Real.hasDerivAt_sin t).mul_const (Y i p.2)))).2
    rw [Real.norm_eq_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul (abs_prodStepDeriv_le hε _ _ _)
      (abs_unit_comb_le (by rw [abs_neg]; exact Real.abs_sin_le_one t) (Real.abs_cos_le_one t))
      (abs_nonneg _) hC₁_nonneg
  have hderiv_nonneg (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ deriv φ θ := by
    rw [(hderiv_φ θ).deriv]
    have hquad_int (d : I → I → ℝ) : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        Real.sin θ * Real.cos θ * ∑ i : I, ∑ j : I,
          d i j * prodStepDeriv₂ ε r (Z θ p) i j) (μ₁.prod μ₂) := by
      refine (integrable_const (|Real.sin θ * Real.cos θ| *
          ∑ i : I, ∑ j : I, |d i j| * prodStepBound₂ ε)).mono'
        (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
          continuous_finsetSum Finset.univ fun j _ ↦
            continuous_const.mul (hD2_cont θ i j))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun j _ ↦ ?_) (abs_nonneg _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_prodStepDeriv₂_le hε _ _ _ _) (abs_nonneg _)
    have hY_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * prodStepDeriv ε r (Z θ p) i)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        ((((integrable_abs_eval_pi_gaussianReal b).comp_snd (μ := μ₁)).const_mul C₁).mono'
          (((continuous_apply b).comp continuous_snd).mul (hD_cont θ i)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, mul_comm C₁]
            exact mul_le_mul_of_nonneg_left (abs_prodStepDeriv_le hε _ _ _)
              (abs_nonneg _))).const_mul _
    have hX_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * prodStepDeriv ε r (Z θ p) i)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
        ((((integrable_abs_eval_pi_gaussianReal a).comp_fst (ν := μ₂)).const_mul C₁).mono'
          (((continuous_apply a).comp continuous_fst).mul (hD_cont θ i)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, mul_comm C₁]
            exact mul_le_mul_of_nonneg_left (abs_prodStepDeriv_le hε _ _ _)
              (abs_nonneg _))).const_mul _
    have hF'_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : F' θ p =
        (Real.cos θ * ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * prodStepDeriv ε r (Z θ p) i)) -
        Real.sin θ * ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * prodStepDeriv ε r (Z θ p) i) := by
      dsimp only [F', X, Y]; simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_add, Finset.mul_sum]; rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring)
        (Finset.sum_congr rfl fun a _ ↦ by ring)
    have hY_part : Real.cos θ * ∫ p, ∑ i : I, ∑ b : ι₂,
          B i b * (p.2 b * prodStepDeriv ε r (Z θ p) i) ∂(μ₁.prod μ₂) =
        ∫ p, Real.sin θ * Real.cos θ * ∑ i : I, ∑ j : I,
          (∑ b : ι₂, B i b * B j b) * prodStepDeriv₂ ε r (Z θ p) i j ∂(μ₁.prod μ₂) := by
      rw [integral_prod _ hY_sum_int, ← integral_const_mul,
        integral_prod _ (hquad_int fun i j ↦ ∑ b : ι₂, B i b * B j b)]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
      have hibp := integral_prodStep_ibp_factor hε r B (fun j ↦ Real.cos θ * X j g) (Real.sin θ)
      have hZeq (h : ι₂ → ℝ) :
          (fun j ↦ Real.sin θ * (∑ b : ι₂, B j b * h b) + Real.cos θ * X j g) = Z θ (g, h) := by
        funext j; simp [Z, Y, add_comm]
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun h ↦ by ring)
    have hX_part : Real.sin θ * ∫ p, ∑ i : I, ∑ a : ι₁,
          A i a * (p.1 a * prodStepDeriv ε r (Z θ p) i) ∂(μ₁.prod μ₂) =
        ∫ p, Real.sin θ * Real.cos θ * ∑ i : I, ∑ j : I,
          (∑ a : ι₁, A i a * A j a) * prodStepDeriv₂ ε r (Z θ p) i j ∂(μ₁.prod μ₂) := by
      rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul,
        integral_prod_symm _ (hquad_int fun i j ↦ ∑ a : ι₁, A i a * A j a)]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
      have hibp := integral_prodStep_ibp_factor hε r A (fun j ↦ Real.sin θ * Y j h) (Real.cos θ)
      have hZeq (g : ι₁ → ℝ) :
          (fun j ↦ Real.cos θ * (∑ a : ι₁, A j a * g a) + Real.sin θ * Y j h) = Z θ (g, h) := rfl
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    simp_rw [hF'_eq]
    rw [integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _),
      integral_const_mul, integral_const_mul, hY_part, hX_part,
      ← integral_sub (hquad_int fun i j ↦ ∑ b : ι₂, B i b * B j b)
        (hquad_int fun i j ↦ ∑ a : ι₁, A i a * A j a)]
    refine integral_nonneg fun p ↦ ?_
    change 0 ≤ _ - _; rw [sub_nonneg]
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      (mul_nonneg hsin hcos)
    by_cases hij : i = j
    · subst hij
      rw [show (∑ a : ι₁, A i a * A i a) = ∑ b : ι₂, B i b * B i b by
        simpa only [sq] using hvar i]
    · exact mul_le_mul_of_nonneg_right (hcov i j) (prodStepDeriv₂_nonneg_of_ne hε _ _ hij)
  have hmono : MonotoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ hderiv_nonneg θ (interior_subset hθ))
  have h0le := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hφ0 : φ 0 = ∫ g, prodStep ε r (fun i ↦ X i g) ∂μ₁ := by
    dsimp only [φ, Z]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z] using hP_int 0)]; simp [integral_const]
  have hφpi : φ (Real.pi / 2) = ∫ h, prodStep ε r (fun i ↦ Y i h) ∂μ₂ := by
    dsimp only [φ, Z]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z] using hP_int (Real.pi / 2))]; simp [integral_const]
  rwa [hφ0, hφpi] at h0le

private def stepLim (u : ℝ) : ℝ := if u < 0 then 1 else if u = 0 then 1 / 2 else 0

private lemma stepLim_nonneg (u : ℝ) : 0 ≤ stepLim u := by
  dsimp only [stepLim]; split_ifs <;> norm_num

private lemma stepLim_le_one (u : ℝ) : stepLim u ≤ 1 := by
  dsimp only [stepLim]; split_ifs <;> norm_num

private lemma measurable_stepLim : Measurable stepLim := by
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const measurable_const

private lemma tendsto_smoothStep_inv_succ (u : ℝ) :
    Tendsto (fun n : ℕ ↦ smoothStep (((n : ℝ) + 1)⁻¹) u) atTop (𝓝 (stepLim u)) := by
  have hrew (n : ℕ) : smoothStep (((n : ℝ) + 1)⁻¹) u = gaussianQ (((n : ℝ) + 1) * u) := by
    simp only [smoothStep, div_inv_eq_mul, mul_comm]
  simp_rw [hrew]
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simp only [stepLim, hu, ↓reduceIte]
    exact tendsto_gaussianQ_atBot.comp (hnat.atTop_mul_const_of_neg hu)
  · simp only [stepLim, lt_irrefl, ↓reduceIte, mul_zero, gaussianQ_zero]
    exact tendsto_const_nhds
  · simp only [stepLim, not_lt.mpr hu.le, hu.ne', ↓reduceIte]
    exact tendsto_gaussianQ_atTop.comp (hnat.atTop_mul_const hu)

private lemma tendsto_integral_prodStep_inv_succ {I ι : Type*} [Fintype I] [Fintype ι]
    (C : I → ι → ℝ) (r : I → ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ g, prodStep (((n : ℝ) + 1)⁻¹) r (fun i ↦ ∑ a : ι, C i a * g a)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) atTop
      (𝓝 (∫ g, (∏ i : I, stepLim ((∑ a : ι, C i a * g a) - r i))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1))) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun _ ↦ (continuous_prodStep _ r fun _ ↦ by fun_prop).aestronglyMeasurable)
    (integrable_const 1)
    (fun _ ↦ ae_of_all _ fun _ ↦ by
      dsimp only [prodStep]
      rw [Real.norm_eq_abs, abs_of_nonneg (prod_smoothStep_nonneg _ _ _ _)]
      exact prod_smoothStep_le_one _ _ _ _)
    (ae_of_all _ fun g ↦ tendsto_finsetProd Finset.univ fun i _ ↦
      tendsto_smoothStep_inv_succ _)

private lemma integrable_stepLim_prod {I ι : Type*} [Fintype I] [Fintype ι]
    (C : I → ι → ℝ) (r : I → ℝ) :
    Integrable (fun g : ι → ℝ ↦ ∏ i : I, stepLim ((∑ a : ι, C i a * g a) - r i))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).mono'
    (Finset.measurable_prod Finset.univ fun i _ ↦
      measurable_stepLim.comp ((by fun_prop : Continuous fun g : ι → ℝ ↦
        ∑ a : ι, C i a * g a).measurable.sub measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ stepLim_nonneg _)]
      exact Finset.prod_le_one₀ (fun _ _ ↦ stepLim_nonneg _) (fun _ _ ↦ stepLim_le_one _))

private lemma slepian_pi_gaussianReal_forall_lt_le {I ι₁ ι₂ : Type*}
    [Finite I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hvar : ∀ i : I, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i j : I, ∑ a : ι₁, A i a * A j a ≤ ∑ b : ι₂, B i b * B j b)
    (r : I → ℝ) :
    (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | ∀ i : I, ∑ a : ι₁, A i a * g a < r i} ≤
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | ∀ i : I, ∑ b : ι₂, B i b * h b ≤ r i} := by
  have := Fintype.ofFinite I
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : (ι₁ → ℝ) → I → ℝ := fun g i ↦ ∑ a : ι₁, A i a * g a
  let Y : (ι₂ → ℝ) → I → ℝ := fun h i ↦ ∑ b : ι₂, B i b * h b
  let L : (I → ℝ) → ℝ := fun z ↦ ∏ i : I, stepLim (z i - r i)
  have hL_le : ∫ g, L (X g) ∂μ₁ ≤ ∫ h, L (Y h) ∂μ₂ :=
    le_of_tendsto_of_tendsto (tendsto_integral_prodStep_inv_succ A r)
      (tendsto_integral_prodStep_inv_succ B r) (Eventually.of_forall fun n ↦
        integral_prodStep_le_of_cov_le A B hvar hcov (inv_pos.mpr (by positivity)) r)
  have hL_nonneg (z : I → ℝ) : 0 ≤ L z := Finset.prod_nonneg fun i _ ↦ stepLim_nonneg _
  have hL_le_one (z : I → ℝ) : L z ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ stepLim_nonneg _) (fun i _ ↦ stepLim_le_one _)
  have hs₁ : MeasurableSet {g | ∀ i : I, X g i < r i} := by
    rw [show {g | ∀ i : I, X g i < r i} = ⋂ i : I, {g | X g i < r i} by ext; simp]
    exact MeasurableSet.iInter fun i ↦
      (isOpen_lt (by dsimp [X]; fun_prop) continuous_const).measurableSet
  have hs₂ : MeasurableSet {h | ∀ i : I, Y h i ≤ r i} := by
    rw [show {h | ∀ i : I, Y h i ≤ r i} = ⋂ i : I, {h | Y h i ≤ r i} by ext; simp]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le (by dsimp [Y]; fun_prop) continuous_const).measurableSet
  have hlow : μ₁.real {g | ∀ i : I, X g i < r i} ≤ ∫ g, L (X g) ∂μ₁ := by
    rw [← integral_indicator_one hs₁]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hs₁)
      (integrable_stepLim_prod A r) fun g ↦ ?_
    by_cases hg : ∀ i : I, X g i < r i
    · rw [Set.indicator_of_mem hg]
      dsimp only [L]
      rw [Finset.prod_eq_one fun i _ ↦ by simp only [stepLim, sub_neg.mpr (hg i), ↓reduceIte]]
      rfl
    · rw [Set.indicator_of_notMem hg]; exact hL_nonneg _
  have hhigh : ∫ h, L (Y h) ∂μ₂ ≤ μ₂.real {h | ∀ i : I, Y h i ≤ r i} := by
    rw [← integral_indicator_one hs₂]
    refine integral_mono (integrable_stepLim_prod B r)
      ((integrable_const (1 : ℝ)).indicator hs₂) fun h ↦ ?_
    by_cases hh : ∀ i : I, Y h i ≤ r i
    · rw [Set.indicator_of_mem hh]; exact hL_le_one _
    · rw [Set.indicator_of_notMem hh]
      push Not at hh
      obtain ⟨i₀, hi₀⟩ := hh
      dsimp only [L]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        have hpos : 0 < Y h i₀ - r i₀ := sub_pos.mpr hi₀
        simp only [stepLim, not_lt.mpr hpos.le, hpos.ne', ↓reduceIte])]
  exact hlow.trans (hL_le.trans hhigh)

private lemma forall_lt_iff_exists_forall_le_sub_inv {I : Type*} [Finite I] (z r : I → ℝ) :
    (∀ i : I, z i < r i) ↔ ∃ m : ℕ, ∀ i : I, z i ≤ r i - ((m : ℝ) + 1)⁻¹ := by
  have := Fintype.ofFinite I
  classical
  constructor
  · intro h
    choose k hk using fun i : I ↦ exists_nat_one_div_lt (sub_pos.mpr (h i))
    let M : ℕ := Finset.univ.sup k
    refine ⟨M, fun i ↦ ?_⟩
    have hle : (k i : ℝ) + 1 ≤ (M : ℝ) + 1 := by
      gcongr; exact_mod_cast Finset.le_sup (f := k) (Finset.mem_univ i)
    have hinv : ((M : ℝ) + 1)⁻¹ ≤ ((k i : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hle
    have hki : ((k i : ℝ) + 1)⁻¹ < r i - z i := by simpa [one_div] using hk i
    linarith
  · rintro ⟨m, hm⟩ i
    have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    linarith [hm i]

private lemma measureReal_forall_lt_le_of_forall_le {I Ω₁ Ω₂ : Type*} [Finite I]
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P : Measure Ω₁} [IsFiniteMeasure P] {Q : Measure Ω₂} [IsFiniteMeasure Q]
    (X : Ω₁ → I → ℝ) (Y : Ω₂ → I → ℝ)
    (hle : ∀ r : I → ℝ, P.real {ω | ∀ i : I, X ω i ≤ r i} ≤ Q.real {ω | ∀ i : I, Y ω i ≤ r i})
    (r : I → ℝ) :
    P.real {ω | ∀ i : I, X ω i < r i} ≤ Q.real {ω | ∀ i : I, Y ω i < r i} := by
  let s : ℕ → Set Ω₁ := fun m ↦ {ω | ∀ i : I, X ω i ≤ r i - ((m : ℝ) + 1)⁻¹}
  have hs_mono : Monotone s := fun m n hmn ω hω i ↦ by
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith [hω i]
  have hs_union : ⋃ m : ℕ, s m = {ω | ∀ i : I, X ω i < r i} := by
    ext ω; simp only [mem_iUnion, mem_ofPred_eq, s]
    exact (forall_lt_iff_exists_forall_le_sub_inv (X ω) r).symm
  have htend : Tendsto (fun m : ℕ ↦ P.real (s m)) atTop
      (𝓝 (P.real {ω | ∀ i : I, X ω i < r i})) := by
    rw [← hs_union]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iUnion_atTop (μ := P) hs_mono)
  refine le_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
  have hsub : {ω : Ω₂ | ∀ i : I, Y ω i ≤ r i - ((m : ℝ) + 1)⁻¹} ⊆
      {ω : Ω₂ | ∀ i : I, Y ω i < r i} :=
    fun ω hω i ↦ by linarith [hω i, show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity]
  exact (hle fun i ↦ r i - ((m : ℝ) + 1)⁻¹).trans (measureReal_mono hsub)

private lemma measureReal_exists_ge_le_of_forall_lt {I Ω₁ Ω₂ : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P : Measure Ω₁} [IsProbabilityMeasure P] {Q : Measure Ω₂} [IsProbabilityMeasure Q]
    (X : Ω₁ → I → ℝ) (Y : Ω₂ → I → ℝ) (r : I → ℝ)
    (hnmX : NullMeasurableSet {ω | ∀ i : I, X ω i < r i} P)
    (hnmY : NullMeasurableSet {ω | ∀ i : I, Y ω i < r i} Q)
    (hlt : P.real {ω | ∀ i : I, X ω i < r i} ≤ Q.real {ω | ∀ i : I, Y ω i < r i}) :
    Q.real {ω | ∃ i : I, r i ≤ Y ω i} ≤ P.real {ω | ∃ i : I, r i ≤ X ω i} := by
  have h1 : {ω | ∃ i : I, r i ≤ X ω i} = {ω | ∀ i : I, X ω i < r i}ᶜ := by
    ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_lt]
  have h2 : {ω | ∃ i : I, r i ≤ Y ω i} = {ω | ∀ i : I, Y ω i < r i}ᶜ := by
    ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_lt]
  rw [h1, h2, probReal_compl_eq_one_sub₀ hnmX, probReal_compl_eq_one_sub₀ hnmY]
  linarith

private lemma measureReal_exists_gt_le_of_forall_le {I Ω₁ Ω₂ : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P : Measure Ω₁} [IsProbabilityMeasure P] {Q : Measure Ω₂} [IsProbabilityMeasure Q]
    (X : Ω₁ → I → ℝ) (Y : Ω₂ → I → ℝ) (r : I → ℝ)
    (hnmX : NullMeasurableSet {ω | ∀ i : I, X ω i ≤ r i} P)
    (hnmY : NullMeasurableSet {ω | ∀ i : I, Y ω i ≤ r i} Q)
    (hle : P.real {ω | ∀ i : I, X ω i ≤ r i} ≤ Q.real {ω | ∀ i : I, Y ω i ≤ r i}) :
    Q.real {ω | ∃ i : I, r i < Y ω i} ≤ P.real {ω | ∃ i : I, r i < X ω i} := by
  have h1 : {ω | ∃ i : I, r i < X ω i} = {ω | ∀ i : I, X ω i ≤ r i}ᶜ := by
    ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le]
  have h2 : {ω | ∃ i : I, r i < Y ω i} = {ω | ∀ i : I, Y ω i ≤ r i}ᶜ := by
    ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le]
  rw [h1, h2, probReal_compl_eq_one_sub₀ hnmX, probReal_compl_eq_one_sub₀ hnmY]
  linarith

/-- **Slepian's inequality for linear images of standard Gaussian vectors (closed orthants).**
If `A : I → ι₁ → ℝ` and `B : I → ι₂ → ℝ` have matching row squared norms and ordered row inner
products, then for every threshold vector `r : I → ℝ`, the probability that all coordinates stay
at or below `r` is no larger under `A` than under `B`. -/
theorem slepian_pi_gaussianReal_forall_le {I ι₁ ι₂ : Type*}
    [Finite I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hvar : ∀ i : I, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i j : I, ∑ a : ι₁, A i a * A j a ≤ ∑ b : ι₂, B i b * B j b)
    (r : I → ℝ) :
    (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | ∀ i : I, ∑ a : ι₁, A i a * g a ≤ r i} ≤
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | ∀ i : I, ∑ b : ι₂, B i b * h b ≤ r i} := by
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let s : ℕ → Set (ι₂ → ℝ) :=
    fun m ↦ {h | ∀ i : I, ∑ b : ι₂, B i b * h b ≤ r i + ((m : ℝ) + 1)⁻¹}
  have hs_meas (m : ℕ) : NullMeasurableSet (s m) μ₂ := by
    have : s m = ⋂ i : I, {h | ∑ b : ι₂, B i b * h b ≤ r i + ((m : ℝ) + 1)⁻¹} := by ext; simp [s]
    rw [this]
    exact (MeasurableSet.iInter fun i ↦
      (isClosed_le (by fun_prop) continuous_const).measurableSet).nullMeasurableSet
  have hs_anti : Antitone s := fun m n hmn h hh i ↦ by
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith [hh i]
  have hs_inter : ⋂ m : ℕ, s m = {h | ∀ i : I, ∑ b : ι₂, B i b * h b ≤ r i} := by
    ext h; simp only [mem_iInter, mem_ofPred_eq, s]
    constructor
    · intro hh i
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      have hm' : ((m : ℝ) + 1)⁻¹ < δ := by simpa [one_div] using hm
      linarith [hh m i]
    · intro hh m i; linarith [hh i, show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity]
  have htend : Tendsto (fun m : ℕ ↦ μ₂.real (s m)) atTop
      (𝓝 (μ₂.real {h | ∀ i : I, ∑ b : ι₂, B i b * h b ≤ r i})) := by
    rw [← hs_inter]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ₂ _)).comp
      (tendsto_measure_iInter_atTop hs_meas hs_anti ⟨0, measure_ne_top μ₂ _⟩)
  refine ge_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
  have hsub : {g : ι₁ → ℝ | ∀ i : I, ∑ a : ι₁, A i a * g a ≤ r i} ⊆
      {g : ι₁ → ℝ | ∀ i : I, ∑ a : ι₁, A i a * g a < r i + ((m : ℝ) + 1)⁻¹} :=
    fun g hg i ↦ by linarith [hg i, show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity]
  exact (measureReal_mono hsub).trans
    (slepian_pi_gaussianReal_forall_lt_le A B hvar hcov fun i ↦ r i + ((m : ℝ) + 1)⁻¹)

/-- **Slepian's inequality for linear images of standard Gaussian vectors (open orthants).** -/
theorem slepian_pi_gaussianReal_forall_lt {I ι₁ ι₂ : Type*}
    [Finite I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hvar : ∀ i : I, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i j : I, ∑ a : ι₁, A i a * A j a ≤ ∑ b : ι₂, B i b * B j b)
    (r : I → ℝ) :
    (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | ∀ i : I, ∑ a : ι₁, A i a * g a < r i} ≤
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | ∀ i : I, ∑ b : ι₂, B i b * h b < r i} :=
  measureReal_forall_lt_le_of_forall_le
    (fun (g : ι₁ → ℝ) i ↦ ∑ a : ι₁, A i a * g a) (fun (h : ι₂ → ℝ) i ↦ ∑ b : ι₂, B i b * h b)
    (slepian_pi_gaussianReal_forall_le A B hvar hcov) r

end SmoothInterpolation

/-! ### 2. Law identification and finite-dimensional Slepian inequalities -/

section FiniteDimensional

private lemma nullMeasurableSet_preimage_aemeasurable {Ω α : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace α] {P : Measure Ω}
    {f : Ω → α} (hf : AEMeasurable f P) {s : Set α} (hs : MeasurableSet s) :
    NullMeasurableSet (f ⁻¹' s) P := by
  refine NullMeasurableSet.congr (hf.measurable_mk hs).nullMeasurableSet ?_
  filter_upwards [hf.ae_eq_mk] with ω hω
  simp [hω]

private lemma exists_sqrt_map_eq_of_hasGaussianLaw {I Ω : Type*} [Fintype I]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → I → ℝ}
    (hU : HasGaussianLaw U P) (hU_mean : ∀ i : I, ∫ ω, U ω i ∂P = 0) :
    ∃ A : I → I → ℝ,
      (∀ i j : I, ∑ a : I, A i a * A j a = cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P]) ∧
      P.map U = (Measure.pi fun _ : I ↦ gaussianReal 0 1).map
        (fun g i ↦ ∑ a : I, A i a * g a) := by
  classical
  let S : Matrix I I ℝ := Matrix.of fun i j ↦ cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P]
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hU_memLp (i : I) : MemLp (fun ω ↦ U ω i) 2 P :=
    (hU.eval (X := fun i ω ↦ U ω i) i).memLp_two
  have hU_toLp : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (U ω)) P :=
    hU.toLp_pi (X := fun i ω ↦ U ω i) 2
  have : IsGaussian (P.map (fun ω ↦ WithLp.toLp 2 (U ω))) := hU_toLp.isGaussian_map
  have hS_herm : S.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, S, Matrix.of_apply]
    exact covariance_comm _ _
  have hS_psd : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hS_herm fun x ↦ ?_
    have hcov_eq := covarianceBilin_apply_pi hU_memLp (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    have hnn := covarianceBilin_self_nonneg (μ := P.map (fun ω ↦ WithLp.toLp 2 (U ω)))
      (WithLp.toLp 2 x)
    rw [hcov_eq] at hnn
    refine hnn.trans_eq ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, S, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hmap_lp : P.map (fun ω ↦ WithLp.toLp 2 (U ω)) = multivariateGaussian 0 S := by
    apply IsGaussian.ext
    · rw [integral_id_multivariateGaussian',
        integral_map hU_toLp.aemeasurable aestronglyMeasurable_id]
      ext i
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hU_toLp.integrable
      simpa using hproj.symm.trans (hU_mean i)
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun I ℝ).toBasis fun i j ↦ ?_
      simp only [ContinuousLinearMap.toBilinForm_apply, OrthonormalBasis.coe_toBasis]
      rw [covarianceBilin_apply_basisFun hU_memLp i j,
        covarianceBilin_multivariateGaussian hS_psd]
      simp [S]
  have hmg : multivariateGaussian (0 : EuclideanSpace ℝ I) S =
      (Measure.pi fun _ : I ↦ gaussianReal 0 1).map
        (fun g ↦ WithLp.toLp 2 fun i ↦ ∑ a : I, (CFC.sqrt S) i a * g a) := by
    rw [multivariateGaussian, ← map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext g i
    simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct]
  refine ⟨fun i a ↦ (CFC.sqrt S) i a, fun i j ↦ ?_, ?_⟩
  · simpa [Matrix.mul_apply, Matrix.transpose_apply, S] using
      congrFun (congrFun hS_psd.sqrt_mul_transpose_sqrt i) j
  · have hofLp_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) := by fun_prop
    have hcomp : Measure.map WithLp.ofLp (P.map (fun ω ↦ WithLp.toLp 2 (U ω))) = P.map U := by
      rw [Measure.map_congr hU_toLp.aemeasurable.ae_eq_mk,
        Measure.map_map hofLp_meas hU_toLp.aemeasurable.measurable_mk]
      exact Measure.map_congr (hU_toLp.aemeasurable.ae_eq_mk.symm.mono fun ω hω ↦ by simp [hω])
    have h1 := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ))
      (hmap_lp.trans hmg)
    rw [hcomp, Measure.map_map hofLp_meas (by fun_prop)] at h1
    exact h1

private lemma hasGaussianLaw_of_isGaussianProcess {I Ω : Type*} [Finite I]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {U : I → Ω → ℝ}
    (hU : IsGaussianProcess U P) : HasGaussianLaw (fun ω i ↦ U i ω) P := by
  have := Fintype.ofFinite I
  let e : (↥(Finset.univ : Finset I) → ℝ) ≃L[ℝ] (I → ℝ) :=
    { toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
      invFun := fun f i ↦ f i.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_pi fun i ↦
        continuous_apply (⟨i, Finset.mem_univ i⟩ : ↥(Finset.univ : Finset I))
      continuous_invFun := continuous_pi fun i ↦ continuous_apply i.val }
  exact (hU.hasGaussianLaw Finset.univ).map_equiv_fun e

private lemma measurableSet_forall_le {I : Type*} [Finite I] (r : I → ℝ) :
    MeasurableSet {z : I → ℝ | ∀ i : I, z i ≤ r i} := by
  rw [show {z : I → ℝ | ∀ i : I, z i ≤ r i} = ⋂ i : I, {z : I → ℝ | z i ≤ r i} by ext; simp]
  exact MeasurableSet.iInter fun i ↦
    (isClosed_le (continuous_apply i) continuous_const).measurableSet

private lemma measurableSet_forall_lt {I : Type*} [Finite I] (r : I → ℝ) :
    MeasurableSet {z : I → ℝ | ∀ i : I, z i < r i} := by
  rw [show {z : I → ℝ | ∀ i : I, z i < r i} = ⋂ i : I, {z : I → ℝ | z i < r i} by ext; simp]
  exact MeasurableSet.iInter fun i ↦
    (isOpen_lt (continuous_apply i) continuous_const).measurableSet

section HasGaussianLawSlepian

variable {I Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
  {P : Measure Ω₁} {Q : Measure Ω₂} {U : Ω₁ → I → ℝ} {V : Ω₂ → I → ℝ}

/-- **Slepian's inequality for centered Gaussian random vectors (`∀ i, U ω i ≤ r i`).**
If `U : Ω₁ → I → ℝ` and `V : Ω₂ → I → ℝ` have centered Gaussian laws on probability spaces with
equal marginal variances and pointwise ordered covariances `cov(U_i, U_j) ≤ cov(V_i, V_j)`, then
for every threshold vector `r : I → ℝ`, `P(∀ i, U_i ≤ r_i) ≤ Q(∀ i, V_i ≤ r_i)`. -/
theorem slepian_hasGaussianLaw_forall_le [Finite I]
    (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V Q)
    (hU_mean : ∀ i : I, ∫ ω, U ω i ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V ω i ∂Q = 0)
    (hvar : ∀ i : I,
      cov[fun ω ↦ U ω i, fun ω ↦ U ω i; P] = cov[fun ω ↦ V ω i, fun ω ↦ V ω i; Q])
    (hcov : ∀ i j : I,
      cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P] ≤ cov[fun ω ↦ V ω i, fun ω ↦ V ω j; Q])
    (r : I → ℝ) :
    P.real {ω | ∀ i : I, U ω i ≤ r i} ≤ Q.real {ω | ∀ i : I, V ω i ≤ r i} := by
  have := Fintype.ofFinite I
  obtain ⟨A, hA_cov, hmapU⟩ := exists_sqrt_map_eq_of_hasGaussianLaw hU hU_mean
  obtain ⟨B, hB_cov, hmapV⟩ := exists_sqrt_map_eq_of_hasGaussianLaw hV hV_mean
  have hAB_var (i : I) : ∑ a : I, A i a ^ 2 = ∑ b : I, B i b ^ 2 := by
    simp only [sq, hA_cov i i, hB_cov i i, hvar i]
  have hAB_cov (i j : I) : ∑ a : I, A i a * A j a ≤ ∑ b : I, B i b * B j b := by
    rw [hA_cov i j, hB_cov i j]; exact hcov i j
  have hs := measurableSet_forall_le r
  have hP_eq : P.real {ω | ∀ i : I, U ω i ≤ r i} =
      (Measure.pi fun _ : I ↦ gaussianReal 0 1).real
        {g | ∀ i : I, ∑ a : I, A i a * g a ≤ r i} := by
    rw [Measure.real, Measure.real]
    have h1 : P {ω | ∀ i : I, U ω i ≤ r i} = (P.map U) {z | ∀ i : I, z i ≤ r i} :=
      (Measure.map_apply_of_aemeasurable hU.aemeasurable hs).symm
    have h2 : (Measure.pi fun _ : I ↦ gaussianReal 0 1)
        {g | ∀ i : I, ∑ a : I, A i a * g a ≤ r i} =
        ((Measure.pi fun _ : I ↦ gaussianReal 0 1).map
          (fun g i ↦ ∑ a : I, A i a * g a)) {z | ∀ i : I, z i ≤ r i} :=
      (Measure.map_apply (by fun_prop) hs).symm
    rw [h1, h2, hmapU]
  have hQ_eq : Q.real {ω | ∀ i : I, V ω i ≤ r i} =
      (Measure.pi fun _ : I ↦ gaussianReal 0 1).real
        {h | ∀ i : I, ∑ b : I, B i b * h b ≤ r i} := by
    rw [Measure.real, Measure.real]
    have h1 : Q {ω | ∀ i : I, V ω i ≤ r i} = (Q.map V) {z | ∀ i : I, z i ≤ r i} :=
      (Measure.map_apply_of_aemeasurable hV.aemeasurable hs).symm
    have h2 : (Measure.pi fun _ : I ↦ gaussianReal 0 1)
        {h | ∀ i : I, ∑ b : I, B i b * h b ≤ r i} =
        ((Measure.pi fun _ : I ↦ gaussianReal 0 1).map
          (fun h i ↦ ∑ b : I, B i b * h b)) {z | ∀ i : I, z i ≤ r i} :=
      (Measure.map_apply (by fun_prop) hs).symm
    rw [h1, h2, hmapV]
  rw [hP_eq, hQ_eq]
  exact slepian_pi_gaussianReal_forall_le A B hAB_var hAB_cov r

/-- **Slepian's inequality for centered Gaussian random vectors (`∀ i, U ω i < r i`).** -/
theorem slepian_hasGaussianLaw_forall_lt [Finite I]
    (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V Q)
    (hU_mean : ∀ i : I, ∫ ω, U ω i ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V ω i ∂Q = 0)
    (hvar : ∀ i : I,
      cov[fun ω ↦ U ω i, fun ω ↦ U ω i; P] = cov[fun ω ↦ V ω i, fun ω ↦ V ω i; Q])
    (hcov : ∀ i j : I,
      cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P] ≤ cov[fun ω ↦ V ω i, fun ω ↦ V ω j; Q])
    (r : I → ℝ) :
    P.real {ω | ∀ i : I, U ω i < r i} ≤ Q.real {ω | ∀ i : I, V ω i < r i} := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hV.isProbabilityMeasure
  exact measureReal_forall_lt_le_of_forall_le U V
    (slepian_hasGaussianLaw_forall_le hU hV hU_mean hV_mean hvar hcov) r

/-- **Slepian's inequality for centered Gaussian random vectors (`∃ i, r i ≤ V ω i`).** -/
theorem slepian_hasGaussianLaw_exists_ge [Finite I]
    (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V Q)
    (hU_mean : ∀ i : I, ∫ ω, U ω i ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V ω i ∂Q = 0)
    (hvar : ∀ i : I,
      cov[fun ω ↦ U ω i, fun ω ↦ U ω i; P] = cov[fun ω ↦ V ω i, fun ω ↦ V ω i; Q])
    (hcov : ∀ i j : I,
      cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P] ≤ cov[fun ω ↦ V ω i, fun ω ↦ V ω j; Q])
    (r : I → ℝ) :
    Q.real {ω | ∃ i : I, r i ≤ V ω i} ≤ P.real {ω | ∃ i : I, r i ≤ U ω i} := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hV.isProbabilityMeasure
  exact measureReal_exists_ge_le_of_forall_lt U V r
    (nullMeasurableSet_preimage_aemeasurable hU.aemeasurable (measurableSet_forall_lt r))
    (nullMeasurableSet_preimage_aemeasurable hV.aemeasurable (measurableSet_forall_lt r))
    (slepian_hasGaussianLaw_forall_lt hU hV hU_mean hV_mean hvar hcov r)

/-- **Slepian's inequality for centered Gaussian random vectors (`∃ i, r i < V ω i`).** -/
theorem slepian_hasGaussianLaw_exists_gt [Finite I]
    (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V Q)
    (hU_mean : ∀ i : I, ∫ ω, U ω i ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V ω i ∂Q = 0)
    (hvar : ∀ i : I,
      cov[fun ω ↦ U ω i, fun ω ↦ U ω i; P] = cov[fun ω ↦ V ω i, fun ω ↦ V ω i; Q])
    (hcov : ∀ i j : I,
      cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P] ≤ cov[fun ω ↦ V ω i, fun ω ↦ V ω j; Q])
    (r : I → ℝ) :
    Q.real {ω | ∃ i : I, r i < V ω i} ≤ P.real {ω | ∃ i : I, r i < U ω i} := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hV.isProbabilityMeasure
  exact measureReal_exists_gt_le_of_forall_le U V r
    (nullMeasurableSet_preimage_aemeasurable hU.aemeasurable (measurableSet_forall_le r))
    (nullMeasurableSet_preimage_aemeasurable hV.aemeasurable (measurableSet_forall_le r))
    (slepian_hasGaussianLaw_forall_le hU hV hU_mean hV_mean hvar hcov r)

/-- **Slepian's inequality for maxima of centered Gaussian random vectors (`HasGaussianLaw`).** -/
theorem slepian_hasGaussianLaw_sup'_ge [Fintype I] [Nonempty I]
    (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V Q)
    (hU_mean : ∀ i : I, ∫ ω, U ω i ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V ω i ∂Q = 0)
    (hvar : ∀ i : I,
      cov[fun ω ↦ U ω i, fun ω ↦ U ω i; P] = cov[fun ω ↦ V ω i, fun ω ↦ V ω i; Q])
    (hcov : ∀ i j : I,
      cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P] ≤ cov[fun ω ↦ V ω i, fun ω ↦ V ω j; Q])
    (r : ℝ) :
    Q.real {ω | r ≤ Finset.univ.sup' Finset.univ_nonempty (V ω)} ≤
      P.real {ω | r ≤ Finset.univ.sup' Finset.univ_nonempty (U ω)} := by
  have h1 : {ω | r ≤ Finset.univ.sup' Finset.univ_nonempty (U ω)} =
      {ω | ∃ i : I, r ≤ U ω i} := by ext ω; simp [Finset.le_sup'_iff]
  have h2 : {ω | r ≤ Finset.univ.sup' Finset.univ_nonempty (V ω)} =
      {ω | ∃ i : I, r ≤ V ω i} := by ext ω; simp [Finset.le_sup'_iff]
  rw [h1, h2]
  exact slepian_hasGaussianLaw_exists_ge hU hV hU_mean hV_mean hvar hcov (fun _ ↦ r)

end HasGaussianLawSlepian

section FiniteProcessSlepian

variable {I Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
  {P : Measure Ω₁} {Q : Measure Ω₂} {U : I → Ω₁ → ℝ} {V : I → Ω₂ → ℝ}

/-- **Slepian's inequality for finite-index Gaussian processes (`∀ i, U i ω ≤ r i`).** -/
theorem slepian_measure_forall_le [Finite I]
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hU_mean : ∀ i : I, ∫ ω, U i ω ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V i ω ∂Q = 0)
    (hvar : ∀ i : I, cov[U i, U i; P] = cov[V i, V i; Q])
    (hcov : ∀ i j : I, cov[U i, U j; P] ≤ cov[V i, V j; Q])
    (r : I → ℝ) :
    P.real {ω | ∀ i : I, U i ω ≤ r i} ≤ Q.real {ω | ∀ i : I, V i ω ≤ r i} :=
  slepian_hasGaussianLaw_forall_le
    (hasGaussianLaw_of_isGaussianProcess hU) (hasGaussianLaw_of_isGaussianProcess hV)
    hU_mean hV_mean hvar hcov r

/-- **Slepian's inequality for finite-index Gaussian processes (`∀ i, U i ω < r i`).** -/
theorem slepian_measure_forall_lt [Finite I]
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hU_mean : ∀ i : I, ∫ ω, U i ω ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V i ω ∂Q = 0)
    (hvar : ∀ i : I, cov[U i, U i; P] = cov[V i, V i; Q])
    (hcov : ∀ i j : I, cov[U i, U j; P] ≤ cov[V i, V j; Q])
    (r : I → ℝ) :
    P.real {ω | ∀ i : I, U i ω < r i} ≤ Q.real {ω | ∀ i : I, V i ω < r i} :=
  slepian_hasGaussianLaw_forall_lt
    (hasGaussianLaw_of_isGaussianProcess hU) (hasGaussianLaw_of_isGaussianProcess hV)
    hU_mean hV_mean hvar hcov r

/-- **Slepian's inequality for finite-index Gaussian processes (`∃ i, r i ≤ V i ω`).** -/
theorem slepian_measure_exists_ge [Finite I]
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hU_mean : ∀ i : I, ∫ ω, U i ω ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V i ω ∂Q = 0)
    (hvar : ∀ i : I, cov[U i, U i; P] = cov[V i, V i; Q])
    (hcov : ∀ i j : I, cov[U i, U j; P] ≤ cov[V i, V j; Q])
    (r : I → ℝ) :
    Q.real {ω | ∃ i : I, r i ≤ V i ω} ≤ P.real {ω | ∃ i : I, r i ≤ U i ω} :=
  slepian_hasGaussianLaw_exists_ge
    (hasGaussianLaw_of_isGaussianProcess hU) (hasGaussianLaw_of_isGaussianProcess hV)
    hU_mean hV_mean hvar hcov r

/-- **Slepian's inequality for finite-index Gaussian processes (`∃ i, r i < V i ω`).** -/
theorem slepian_measure_exists_gt [Finite I]
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hU_mean : ∀ i : I, ∫ ω, U i ω ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V i ω ∂Q = 0)
    (hvar : ∀ i : I, cov[U i, U i; P] = cov[V i, V i; Q])
    (hcov : ∀ i j : I, cov[U i, U j; P] ≤ cov[V i, V j; Q])
    (r : I → ℝ) :
    Q.real {ω | ∃ i : I, r i < V i ω} ≤ P.real {ω | ∃ i : I, r i < U i ω} :=
  slepian_hasGaussianLaw_exists_gt
    (hasGaussianLaw_of_isGaussianProcess hU) (hasGaussianLaw_of_isGaussianProcess hV)
    hU_mean hV_mean hvar hcov r

/-- **Slepian's inequality for maxima of finite-index Gaussian processes.** -/
theorem slepian_measure_sup'_ge [Fintype I] [Nonempty I]
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hU_mean : ∀ i : I, ∫ ω, U i ω ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V i ω ∂Q = 0)
    (hvar : ∀ i : I, cov[U i, U i; P] = cov[V i, V i; Q])
    (hcov : ∀ i j : I, cov[U i, U j; P] ≤ cov[V i, V j; Q])
    (r : ℝ) :
    Q.real {ω | r ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ V i ω)} ≤
      P.real {ω | r ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ U i ω)} :=
  slepian_hasGaussianLaw_sup'_ge
    (hasGaussianLaw_of_isGaussianProcess hU) (hasGaussianLaw_of_isGaussianProcess hV)
    hU_mean hV_mean hvar hcov r

end FiniteProcessSlepian

end FiniteDimensional

/-! ### 3. Continuous-trajectory Gaussian process Slepian inequalities -/

section ContinuousProcess

private lemma sSup_image_le_iff_forall_dense {τ : Type*} [TopologicalSpace τ]
    {K : Set τ} (hK : IsCompact K) (hK_ne : K.Nonempty)
    {d : ℕ → K} (hd : DenseRange d) {f : τ → ℝ} (hf : ContinuousOn f K) (c : ℝ) :
    sSup (f '' K) ≤ c ↔ ∀ m : ℕ, f (d m).val ≤ c := by
  have hbdd : BddAbove (f '' K) := (hK.image_of_continuousOn hf).bddAbove
  rw [csSup_le_iff hbdd (hK_ne.image f)]
  constructor
  · intro h m; exact h (f (d m).val) ⟨(d m).val, (d m).property, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    have hclosed : IsClosed {y : K | f y.val ≤ c} := isClosed_le hf.domRestrict continuous_const
    have hsub : Set.range d ⊆ {y : K | f y.val ≤ c} := by rintro _ ⟨m, rfl⟩; exact h m
    have hall : (Set.univ : Set K) ⊆ {y : K | f y.val ≤ c} := by
      rw [← hd.closure_eq]; exact closure_minimal hsub hclosed
    exact hall (mem_univ ⟨x, hx⟩)

private lemma exists_dense_seq_of_compact {τ : Type*} [TopologicalSpace τ]
    [TopologicalSpace.PseudoMetrizableSpace τ]
    {K : Set τ} (hK : IsCompact K) (hK_ne : K.Nonempty) :
    ∃ d : ℕ → K, DenseRange d := by
  have : Nonempty K := hK_ne.to_subtype
  have : TopologicalSpace.SeparableSpace K := hK.isSeparable.separableSpace
  exact TopologicalSpace.exists_dense_seq K

private lemma nullMeasurableSet_forall_sSup_le {τ ι Ω : Type*}
    [TopologicalSpace τ] [TopologicalSpace.PseudoMetrizableSpace τ] [Finite ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {U : τ → Ω → ℝ}
    (hU : IsGaussianProcess U P) {T : ι → Set τ}
    (hT_comp : ∀ j, IsCompact (T j)) (hT_ne : ∀ j, (T j).Nonempty)
    (hU_cont : ∀ j, ∀ᵐ ω ∂P, ContinuousOn (U · ω) (T j)) (r : ι → ℝ) :
    NullMeasurableSet {ω | ∀ j : ι, sSup ((U · ω) '' T j) ≤ r j} P := by
  choose d hd using fun j : ι ↦ exists_dense_seq_of_compact (hT_comp j) (hT_ne j)
  have hae : {ω | ∀ j : ι, sSup ((U · ω) '' T j) ≤ r j} =ᵐ[P]
      ⋂ j : ι, ⋂ m : ℕ, {ω | U (d j m).val ω ≤ r j} := by
    filter_upwards [ae_all_iff.mpr hU_cont] with ω hω
    simp only [mem_ofPred_eq, mem_iInter]
    exact forall_congr' fun j ↦
      sSup_image_le_iff_forall_dense (hT_comp j) (hT_ne j) (hd j) (hω j) (r j)
  refine NullMeasurableSet.congr ?_ hae.symm
  refine NullMeasurableSet.iInter fun j ↦ NullMeasurableSet.iInter fun m ↦ ?_
  exact nullMeasurableSet_preimage_aemeasurable (hU.aemeasurable (d j m).val) measurableSet_Iic

private lemma nullMeasurableSet_forall_sSup_lt {τ ι Ω : Type*}
    [TopologicalSpace τ] [TopologicalSpace.PseudoMetrizableSpace τ] [Finite ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {U : τ → Ω → ℝ}
    (hU : IsGaussianProcess U P) {T : ι → Set τ}
    (hT_comp : ∀ j, IsCompact (T j)) (hT_ne : ∀ j, (T j).Nonempty)
    (hU_cont : ∀ j, ∀ᵐ ω ∂P, ContinuousOn (U · ω) (T j)) (r : ι → ℝ) :
    NullMeasurableSet {ω | ∀ j : ι, sSup ((U · ω) '' T j) < r j} P := by
  have heq : {ω | ∀ j : ι, sSup ((U · ω) '' T j) < r j} =
      ⋃ k : ℕ, {ω | ∀ j : ι, sSup ((U · ω) '' T j) ≤ r j - ((k : ℝ) + 1)⁻¹} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion]
    exact forall_lt_iff_exists_forall_le_sub_inv (fun j ↦ sSup ((U · ω) '' T j)) r
  rw [heq]
  exact NullMeasurableSet.iUnion fun k ↦
    nullMeasurableSet_forall_sSup_le hU hT_comp hT_ne hU_cont fun j ↦ r j - ((k : ℝ) + 1)⁻¹

section ContinuousProcessTheorems

variable {τ ι Ω₁ Ω₂ : Type*}
  [TopologicalSpace τ] [TopologicalSpace.PseudoMetrizableSpace τ] [Finite ι]
  {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
  {P : Measure Ω₁} {Q : Measure Ω₂} {U : τ → Ω₁ → ℝ} {V : τ → Ω₂ → ℝ} {T : ι → Set τ}

/-- **Slepian's inequality for continuous-trajectory Gaussian processes (`∀ j, sSup ≤ r j`).**
Let `U` and `V` be Gaussian processes on a pseudometrizable space `τ` whose paths are a.s.
continuous on each nonempty compact set `T j` (`j : ι`, `ι` finite). If `U` and `V` are centered
with equal variances and ordered covariances on `⋃ j, T j`, then for every threshold vector `r`,
`P(∀ j, sup_{t ∈ T j} U_t ≤ r j) ≤ Q(∀ j, sup_{t ∈ T j} V_t ≤ r j)`. -/
theorem slepian_process_forall_sSup_le
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hT_comp : ∀ j, IsCompact (T j)) (hT_ne : ∀ j, (T j).Nonempty)
    (hU_cont : ∀ j, ∀ᵐ ω ∂P, ContinuousOn (U · ω) (T j))
    (hV_cont : ∀ j, ∀ᵐ ω ∂Q, ContinuousOn (V · ω) (T j))
    (hU_mean : ∀ t ∈ ⋃ j, T j, ∫ ω, U t ω ∂P = 0)
    (hV_mean : ∀ t ∈ ⋃ j, T j, ∫ ω, V t ω ∂Q = 0)
    (hvar : ∀ t ∈ ⋃ j, T j, cov[U t, U t; P] = cov[V t, V t; Q])
    (hcov : ∀ s ∈ ⋃ j, T j, ∀ t ∈ ⋃ j, T j, cov[U s, U t; P] ≤ cov[V s, V t; Q])
    (r : ι → ℝ) :
    P.real {ω | ∀ j : ι, sSup ((U · ω) '' T j) ≤ r j} ≤
      Q.real {ω | ∀ j : ι, sSup ((V · ω) '' T j) ≤ r j} := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hV.isProbabilityMeasure
  choose d hd using fun j : ι ↦ exists_dense_seq_of_compact (hT_comp j) (hT_ne j)
  let A : ℕ → Set Ω₁ := fun M ↦ {ω | ∀ p : ι × Fin (M + 1), U (d p.1 p.2).val ω ≤ r p.1}
  let B : ℕ → Set Ω₂ := fun M ↦ {ω | ∀ p : ι × Fin (M + 1), V (d p.1 p.2).val ω ≤ r p.1}
  have hA_anti : Antitone A := fun _ _ hMN _ hω p ↦ hω (p.1, Fin.castLE (by omega) p.2)
  have hB_anti : Antitone B := fun _ _ hMN _ hω p ↦ hω (p.1, Fin.castLE (by omega) p.2)
  have hA_meas (M : ℕ) : NullMeasurableSet (A M) P := by
    have : A M = ⋂ p : ι × Fin (M + 1), {ω | U (d p.1 p.2).val ω ≤ r p.1} := by ext; simp [A]
    rw [this]
    exact NullMeasurableSet.iInter fun p ↦
      nullMeasurableSet_preimage_aemeasurable (hU.aemeasurable (d p.1 p.2).val) measurableSet_Iic
  have hB_meas (M : ℕ) : NullMeasurableSet (B M) Q := by
    have : B M = ⋂ p : ι × Fin (M + 1), {ω | V (d p.1 p.2).val ω ≤ r p.1} := by ext; simp [B]
    rw [this]
    exact NullMeasurableSet.iInter fun p ↦
      nullMeasurableSet_preimage_aemeasurable (hV.aemeasurable (d p.1 p.2).val) measurableSet_Iic
  have hA_ae : {ω | ∀ j : ι, sSup ((U · ω) '' T j) ≤ r j} =ᵐ[P] ⋂ M : ℕ, A M := by
    filter_upwards [ae_all_iff.mpr hU_cont] with ω hω
    simp only [mem_ofPred_eq, mem_iInter, A, Prod.forall]
    refine ⟨fun h M j m ↦
      (sSup_image_le_iff_forall_dense (hT_comp j) (hT_ne j) (hd j) (hω j) (r j)).mp (h j) m,
      fun h j ↦ (sSup_image_le_iff_forall_dense (hT_comp j) (hT_ne j) (hd j) (hω j) (r j)).mpr
        fun m ↦ h m j ⟨m, Nat.lt_succ_self m⟩⟩
  have hB_ae : {ω | ∀ j : ι, sSup ((V · ω) '' T j) ≤ r j} =ᵐ[Q] ⋂ M : ℕ, B M := by
    filter_upwards [ae_all_iff.mpr hV_cont] with ω hω
    simp only [mem_ofPred_eq, mem_iInter, B, Prod.forall]
    refine ⟨fun h M j m ↦
      (sSup_image_le_iff_forall_dense (hT_comp j) (hT_ne j) (hd j) (hω j) (r j)).mp (h j) m,
      fun h j ↦ (sSup_image_le_iff_forall_dense (hT_comp j) (hT_ne j) (hd j) (hω j) (r j)).mpr
        fun m ↦ h m j ⟨m, Nat.lt_succ_self m⟩⟩
  have hlimA : Tendsto (fun M : ℕ ↦ P.real (A M)) atTop
      (𝓝 (P.real {ω | ∀ j : ι, sSup ((U · ω) '' T j) ≤ r j})) := by
    rw [measureReal_congr hA_ae]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top P _⟩)
  have hlimB : Tendsto (fun M : ℕ ↦ Q.real (B M)) atTop
      (𝓝 (Q.real {ω | ∀ j : ι, sSup ((V · ω) '' T j) ≤ r j})) := by
    rw [measureReal_congr hB_ae]
    exact (ENNReal.tendsto_toReal (measure_ne_top Q _)).comp
      (tendsto_measure_iInter_atTop hB_meas hB_anti ⟨0, measure_ne_top Q _⟩)
  refine le_of_tendsto_of_tendsto hlimA hlimB (Eventually.of_forall fun M ↦ ?_)
  let f : ι × Fin (M + 1) → τ := fun p ↦ (d p.1 p.2).val
  have hf_mem (p : ι × Fin (M + 1)) : f p ∈ ⋃ j, T j := mem_iUnion.mpr ⟨p.1, (d p.1 p.2).property⟩
  exact slepian_measure_forall_le (hU.comp_right f) (hV.comp_right f)
    (fun p ↦ hU_mean (f p) (hf_mem p)) (fun p ↦ hV_mean (f p) (hf_mem p))
    (fun p ↦ hvar (f p) (hf_mem p)) (fun p q ↦ hcov (f p) (hf_mem p) (f q) (hf_mem q))
    (fun p ↦ r p.1)

/-- **Slepian's inequality for continuous-trajectory Gaussian processes (`∀ j, sSup < r j`).** -/
theorem slepian_process_forall_sSup_lt
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hT_comp : ∀ j, IsCompact (T j)) (hT_ne : ∀ j, (T j).Nonempty)
    (hU_cont : ∀ j, ∀ᵐ ω ∂P, ContinuousOn (U · ω) (T j))
    (hV_cont : ∀ j, ∀ᵐ ω ∂Q, ContinuousOn (V · ω) (T j))
    (hU_mean : ∀ t ∈ ⋃ j, T j, ∫ ω, U t ω ∂P = 0)
    (hV_mean : ∀ t ∈ ⋃ j, T j, ∫ ω, V t ω ∂Q = 0)
    (hvar : ∀ t ∈ ⋃ j, T j, cov[U t, U t; P] = cov[V t, V t; Q])
    (hcov : ∀ s ∈ ⋃ j, T j, ∀ t ∈ ⋃ j, T j, cov[U s, U t; P] ≤ cov[V s, V t; Q])
    (r : ι → ℝ) :
    P.real {ω | ∀ j : ι, sSup ((U · ω) '' T j) < r j} ≤
      Q.real {ω | ∀ j : ι, sSup ((V · ω) '' T j) < r j} := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hV.isProbabilityMeasure
  exact measureReal_forall_lt_le_of_forall_le
    (fun ω j ↦ sSup ((U · ω) '' T j)) (fun ω j ↦ sSup ((V · ω) '' T j))
    (slepian_process_forall_sSup_le hU hV hT_comp hT_ne hU_cont hV_cont hU_mean hV_mean hvar hcov)
    r

/-- **Slepian's inequality for continuous-trajectory Gaussian processes (`∃ j, r j ≤ sSup`).** -/
theorem slepian_process_exists_sSup_ge
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hT_comp : ∀ j, IsCompact (T j)) (hT_ne : ∀ j, (T j).Nonempty)
    (hU_cont : ∀ j, ∀ᵐ ω ∂P, ContinuousOn (U · ω) (T j))
    (hV_cont : ∀ j, ∀ᵐ ω ∂Q, ContinuousOn (V · ω) (T j))
    (hU_mean : ∀ t ∈ ⋃ j, T j, ∫ ω, U t ω ∂P = 0)
    (hV_mean : ∀ t ∈ ⋃ j, T j, ∫ ω, V t ω ∂Q = 0)
    (hvar : ∀ t ∈ ⋃ j, T j, cov[U t, U t; P] = cov[V t, V t; Q])
    (hcov : ∀ s ∈ ⋃ j, T j, ∀ t ∈ ⋃ j, T j, cov[U s, U t; P] ≤ cov[V s, V t; Q])
    (r : ι → ℝ) :
    Q.real {ω | ∃ j : ι, r j ≤ sSup ((V · ω) '' T j)} ≤
      P.real {ω | ∃ j : ι, r j ≤ sSup ((U · ω) '' T j)} := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hV.isProbabilityMeasure
  exact measureReal_exists_ge_le_of_forall_lt
    (fun ω j ↦ sSup ((U · ω) '' T j)) (fun ω j ↦ sSup ((V · ω) '' T j)) r
    (nullMeasurableSet_forall_sSup_lt hU hT_comp hT_ne hU_cont r)
    (nullMeasurableSet_forall_sSup_lt hV hT_comp hT_ne hV_cont r)
    (slepian_process_forall_sSup_lt hU hV hT_comp hT_ne hU_cont hV_cont hU_mean hV_mean hvar hcov
      r)

/-- **Slepian's inequality for continuous-trajectory Gaussian processes (`∃ j, r j < sSup`).** -/
theorem slepian_process_exists_sSup_gt
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hT_comp : ∀ j, IsCompact (T j)) (hT_ne : ∀ j, (T j).Nonempty)
    (hU_cont : ∀ j, ∀ᵐ ω ∂P, ContinuousOn (U · ω) (T j))
    (hV_cont : ∀ j, ∀ᵐ ω ∂Q, ContinuousOn (V · ω) (T j))
    (hU_mean : ∀ t ∈ ⋃ j, T j, ∫ ω, U t ω ∂P = 0)
    (hV_mean : ∀ t ∈ ⋃ j, T j, ∫ ω, V t ω ∂Q = 0)
    (hvar : ∀ t ∈ ⋃ j, T j, cov[U t, U t; P] = cov[V t, V t; Q])
    (hcov : ∀ s ∈ ⋃ j, T j, ∀ t ∈ ⋃ j, T j, cov[U s, U t; P] ≤ cov[V s, V t; Q])
    (r : ι → ℝ) :
    Q.real {ω | ∃ j : ι, r j < sSup ((V · ω) '' T j)} ≤
      P.real {ω | ∃ j : ι, r j < sSup ((U · ω) '' T j)} := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hV.isProbabilityMeasure
  exact measureReal_exists_gt_le_of_forall_le
    (fun ω j ↦ sSup ((U · ω) '' T j)) (fun ω j ↦ sSup ((V · ω) '' T j)) r
    (nullMeasurableSet_forall_sSup_le hU hT_comp hT_ne hU_cont r)
    (nullMeasurableSet_forall_sSup_le hV hT_comp hT_ne hV_cont r)
    (slepian_process_forall_sSup_le hU hV hT_comp hT_ne hU_cont hV_cont hU_mean hV_mean hvar hcov
      r)

end ContinuousProcessTheorems

end ContinuousProcess

/-! ### 4. Two-dimensional non-vacuity witnesses and equal-variance sharpness -/

section Witnesses

/-- **Non-degenerate two-dimensional Slepian witness.** On `Fin 2`, standard independent Gaussians
`U = (g₀, g₁)` and non-degenerate positively correlated Gaussians
`V = (h₀, (1/2) h₀ + (√3 / 2) h₁)` (with covariance matrix `[[1, 1/2], [1/2, 1]]`) satisfy all
hypotheses of Slepian's inequality, yielding `P(∀ i, U_i ≤ r_i) ≤ P(∀ i, V_i ≤ r_i)` for every
threshold vector `r : Fin 2 → ℝ`. -/
theorem slepian_witness_fin_two_correlated (r : Fin 2 → ℝ) :
    let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    let A : Fin 2 → Fin 2 → ℝ := fun i a ↦ if i = a then 1 else 0
    let B : Fin 2 → Fin 2 → ℝ := fun i b ↦
      if i = 0 then (if b = 0 then 1 else 0)
      else (if b = 0 then (1 / 2 : ℝ) else Real.sqrt 3 / 2)
    (∀ i : Fin 2, ∑ a : Fin 2, A i a ^ 2 = ∑ b : Fin 2, B i b ^ 2) ∧
      (∀ i j : Fin 2, ∑ a : Fin 2, A i a * A j a ≤ ∑ b : Fin 2, B i b * B j b) ∧
      (∑ a : Fin 2, A 0 a * A 1 a < ∑ b : Fin 2, B 0 b * B 1 b) ∧
      μ.real {g | ∀ i : Fin 2, ∑ a : Fin 2, A i a * g a ≤ r i} ≤
        μ.real {h | ∀ i : Fin 2, ∑ b : Fin 2, B i b * h b ≤ r i} := by
  intro μ A B
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hvar : ∀ i : Fin 2, ∑ a : Fin 2, A i a ^ 2 = ∑ b : Fin 2, B i b ^ 2 := by
    intro i; fin_cases i
    · simp [A, B]
    · simp only [Fin.sum_univ_two, A, B, Fin.isValue]; norm_num; nlinarith
  have hcov : ∀ i j : Fin 2, ∑ a : Fin 2, A i a * A j a ≤ ∑ b : Fin 2, B i b * B j b := by
    intro i j; fin_cases i <;> fin_cases j
    · simp [A, B]
    · simp only [Fin.sum_univ_two, A, B, Fin.isValue]; norm_num
    · simp only [Fin.sum_univ_two, A, B, Fin.isValue]; norm_num
    · simp only [Fin.sum_univ_two, A, B, Fin.isValue]; norm_num; nlinarith
  have hstrict : ∑ a : Fin 2, A 0 a * A 1 a < ∑ b : Fin 2, B 0 b * B 1 b := by
    simp only [Fin.sum_univ_two, A, B, Fin.isValue]; norm_num
  exact ⟨hvar, hcov, hstrict, slepian_pi_gaussianReal_forall_le A B hvar hcov r⟩

/-- **Strict two-dimensional Slepian comparison at the origin.** Comparing independent standard
Gaussians `(g₀, g₁)` against comonotonic standard Gaussians `(h₀, h₀)` at threshold `r = 0` yields
exact orthant probabilities `1 / 4 < 1 / 2`. -/
theorem slepian_witness_fin_two_strict :
    let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    μ.real {g | ∀ i : Fin 2, g i ≤ 0} = 1 / 4 ∧
      μ.real {h | ∀ _ : Fin 2, h 0 ≤ 0} = 1 / 2 ∧
      μ.real {g | ∀ i : Fin 2, g i ≤ 0} < μ.real {h | ∀ _ : Fin 2, h 0 ≤ 0} := by
  intro μ
  have hhalf : (gaussianReal 0 1).real (Set.Iic (0 : ℝ)) = 1 / 2 := by
    have h1 := gaussianQ_eq_one_sub_cdf 0
    rw [gaussianQ_zero, cdf_eq_real] at h1; linarith
  have hind : μ.real {g | ∀ i : Fin 2, g i ≤ 0} = 1 / 4 := by
    have hset : {g : Fin 2 → ℝ | ∀ i : Fin 2, g i ≤ 0} =
        Set.univ.pi (fun _ : Fin 2 ↦ Set.Iic (0 : ℝ)) := by
      ext g; simp only [mem_ofPred_eq, mem_univ_pi, mem_Iic]
    rw [hset, Measure.real, Measure.pi_pi]
    simp only [Fin.prod_univ_two, ENNReal.toReal_mul]
    have h1 : ((gaussianReal 0 1) (Set.Iic (0 : ℝ))).toReal = 1 / 2 := hhalf
    rw [h1]; norm_num
  have hcomon : μ.real {h | ∀ _ : Fin 2, h 0 ≤ 0} = 1 / 2 := by
    have hset : {h : Fin 2 → ℝ | ∀ _ : Fin 2, h 0 ≤ 0} =
        (Function.eval (0 : Fin 2)) ⁻¹' Set.Iic (0 : ℝ) := by
      ext h; simp
    rw [hset, Measure.real,
      (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) (0 : Fin 2)).measure_preimage
        measurableSet_Iic.nullMeasurableSet]
    exact hhalf
  exact ⟨hind, hcomon, by linarith⟩

/-- **Equal-variance sharpness counterexample.** On `Fin 1`, the zero process `U = 0` and the
standard normal process `V = N(0, 1)` are both centered Gaussian processes with ordered
covariances `cov[U_0, U_0] = 0 ≤ 1 = cov[V_0, V_0]`, failing only the equal-variance hypothesis;
at threshold `r = 1`, Slepian's inequality reverses strictly (`1 > 1 - Q(1)`). -/
theorem not_slepian_without_equal_variance :
    let P : Measure ℝ := gaussianReal 0 1
    let U : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    let V : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    IsGaussianProcess U P ∧
      IsGaussianProcess V P ∧
      (∀ i : Fin 1, ∫ x, U i x ∂P = 0) ∧
      (∀ i : Fin 1, ∫ x, V i x ∂P = 0) ∧
      (∀ i j : Fin 1, cov[U i, U j; P] ≤ cov[V i, V j; P]) ∧
      ¬ (P.real {x | ∀ i : Fin 1, U i x ≤ 1} ≤ P.real {x | ∀ i : Fin 1, V i x ≤ 1}) := by
  intro P U V
  have hU_gp : IsGaussianProcess U P := by
    refine ⟨fun I ↦ ?_⟩
    have hconst : (fun x : ℝ ↦ I.restrict (U · x)) = fun _ ↦ (0 : I → ℝ) := rfl
    have hmeas : AEMeasurable (fun x : ℝ ↦ I.restrict (U · x)) P := by
      rw [hconst]; exact aemeasurable_const
    have hmap : P.map (fun x : ℝ ↦ I.restrict (U · x)) = Measure.dirac 0 := by
      rw [hconst, Measure.map_const, measure_univ, one_smul]
    exact ⟨hmeas, hmap ▸ inferInstance⟩
  have hV_gp : IsGaussianProcess V P := by
    refine ⟨fun I ↦ ?_⟩
    let L : ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    exact (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun L
  have hU_mean : ∀ i : Fin 1, ∫ x, U i x ∂P = 0 := fun _ ↦ integral_zero ℝ ℝ
  have hV_mean : ∀ i : Fin 1, ∫ x, V i x ∂P = 0 := fun _ ↦ by simp [P, V]
  have hcov : ∀ i j : Fin 1, cov[U i, U j; P] ≤ cov[V i, V j; P] := fun _ _ ↦ by
    have h0 : cov[fun _ : ℝ ↦ (0 : ℝ), fun _ : ℝ ↦ (0 : ℝ); P] = 0 := covariance_const_left 0
    have h1 : cov[fun x : ℝ ↦ x, fun x : ℝ ↦ x; P] = 1 := by
      change cov[id, id; P] = 1
      rw [covariance_self aemeasurable_id]
      simp [P]
    dsimp only [U, V]; rw [h0, h1]; norm_num
  have hnot : ¬ (P.real {x | ∀ i : Fin 1, U i x ≤ 1} ≤ P.real {x | ∀ i : Fin 1, V i x ≤ 1}) := by
    have hU_prob : P.real {x | ∀ i : Fin 1, U i x ≤ 1} = 1 := by
      have : {x : ℝ | ∀ i : Fin 1, U i x ≤ 1} = Set.univ := by ext x; simp [U]
      rw [this, probReal_univ]
    have hV_prob : P.real {x | ∀ i : Fin 1, V i x ≤ 1} = 1 - gaussianQ 1 := by
      have : {x : ℝ | ∀ i : Fin 1, V i x ≤ 1} = Set.Iic (1 : ℝ) := by ext x; simp [V]
      rw [this, ← cdf_eq_real]
      linarith [gaussianQ_eq_one_sub_cdf 1]
    rw [hU_prob, hV_prob]
    linarith [gaussianQ_pos 1]
  exact ⟨hU_gp, hV_gp, hU_mean, hV_mean, hcov, hnot⟩

end Witnesses

end ProbabilityTheory

end
