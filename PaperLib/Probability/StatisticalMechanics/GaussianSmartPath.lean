module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Gaussian Integration by Parts and Talagrand's Smart-Path Interpolation

This module develops univariate and multivariate Gaussian integration by parts (Stein's lemma) for
polynomially bounded continuously differentiable functions, together with Talagrand's Gaussian
smart-path interpolation derivative formula and its higher-order iterated derivative recursion
under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.integral_mul_gaussianReal_eq_integral_deriv`: univariate centered Gaussian
  integration by parts for `C¹` functions with polynomial growth.
- `ProbabilityTheory.integral_coord_mul_gaussian_eq_sum_cov`: multivariate centered Gaussian
  integration by parts expressing `𝔼[Z_i F(Z)]` as a covariance-weighted sum of partial
  derivatives.
- `ProbabilityTheory.gaussianSmartPath`, `ProbabilityTheory.gaussianSmartPathOp`: Talagrand's
  smart-path interpolation `Z_r = √r · u + √(1 - r) · v` and its second-order covariance-difference
  differential generator.
- `ProbabilityTheory.hasDerivAt_integral_gaussianSmartPath`,
  `ProbabilityTheory.deriv_integral_gaussianSmartPath`: first-order differentiation formula for
  `r ↦ 𝔼[F(Z_r)]` on `(0, 1)`.
- `ProbabilityTheory.iteratedDeriv_integral_gaussianSmartPath`,
  `ProbabilityTheory.iteratedDeriv_succ_integral_gaussianSmartPath`: higher-order iterated
  derivative recursion via powers of `gaussianSmartPathOp`.
- `ProbabilityTheory.integral_sq_gaussianReal_zero`,
  `ProbabilityTheory.deriv_integral_gaussianSmartPath_eq_zero_of_cov_eq`,
  `ProbabilityTheory.deriv_integral_quadratic_gaussianSmartPath`: base-case and covariance
  stationarity identities.

## References

* Qiang Wu, *Thouless-Anderson-Palmer equations for the Multi-species Sherrington-Kirkpatrick
  model*, arXiv:2308.09099 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Univariate Gaussian Integration by Parts with Polynomial Growth -/

section UnivariateIBP

private lemma one_add_nonneg_pow_le {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (1 + t) ^ m ≤ (2 : ℝ) ^ m * (1 + t ^ m) := by
  rcases le_or_gt t 1 with ht1 | ht1
  · calc (1 + t) ^ m ≤ (2 : ℝ) ^ m := by gcongr; linarith
      _ ≤ (2 : ℝ) ^ m * (1 + t ^ m) :=
        le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht m])
  · calc (1 + t) ^ m ≤ (2 * t) ^ m := by gcongr; linarith
      _ = (2 : ℝ) ^ m * t ^ m := mul_pow 2 t m
      _ ≤ (2 : ℝ) ^ m * (1 + t ^ m) := by gcongr; linarith

private lemma integrable_one_add_abs_pow_gaussianReal (μ : ℝ) (v : ℝ≥0) (m : ℕ) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ m) (gaussianReal μ v) := by
  have hpow : Integrable (fun x : ℝ ↦ ‖x‖ ^ m) (gaussianReal μ v) := by
    simpa using
      (memLp_id_gaussianReal' (μ := μ) (v := v) (m : ℝ≥0∞) (by simp)).integrable_norm_pow'
  have hmaj : Integrable (fun x : ℝ ↦ (2 : ℝ) ^ m * (1 + |x| ^ m)) (gaussianReal μ v) :=
    (((integrable_const (1 : ℝ)).add hpow).const_mul ((2 : ℝ) ^ m)).congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
  refine hmaj.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by positivity) m)]
  exact one_add_nonneg_pow_le (abs_nonneg x) m

private lemma integrable_of_abs_le_poly_gaussianReal (μ : ℝ) (v : ℝ≥0) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (gaussianReal μ v)) {C : ℝ} {m : ℕ}
    (hbound : ∀ x : ℝ, |g x| ≤ C * (1 + |x|) ^ m) : Integrable g (gaussianReal μ v) := by
  refine ((integrable_one_add_abs_pow_gaussianReal μ v m).const_mul (max C 0)).mono' hg
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hbound x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))

private lemma integrable_mul_of_abs_le_poly_gaussianReal (μ : ℝ) (v : ℝ≥0) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (gaussianReal μ v)) {C : ℝ} {m : ℕ}
    (hbound : ∀ x : ℝ, |g x| ≤ C * (1 + |x|) ^ m) :
    Integrable (fun x : ℝ ↦ x * g x) (gaussianReal μ v) := by
  refine integrable_of_abs_le_poly_gaussianReal μ v
    (aestronglyMeasurable_id.mul hg) (C := max C 0) (m := m + 1) fun x ↦ ?_
  rw [abs_mul, pow_succ', ← mul_assoc]
  have h1 : |x| ≤ 1 + |x| := by linarith
  have h2 : |g x| ≤ max C 0 * (1 + |x|) ^ m :=
    (hbound x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  calc |x| * |g x| ≤ (1 + |x|) * (max C 0 * (1 + |x|) ^ m) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = max C 0 * (1 + |x|) * (1 + |x|) ^ m := by ring

/-- Univariate centered Gaussian integration by parts: for `v : ℝ≥0` and `f ∈ C¹(ℝ)` such that
`f` and `f'` have polynomial growth,
`∫ x, x * f x ∂gaussianReal 0 v = v * ∫ x, f'(x) ∂gaussianReal 0 v`. -/
theorem integral_mul_gaussianReal_eq_integral_deriv (v : ℝ≥0) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hpoly : ∃ (C : ℝ) (m : ℕ), ∀ x : ℝ,
      |f x| ≤ C * (1 + |x|) ^ m ∧ |deriv f x| ≤ C * (1 + |x|) ^ m) :
    ∫ x, x * f x ∂gaussianReal 0 v = (v : ℝ) * ∫ x, deriv f x ∂gaussianReal 0 v := by
  obtain ⟨C, m, hbound⟩ := hpoly
  have hxf_int : Integrable (fun x ↦ (x - 0) * f x) (gaussianReal 0 v) := by
    simpa only [sub_zero] using integrable_mul_of_abs_le_poly_gaussianReal 0 v
      hf.continuous.aestronglyMeasurable fun x ↦ (hbound x).1
  have hdf_int : Integrable (deriv f) (gaussianReal 0 v) :=
    integrable_of_abs_le_poly_gaussianReal 0 v (hf.continuous_deriv le_rfl).aestronglyMeasurable
      fun x ↦ (hbound x).2
  simpa only [sub_zero] using
    TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
      0 v f (hf.differentiable one_ne_zero) hxf_int hdf_int

/-- Base-case sanity check: the second moment of `gaussianReal 0 v` equals `v`. -/
theorem integral_sq_gaussianReal_zero (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have h := integral_mul_gaussianReal_eq_integral_deriv v (f := fun x : ℝ ↦ x) contDiff_id
    ⟨1, 1, fun x ↦ ⟨by simp, by simp⟩⟩
  simp only [deriv_id'', integral_const, probReal_univ, one_smul, mul_one] at h
  simpa only [sq] using h

end UnivariateIBP

/-! ### 2. Multivariate Centered Gaussian Integration by Parts -/

section MultivariateIBP

private lemma norm_pi_single_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    ‖(Pi.single j 1 : ι → ℝ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k; by_cases hk : k = j <;> simp [hk]

private lemma integrable_one_add_norm_pow_of_hasGaussianLaw
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {Z : Ω → E} (hZ : HasGaussianLaw Z P) (m : ℕ) :
    Integrable (fun ω ↦ (1 + ‖Z ω‖) ^ m) P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hpow : Integrable (fun ω ↦ ‖Z ω‖ ^ m) P :=
    (hZ.memLp (p := (m : ℝ≥0∞)) (by simp)).integrable_norm_pow'
  have hmaj : Integrable (fun ω ↦ (2 : ℝ) ^ m * (1 + ‖Z ω‖ ^ m)) P :=
    (((integrable_const (1 : ℝ)).add hpow).const_mul ((2 : ℝ) ^ m)).congr
      (ae_of_all _ fun _ ↦ by simp)
  have hae : AEStronglyMeasurable (fun ω ↦ (1 + ‖Z ω‖) ^ m) P :=
    (((continuous_const.add continuous_norm).pow m).measurable.comp_aemeasurable
      hZ.aemeasurable).aestronglyMeasurable
  refine hmaj.mono' hae (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by positivity) m)]
  exact one_add_nonneg_pow_le (norm_nonneg (Z ω)) m

private lemma integrable_coord_mul_gaussian_zero_var
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Finite ι] {P : Measure Ω}
    {Z : Ω → (ι → ℝ)} (hZ : HasGaussianLaw Z P) (i : ι)
    (hσ : ∫ ω, (Z ω i) ^ 2 ∂P = 0) :
    ∀ᵐ ω ∂P, Z ω i = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hae_meas : AEStronglyMeasurable (fun ω ↦ (Z ω i) ^ 2) P :=
    (((continuous_apply i).pow 2).measurable.comp_aemeasurable
      hZ.aemeasurable).aestronglyMeasurable
  have hsq_int : Integrable (fun ω ↦ (Z ω i) ^ 2) P := by
    refine (integrable_one_add_norm_pow_of_hasGaussianLaw hZ 2).mono' hae_meas
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hi : |Z ω i| ≤ 1 + ‖Z ω‖ := by
      have : |Z ω i| ≤ ‖Z ω‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (Z ω) i
      linarith
    calc (Z ω i) ^ 2 = |Z ω i| ^ 2 := (sq_abs _).symm
      _ ≤ (1 + ‖Z ω‖) ^ 2 := by gcongr
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hsq_int).mp hσ
  filter_upwards [hae] with ω hω
  exact sq_eq_zero_iff.mp hω

private lemma hasDerivAt_comp_line {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (c y : ι → ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ F (t • c + y))
      (∑ j : ι, c j * fderiv ℝ F (x • c + y) (Pi.single j 1)) x := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • c + y) ((1 : ℝ) • c) x :=
    ((hasDerivAt_id x).smul_const c).add_const y
  have hcomp := (hF.differentiable one_ne_zero (x • c + y)).hasFDerivAt.comp_hasDerivAt x hline
  have hc_sum : c = ∑ j : ι, c j • Pi.single j 1 := by ext k; simp [Pi.single_apply]
  refine hcomp.congr_deriv ?_
  rw [one_smul]; conv_lhs => arg 2; rw [hc_sum]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, smul_eq_mul]

private lemma one_add_norm_line_pow_le {ι : Type*} [Fintype ι]
    (c y : ι → ℝ) (x : ℝ) (m : ℕ) :
    (1 + ‖x • c + y‖) ^ m ≤ (1 + ‖c‖ + ‖y‖) ^ m * (1 + |x|) ^ m := by
  have hnorm_le : 1 + ‖x • c + y‖ ≤ (1 + ‖c‖ + ‖y‖) * (1 + |x|) := by
    have h1 : ‖x • c + y‖ ≤ |x| * ‖c‖ + ‖y‖ := by
      calc
        ‖x • c + y‖ ≤ ‖x • c‖ + ‖y‖ := norm_add_le _ _
        _ = |x| * ‖c‖ + ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg x, norm_nonneg c, norm_nonneg y]
  calc
    (1 + ‖x • c + y‖) ^ m ≤ ((1 + ‖c‖ + ‖y‖) * (1 + |x|)) ^ m := by gcongr
    _ = (1 + ‖c‖ + ‖y‖) ^ m * (1 + |x|) ^ m := mul_pow _ _ m

/-- Multivariate centered Gaussian integration by parts (Stein's lemma): for a centered Gaussian
random vector `Z : Ω → (ι → ℝ)` and `F ∈ C¹(ℝ^ι)` with polynomial growth on `F` and `Df`,
`𝔼[Z_i F(Z)] = ∑_j 𝔼[Z_i Z_j] 𝔼[∂_j F(Z)]`. -/
theorem integral_coord_mul_gaussian_eq_sum_cov
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {Z : Ω → (ι → ℝ)} (hZ : HasGaussianLaw Z P) (hZ_mean : ∀ i : ι, ∫ ω, Z ω i ∂P = 0)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (hF_poly : ∃ (C : ℝ) (m : ℕ), ∀ x : ι → ℝ,
      |F x| ≤ C * (1 + ‖x‖) ^ m ∧ ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ m)
    (i : ι) :
    ∫ ω, Z ω i * F (Z ω) ∂P =
      ∑ j : ι, (∫ ω, Z ω i * Z ω j ∂P) * ∫ ω, fderiv ℝ F (Z ω) (Pi.single j 1) ∂P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  obtain ⟨C, m, hbound⟩ := hF_poly
  set σSq : ℝ := ∫ ω, (Z ω i) ^ 2 ∂P
  rcases eq_or_ne σSq 0 with hσ | hσ
  · have hae : ∀ᵐ ω ∂P, Z ω i = 0 := integrable_coord_mul_gaussian_zero_var hZ i hσ
    have hlhs : ∫ ω, Z ω i * F (Z ω) ∂P = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      simp [hω]
    have hrhs : ∀ j : ι, ∫ ω, Z ω i * Z ω j ∂P = 0 := fun j ↦ by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      simp [hω]
    simp [hlhs, hrhs]
  · set c : ι → ℝ := fun j ↦ (∫ ω, Z ω i * Z ω j ∂P) / σSq
    let Y : Ω → (ι → ℝ) := fun ω j ↦ Z ω j - c j * Z ω i
    have hZ_decomp : ∀ ω, Z ω = Z ω i • c + Y ω := fun ω ↦ by
      ext j
      simp [Y, mul_comm]
    let L : (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) :=
      (ContinuousLinearMap.proj i).prod
        (ContinuousLinearMap.id ℝ (ι → ℝ) - (ContinuousLinearMap.proj i).smulRight c)
    have hZY : HasGaussianLaw (fun ω ↦ (Z ω i, Y ω)) P := by
      convert hZ.map_fun L using 1
      ext ω <;> simp [L, Y, mul_comm]
    have hZY_indep : IndepFun (fun ω ↦ Z ω i) Y P := by
      let L' : (ℝ × (ι → ℝ)) →L[ℝ] (Unit → ℝ) × (ι → ℝ) :=
        ((1 : ℝ →L[ℝ] ℝ).smulRight (fun _ : Unit ↦ (1 : ℝ))).prodMap
          (ContinuousLinearMap.id ℝ (ι → ℝ))
      have hZY' : HasGaussianLaw (fun ω ↦ (fun _ : Unit ↦ Z ω i, fun j : ι ↦ Y ω j)) P := by
        convert hZY.map_fun L' using 1
        ext ω <;> simp [L']
      have hcov_zero : ∀ (u : Unit) (j : ι), cov[fun ω ↦ Z ω i, fun ω ↦ Y ω j; P] = 0 := by
        intro _ j
        have hYi : Integrable (fun ω ↦ Z ω i) P := (hZ.eval i).integrable
        have hYj : Integrable (fun ω ↦ Z ω j) P := (hZ.eval j).integrable
        have hY_mean : ∫ ω, Y ω j ∂P = 0 := by
          simp only [Y]
          rw [integral_sub hYj (hYi.const_mul (c j)), integral_const_mul, hZ_mean j, hZ_mean i]
          ring
        rw [covariance, hZ_mean i, hY_mean]
        simp only [sub_zero, Y]
        have hprod1 : Integrable (fun ω ↦ Z ω i * Z ω j) P :=
          (hZ.eval i).memLp_two.integrable_mul (hZ.eval j).memLp_two
        have hprod2 : Integrable (fun ω ↦ c j * (Z ω i) ^ 2) P := by
          have : (fun ω ↦ c j * (Z ω i) ^ 2) = fun ω ↦ c j * (Z ω i * Z ω i) := by
            ext ω; ring
          rw [this]
          exact ((hZ.eval i).memLp_two.integrable_mul (hZ.eval i).memLp_two).const_mul (c j)
        have hsub : (fun ω ↦ Z ω i * (Z ω j - c j * Z ω i)) =
            fun ω ↦ Z ω i * Z ω j - c j * (Z ω i) ^ 2 := by
          ext ω; ring
        rw [hsub, integral_sub hprod1 hprod2, integral_const_mul]
        simp only [c, σSq]
        rw [div_mul_cancel₀ _ hσ, sub_self]
      have hind := hZY'.indepFun_of_covariance_eval hcov_zero
      exact hind.comp (measurable_pi_apply ()) measurable_id
    let v : ℝ≥0 := ⟨σSq, integral_nonneg fun _ ↦ sq_nonneg _⟩
    have hv_coe : (v : ℝ) = σSq := rfl
    have hZi_law : P.map (fun ω ↦ Z ω i) = gaussianReal 0 v := by
      rw [(hZ.eval i).map_eq_gaussianReal, hZ_mean i]
      congr 1
      have hvar : Var[fun ω ↦ Z ω i; P] = σSq := by
        rw [variance_eq_integral (hZ.eval i).integrable.aemeasurable, hZ_mean i]
        simp [σSq]
      rw [hvar]
      ext
      exact Real.coe_toNNReal σSq (integral_nonneg fun _ ↦ sq_nonneg _)
    have hY_aem : AEMeasurable Y P := hZY.snd.aemeasurable
    have hZi_aem : AEMeasurable (fun ω ↦ Z ω i) P := (hZ.eval i).aemeasurable
    have hjoint_law : P.map (fun ω ↦ (Z ω i, Y ω)) = (gaussianReal 0 v).prod (P.map Y) :=
      (hZY_indep.hasLaw_prod ⟨hZi_aem, hZi_law⟩ ⟨hY_aem, rfl⟩).map_eq
    have hF_int_P : Integrable (fun ω ↦ Z ω i * F (Z ω)) P := by
      have hae_meas : AEStronglyMeasurable (fun ω ↦ Z ω i * F (Z ω)) P :=
        ((((continuous_apply i).measurable.comp_aemeasurable hZ.aemeasurable).mul
          (hF.continuous.measurable.comp_aemeasurable hZ.aemeasurable))).aestronglyMeasurable
      refine ((integrable_one_add_norm_pow_of_hasGaussianLaw hZ (m + 1)).const_mul (max C 0)).mono'
        hae_meas (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, pow_succ', ← mul_assoc]
      have h1 : |Z ω i| ≤ 1 + ‖Z ω‖ := by
        have : |Z ω i| ≤ ‖Z ω‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (Z ω) i
        linarith
      have h2 : |F (Z ω)| ≤ max C 0 * (1 + ‖Z ω‖) ^ m :=
        (hbound (Z ω)).1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      calc
        |Z ω i| * |F (Z ω)| ≤ (1 + ‖Z ω‖) * (max C 0 * (1 + ‖Z ω‖) ^ m) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = max C 0 * (1 + ‖Z ω‖) * (1 + ‖Z ω‖) ^ m := by ring
    have hdF_int_P : ∀ j : ι, Integrable (fun ω ↦ fderiv ℝ F (Z ω) (Pi.single j 1)) P := fun j ↦ by
      have hcont := (hF.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const : Continuous fun _ : ι → ℝ ↦ (Pi.single j 1 : ι → ℝ))
      have hae_meas : AEStronglyMeasurable (fun ω ↦ fderiv ℝ F (Z ω) (Pi.single j 1)) P :=
        (hcont.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
      refine ((integrable_one_add_norm_pow_of_hasGaussianLaw hZ m).const_mul (max C 0)).mono'
        hae_meas (ae_of_all _ fun ω ↦ ?_)
      calc
        ‖fderiv ℝ F (Z ω) (Pi.single j 1)‖ ≤ ‖fderiv ℝ F (Z ω)‖ * ‖(Pi.single j 1 : ι → ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (max C 0 * (1 + ‖Z ω‖) ^ m) * 1 :=
          mul_le_mul ((hbound (Z ω)).2.trans
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
            (norm_pi_single_one_le j) (norm_nonneg _) (by positivity)
        _ = max C 0 * (1 + ‖Z ω‖) ^ m := mul_one _
    have hΦ1_cont : Continuous (fun p : ℝ × (ι → ℝ) ↦ p.1 * F (p.1 • c + p.2)) :=
      continuous_fst.mul (hF.continuous.comp
        ((continuous_fst.smul continuous_const).add continuous_snd))
    have hΦ2_cont : ∀ j : ι,
        Continuous (fun p : ℝ × (ι → ℝ) ↦ fderiv ℝ F (p.1 • c + p.2) (Pi.single j 1)) := fun j ↦
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
        ((continuous_fst.smul continuous_const).add continuous_snd)
    have hΦ1_int : Integrable (fun p : ℝ × (ι → ℝ) ↦ p.1 * F (p.1 • c + p.2))
        ((gaussianReal 0 v).prod (P.map Y)) := by
      rw [← hjoint_law]
      refine (integrable_map_measure hΦ1_cont.aestronglyMeasurable
        (hZi_aem.prodMk hY_aem)).mpr ?_
      refine hF_int_P.congr (ae_of_all _ fun ω ↦ ?_)
      dsimp only [Function.comp_def]
      rw [← hZ_decomp ω]
    have hΦ2_int : ∀ j : ι,
        Integrable (fun p : ℝ × (ι → ℝ) ↦ fderiv ℝ F (p.1 • c + p.2) (Pi.single j 1))
          ((gaussianReal 0 v).prod (P.map Y)) := fun j ↦ by
      rw [← hjoint_law]
      refine (integrable_map_measure (hΦ2_cont j).aestronglyMeasurable
        (hZi_aem.prodMk hY_aem)).mpr ?_
      refine (hdF_int_P j).congr (ae_of_all _ fun ω ↦ ?_)
      dsimp only [Function.comp_def]
      rw [← hZ_decomp ω]
    have hline_ibp : ∀ y : ι → ℝ,
        ∫ x, x * F (x • c + y) ∂gaussianReal 0 v =
          ∑ j : ι, (∫ ω, Z ω i * Z ω j ∂P) *
            ∫ x, fderiv ℝ F (x • c + y) (Pi.single j 1) ∂gaussianReal 0 v := by
      intro y
      let gy : ℝ → ℝ := fun x ↦ F (x • c + y)
      have hgy_cd : ContDiff ℝ 1 gy :=
        hF.comp ((contDiff_id.smul contDiff_const).add contDiff_const)
      have hgy_deriv : deriv gy = fun x ↦ ∑ j : ι, c j * fderiv ℝ F (x • c + y) (Pi.single j 1) :=
        funext fun x ↦ (hasDerivAt_comp_line hF c y x).deriv
      let K : ℝ := 1 + ‖c‖ + ‖y‖
      let M : ℝ := 1 + (Fintype.card ι : ℝ) * ‖c‖
      have hM_ge_one : 1 ≤ M := by
        dsimp [M]; linarith [show 0 ≤ (Fintype.card ι : ℝ) * ‖c‖ by positivity]
      have hfd_line : ∀ (j : ι) (x : ℝ),
          |fderiv ℝ F (x • c + y) (Pi.single j 1)| ≤ max C 0 * K ^ m * (1 + |x|) ^ m := fun j x ↦ by
        rw [← Real.norm_eq_abs]
        calc
          ‖fderiv ℝ F (x • c + y) (Pi.single j 1)‖
              ≤ ‖fderiv ℝ F (x • c + y)‖ * ‖(Pi.single j 1 : ι → ℝ)‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ ≤ (max C 0 * (1 + ‖x • c + y‖) ^ m) * 1 :=
              mul_le_mul ((hbound _).2.trans
                (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
                (norm_pi_single_one_le j) (norm_nonneg _) (by positivity)
          _ ≤ max C 0 * (K ^ m * (1 + |x|) ^ m) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left (one_add_norm_line_pow_le c y x m) (le_max_right C 0)
          _ = max C 0 * K ^ m * (1 + |x|) ^ m := by ring
      have hgy_poly : ∃ (C' : ℝ) (m' : ℕ), ∀ x : ℝ,
          |gy x| ≤ C' * (1 + |x|) ^ m' ∧ |deriv gy x| ≤ C' * (1 + |x|) ^ m' := by
        refine ⟨max C 0 * M * K ^ m, m, fun x ↦ ?_⟩
        refine ⟨?_, ?_⟩
        · calc
            |gy x| ≤ max C 0 * (1 + ‖x • c + y‖) ^ m :=
              (hbound (x • c + y)).1.trans
                (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
            _ ≤ max C 0 * (K ^ m * (1 + |x|) ^ m) :=
              mul_le_mul_of_nonneg_left (one_add_norm_line_pow_le c y x m) (le_max_right C 0)
            _ ≤ max C 0 * M * K ^ m * (1 + |x|) ^ m := by
              have hK_nn : 0 ≤ K := by dsimp [K]; positivity
              have hle : max C 0 * K ^ m ≤ max C 0 * M * K ^ m :=
                mul_le_mul_of_nonneg_right
                  (le_mul_of_one_le_right (le_max_right C 0) hM_ge_one) (pow_nonneg hK_nn m)
              calc max C 0 * (K ^ m * (1 + |x|) ^ m)
                  = (max C 0 * K ^ m) * (1 + |x|) ^ m := by ring
                _ ≤ (max C 0 * M * K ^ m) * (1 + |x|) ^ m :=
                    mul_le_mul_of_nonneg_right hle (by positivity)
        · rw [hgy_deriv]
          calc
            |∑ j : ι, c j * fderiv ℝ F (x • c + y) (Pi.single j 1)|
                ≤ ∑ j : ι, |c j * fderiv ℝ F (x • c + y) (Pi.single j 1)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : ι, ‖c‖ * (max C 0 * K ^ m * (1 + |x|) ^ m) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul]
                have hcj : |c j| ≤ ‖c‖ := by
                  simpa [Real.norm_eq_abs] using norm_le_pi_norm c j
                exact mul_le_mul hcj (hfd_line j x) (abs_nonneg _) (norm_nonneg c)
            _ = ((Fintype.card ι : ℝ) * ‖c‖) * (max C 0 * K ^ m * (1 + |x|) ^ m) := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ M * (max C 0 * K ^ m * (1 + |x|) ^ m) := by
                refine mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) ?_
                exact mul_nonneg (mul_nonneg (le_max_right C 0) (by positivity)) (by positivity)
            _ = max C 0 * M * K ^ m * (1 + |x|) ^ m := by ring
      have hibp := integral_mul_gaussianReal_eq_integral_deriv v hgy_cd hgy_poly
      rw [hgy_deriv] at hibp
      have hterm_int : ∀ j : ι,
          Integrable (fun x : ℝ ↦ c j * fderiv ℝ F (x • c + y) (Pi.single j 1))
            (gaussianReal 0 v) := fun j ↦ by
        have hcont_j : Continuous (fun x : ℝ ↦ c j * fderiv ℝ F (x • c + y) (Pi.single j 1)) :=
          continuous_const.mul
            (((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
              ((continuous_id.smul continuous_const).add continuous_const))
        refine integrable_of_abs_le_poly_gaussianReal 0 v hcont_j.aestronglyMeasurable
          (C := |c j| * max C 0 * K ^ m) (m := m) fun x ↦ ?_
        rw [abs_mul]
        calc
          |c j| * |fderiv ℝ F (x • c + y) (Pi.single j 1)|
              ≤ |c j| * (max C 0 * K ^ m * (1 + |x|) ^ m) :=
                mul_le_mul_of_nonneg_left (hfd_line j x) (abs_nonneg _)
          _ = |c j| * max C 0 * K ^ m * (1 + |x|) ^ m := by ring
      calc
        ∫ x, x * F (x • c + y) ∂gaussianReal 0 v
            = (v : ℝ) * ∫ x, (∑ j : ι, c j * fderiv ℝ F (x • c + y) (Pi.single j 1))
                ∂gaussianReal 0 v := hibp
        _ = (v : ℝ) * ∑ j : ι, ∫ x, c j * fderiv ℝ F (x • c + y) (Pi.single j 1)
              ∂gaussianReal 0 v := by
            rw [integral_finsetSum _ fun j _ ↦ hterm_int j]
        _ = ∑ j : ι, ((v : ℝ) * c j) *
              ∫ x, fderiv ℝ F (x • c + y) (Pi.single j 1) ∂gaussianReal 0 v := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [integral_const_mul]
            ring
        _ = ∑ j : ι, (∫ ω, Z ω i * Z ω j ∂P) *
              ∫ x, fderiv ℝ F (x • c + y) (Pi.single j 1) ∂gaussianReal 0 v := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hv_coe]
            dsimp only [c, σSq]
            rw [mul_div_cancel₀ _ hσ]
    have : IsProbabilityMeasure (P.map Y) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hY_aem MeasurableSet.univ]; simp⟩
    calc
      ∫ ω, Z ω i * F (Z ω) ∂P
          = ∫ ω, Z ω i * F (Z ω i • c + Y ω) ∂P := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            dsimp only
            rw [← hZ_decomp ω]
      _ = ∫ p : ℝ × (ι → ℝ), p.1 * F (p.1 • c + p.2) ∂(P.map (fun ω ↦ (Z ω i, Y ω))) := by
            symm
            exact integral_map (hZi_aem.prodMk hY_aem) hΦ1_cont.aestronglyMeasurable
      _ = ∫ p : ℝ × (ι → ℝ), p.1 * F (p.1 • c + p.2) ∂((gaussianReal 0 v).prod (P.map Y)) := by
            rw [hjoint_law]
      _ = ∫ y, (∫ x, x * F (x • c + y) ∂gaussianReal 0 v) ∂(P.map Y) := by
            rw [integral_prod_symm _ hΦ1_int]
      _ = ∫ y, (∑ j : ι, (∫ ω, Z ω i * Z ω j ∂P) *
            ∫ x, fderiv ℝ F (x • c + y) (Pi.single j 1) ∂gaussianReal 0 v) ∂(P.map Y) := by
            refine integral_congr_ae (ae_of_all _ fun y ↦ hline_ibp y)
      _ = ∑ j : ι, ∫ y, (∫ ω, Z ω i * Z ω j ∂P) *
            (∫ x, fderiv ℝ F (x • c + y) (Pi.single j 1) ∂gaussianReal 0 v) ∂(P.map Y) := by
            refine integral_finsetSum _ fun j _ ↦ ?_
            exact ((hΦ2_int j).integral_prod_right).const_mul _
      _ = ∑ j : ι, (∫ ω, Z ω i * Z ω j ∂P) *
            ∫ y, (∫ x, fderiv ℝ F (x • c + y) (Pi.single j 1) ∂gaussianReal 0 v) ∂(P.map Y) := by
            refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ = ∑ j : ι, (∫ ω, Z ω i * Z ω j ∂P) *
            ∫ p : ℝ × (ι → ℝ), fderiv ℝ F (p.1 • c + p.2) (Pi.single j 1)
              ∂((gaussianReal 0 v).prod (P.map Y)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← integral_prod_symm _ (hΦ2_int j)]
      _ = ∑ j : ι, (∫ ω, Z ω i * Z ω j ∂P) *
            ∫ p : ℝ × (ι → ℝ), fderiv ℝ F (p.1 • c + p.2) (Pi.single j 1)
              ∂(P.map (fun ω ↦ (Z ω i, Y ω))) := by
            rw [← hjoint_law]
      _ = ∑ j : ι, (∫ ω, Z ω i * Z ω j ∂P) *
            ∫ ω, fderiv ℝ F (Z ω) (Pi.single j 1) ∂P := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
            rw [integral_map (hZi_aem.prodMk hY_aem) (hΦ2_cont j).aestronglyMeasurable]
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            dsimp only [Function.comp_def]
            rw [← hZ_decomp ω]

end MultivariateIBP

/-! ### 3. Talagrand's Gaussian Smart-Path Interpolation -/

section SmartPath

/-- Talagrand's Gaussian smart-path interpolation
`Z_r(ω)_i = √r · u(ω)_i + √(1 - r) · v(ω)_i` between two random vectors `u, v : Ω → (ι → ℝ)`. -/
@[expose] def gaussianSmartPath {Ω ι : Type*} (u v : Ω → (ι → ℝ)) (r : ℝ) (ω : Ω) (i : ι) : ℝ :=
  Real.sqrt r * u ω i + Real.sqrt (1 - r) * v ω i

/-- Definitional equation for `gaussianSmartPath`. -/
theorem gaussianSmartPath_def {Ω ι : Type*} (u v : Ω → (ι → ℝ)) (r : ℝ) :
    gaussianSmartPath u v r = fun ω i ↦ Real.sqrt r * u ω i + Real.sqrt (1 - r) * v ω i :=
  rfl

/-- Pointwise evaluation of `gaussianSmartPath`. -/
@[simp, grind =]
theorem gaussianSmartPath_apply {Ω ι : Type*} (u v : Ω → (ι → ℝ)) (r : ℝ) (ω : Ω) (i : ι) :
    gaussianSmartPath u v r ω i = Real.sqrt r * u ω i + Real.sqrt (1 - r) * v ω i :=
  rfl

/-- At `r = 0`, `gaussianSmartPath u v 0` reduces to `v`. -/
@[simp]
theorem gaussianSmartPath_zero {Ω ι : Type*} (u v : Ω → (ι → ℝ)) :
    gaussianSmartPath u v 0 = v := by
  ext ω i; simp

/-- At `r = 1`, `gaussianSmartPath u v 1` reduces to `u`. -/
@[simp]
theorem gaussianSmartPath_one {Ω ι : Type*} (u v : Ω → (ι → ℝ)) :
    gaussianSmartPath u v 1 = u := by
  ext ω i; simp

/-- The second-order covariance-difference differential operator governing Talagrand's Gaussian
smart-path interpolation:
`(L_{u,v} F)(x) = (1 / 2) ∑_{i, j} (𝔼[u_i u_j] - 𝔼[v_i v_j]) ∂_i ∂_j F(x)`. -/
@[expose] def gaussianSmartPathOp {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} (u v : Ω → (ι → ℝ)) (P : Measure Ω) (F : (ι → ℝ) → ℝ)
    (x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
    ((∫ ω, u ω i * u ω j ∂P) - (∫ ω, v ω i * v ω j ∂P)) *
      fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1)) x (Pi.single i 1)

/-- Definitional equation for `gaussianSmartPathOp`. -/
theorem gaussianSmartPathOp_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} (u v : Ω → (ι → ℝ)) (P : Measure Ω) (F : (ι → ℝ) → ℝ) :
    gaussianSmartPathOp u v P F = fun x ↦
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        ((∫ ω, u ω i * u ω j ∂P) - (∫ ω, v ω i * v ω j ∂P)) *
          fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1)) x (Pi.single i 1) :=
  rfl

/-- Pointwise evaluation of `gaussianSmartPathOp`. -/
@[simp, grind =]
theorem gaussianSmartPathOp_apply {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} (u v : Ω → (ι → ℝ)) (P : Measure Ω) (F : (ι → ℝ) → ℝ)
    (x : ι → ℝ) :
    gaussianSmartPathOp u v P F x =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        ((∫ ω, u ω i * u ω j ∂P) - (∫ ω, v ω i * v ω j ∂P)) *
          fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1)) x (Pi.single i 1) :=
  rfl

private def sumElimCLM (ι : Type*) :
    ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ι ⊕ ι → ℝ) where
  toLinearMap :=
    { toFun := fun p ↦ Sum.elim p.1 p.2
      map_add' := fun p q ↦ by ext (i | i) <;> simp
      map_smul' := fun c p ↦ by ext (i | i) <;> simp }
  cont := by
    refine continuous_pi fun k ↦ ?_
    rcases k with i | i
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd

private def smartPathCombCLM (ι : Type*) (r : ℝ) :
    (ι ⊕ ι → ℝ) →L[ℝ] (ι → ℝ) where
  toLinearMap :=
    { toFun := fun w i ↦ Real.sqrt r * w (Sum.inl i) + Real.sqrt (1 - r) * w (Sum.inr i)
      map_add' := fun w₁ w₂ ↦ by ext i; simp; ring
      map_smul' := fun c w ↦ by ext i; simp; ring }
  cont := by
    refine continuous_pi fun i ↦ ?_
    exact (continuous_const.mul (continuous_apply (Sum.inl i))).add
      (continuous_const.mul (continuous_apply (Sum.inr i)))

private lemma smartPathCombCLM_single_inl {ι : Type*} [DecidableEq ι]
    (r : ℝ) (j : ι) :
    smartPathCombCLM ι r (Pi.single (Sum.inl j) 1) = Real.sqrt r • Pi.single j 1 := by
  ext k
  simp [smartPathCombCLM, Pi.single_apply]

private lemma smartPathCombCLM_single_inr {ι : Type*} [DecidableEq ι]
    (r : ℝ) (j : ι) :
    smartPathCombCLM ι r (Pi.single (Sum.inr j) 1) = Real.sqrt (1 - r) • Pi.single j 1 := by
  ext k
  simp [smartPathCombCLM, Pi.single_apply]

private lemma norm_iteratedFDeriv_two_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv,
    show (1 : ℕ) = 0 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]

private lemma smartPath_continuous {ι : Type*} [Finite ι] (r : ℝ) :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
      (fun i ↦ Real.sqrt r * p.1 i + Real.sqrt (1 - r) * p.2 i)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (smartPathCombCLM ι r).continuous.comp (sumElimCLM ι).continuous

private lemma hasDerivAt_gaussianSmartPath_pointwise
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (u₀ v₀ : ι → ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ F (fun i ↦ Real.sqrt s * u₀ i + Real.sqrt (1 - s) * v₀ i))
      (∑ i : ι, ((2 * Real.sqrt r)⁻¹ * u₀ i - (2 * Real.sqrt (1 - r))⁻¹ * v₀ i) *
        fderiv ℝ F (fun i ↦ Real.sqrt r * u₀ i + Real.sqrt (1 - r) * v₀ i) (Pi.single i 1)) r := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have hsqrt1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt r)) r := hasDerivAt_sqrt hr.1.ne'
  have hsqrt2 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s))
      (1 / (2 * Real.sqrt (1 - r)) * (-1)) r :=
    (hasDerivAt_sqrt h1r_pos.ne').comp r ((hasDerivAt_id r).const_sub 1)
  have hvec : HasDerivAt
      (fun s : ℝ ↦ (fun i : ι ↦ Real.sqrt s * u₀ i + Real.sqrt (1 - s) * v₀ i))
      (fun i : ι ↦ (2 * Real.sqrt r)⁻¹ * u₀ i - (2 * Real.sqrt (1 - r))⁻¹ * v₀ i) r := by
    have heq1 : (fun s : ℝ ↦ (fun i : ι ↦ Real.sqrt s * u₀ i + Real.sqrt (1 - s) * v₀ i)) =
        fun s : ℝ ↦ ∑ i : ι, (Real.sqrt s * u₀ i + Real.sqrt (1 - s) * v₀ i) • Pi.single i 1 := by
      ext s k; simp [Pi.single_apply]
    have heq2 : (fun i : ι ↦ (2 * Real.sqrt r)⁻¹ * u₀ i - (2 * Real.sqrt (1 - r))⁻¹ * v₀ i) =
        ∑ i : ι,
          ((2 * Real.sqrt r)⁻¹ * u₀ i - (2 * Real.sqrt (1 - r))⁻¹ * v₀ i) • Pi.single i 1 := by
      ext k; simp [Pi.single_apply]
    rw [heq1, heq2]
    have h1 : ∀ i : ι, HasDerivAt (fun s : ℝ ↦ Real.sqrt s * u₀ i + Real.sqrt (1 - s) * v₀ i)
        ((2 * Real.sqrt r)⁻¹ * u₀ i - (2 * Real.sqrt (1 - r))⁻¹ * v₀ i) r := fun i ↦
      ((hsqrt1.mul_const (u₀ i)).add (hsqrt2.mul_const (v₀ i))).congr_deriv (by
        rw [one_div, mul_inv, one_div, mul_inv]; ring)
    exact HasDerivAt.fun_sum fun i _ ↦ (h1 i).smul_const (Pi.single i 1)
  have hcomp := (hF.differentiable one_ne_zero
    (fun i ↦ Real.sqrt r * u₀ i + Real.sqrt (1 - r) * v₀ i)).hasFDerivAt.comp_hasDerivAt r hvec
  set dZ : ι → ℝ := fun i ↦ (2 * Real.sqrt r)⁻¹ * u₀ i - (2 * Real.sqrt (1 - r))⁻¹ * v₀ i
  have hdZ_sum : dZ = ∑ i : ι, dZ i • Pi.single i 1 := by ext k; simp [Pi.single_apply]
  refine hcomp.congr_deriv ?_
  conv_lhs => arg 2; rw [hdZ_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

private lemma one_add_norm_smartPath_le_two_mul {ι : Type*} [Fintype ι]
    (u₀ v₀ : ι → ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    1 + ‖fun i : ι ↦ Real.sqrt r * u₀ i + Real.sqrt (1 - r) * v₀ i‖ ≤
      2 * (1 + ‖(u₀, v₀)‖) := by
  have hpi : ‖fun i : ι ↦ Real.sqrt r * u₀ i + Real.sqrt (1 - r) * v₀ i‖ ≤ ‖u₀‖ + ‖v₀‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hr1 : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr hr.2.le
    have hr2 : Real.sqrt (1 - r) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hr.1])
    have hu : |u₀ i| ≤ ‖u₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u₀ i
    have hv : |v₀ i| ≤ ‖v₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v₀ i
    calc
      ‖Real.sqrt r * u₀ i + Real.sqrt (1 - r) * v₀ i‖
          ≤ ‖Real.sqrt r * u₀ i‖ + ‖Real.sqrt (1 - r) * v₀ i‖ := norm_add_le _ _
      _ = Real.sqrt r * |u₀ i| + Real.sqrt (1 - r) * |v₀ i| := by
          simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 1 * ‖u₀‖ + 1 * ‖v₀‖ := by gcongr
      _ = ‖u₀‖ + ‖v₀‖ := by ring
  linarith [norm_fst_le (u₀, v₀), norm_snd_le (u₀, v₀)]

private lemma norm_smartPath_term_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} {C : ℝ} {m : ℕ}
    (hFd : ∀ x : ι → ℝ, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ m)
    {a b s : ℝ} (ha : 0 < a) (hb : b < 1) (hs : s ∈ Set.Ioo a b) (u₀ v₀ : ι → ℝ) (i : ι) :
    |((2 * Real.sqrt s)⁻¹ * u₀ i - (2 * Real.sqrt (1 - s))⁻¹ * v₀ i) *
      fderiv ℝ F (fun k ↦ Real.sqrt s * u₀ k + Real.sqrt (1 - s) * v₀ k) (Pi.single i 1)| ≤
      ((2 * Real.sqrt a)⁻¹ + (2 * Real.sqrt (1 - b))⁻¹) * (max C 0 * (2 : ℝ) ^ m) *
        (1 + ‖(u₀, v₀)‖) ^ (m + 1) := by
  have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ha hs.1, lt_trans hs.2 hb⟩
  have hca : (2 * Real.sqrt s)⁻¹ ≤ (2 * Real.sqrt a)⁻¹ :=
    inv_anti₀ (by positivity) (by gcongr; exact hs.1.le)
  have hcb : (2 * Real.sqrt (1 - s))⁻¹ ≤ (2 * Real.sqrt (1 - b))⁻¹ := by
    have : 0 < 1 - b := sub_pos.mpr hb
    exact inv_anti₀ (by positivity) (by gcongr; linarith [hs.2])
  have hu_i : |u₀ i| ≤ 1 + ‖(u₀, v₀)‖ := by
    have : |u₀ i| ≤ ‖u₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u₀ i
    linarith [norm_fst_le (u₀, v₀)]
  have hv_i : |v₀ i| ≤ 1 + ‖(u₀, v₀)‖ := by
    have : |v₀ i| ≤ ‖v₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v₀ i
    linarith [norm_snd_le (u₀, v₀)]
  have hnn1 : 0 ≤ (2 * Real.sqrt s)⁻¹ := inv_nonneg.mpr (by positivity)
  have hnn2 : 0 ≤ (2 * Real.sqrt (1 - s))⁻¹ := inv_nonneg.mpr (by positivity)
  have hcoeff : |(2 * Real.sqrt s)⁻¹ * u₀ i - (2 * Real.sqrt (1 - s))⁻¹ * v₀ i| ≤
      ((2 * Real.sqrt a)⁻¹ + (2 * Real.sqrt (1 - b))⁻¹) * (1 + ‖(u₀, v₀)‖) := by
    have h1 : |(2 * Real.sqrt s)⁻¹ * u₀ i - (2 * Real.sqrt (1 - s))⁻¹ * v₀ i| ≤
        (2 * Real.sqrt s)⁻¹ * |u₀ i| + (2 * Real.sqrt (1 - s))⁻¹ * |v₀ i| :=
      (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hnn1, abs_of_nonneg hnn2])
    have h2 : (2 * Real.sqrt s)⁻¹ * |u₀ i| ≤ (2 * Real.sqrt a)⁻¹ * (1 + ‖(u₀, v₀)‖) :=
      mul_le_mul hca hu_i (abs_nonneg _) (by positivity)
    have h3 : (2 * Real.sqrt (1 - s))⁻¹ * |v₀ i| ≤ (2 * Real.sqrt (1 - b))⁻¹ * (1 + ‖(u₀, v₀)‖) :=
      mul_le_mul hcb hv_i (abs_nonneg _) (by positivity)
    linarith
  have hfd : |fderiv ℝ F (fun k ↦ Real.sqrt s * u₀ k + Real.sqrt (1 - s) * v₀ k) (Pi.single i 1)| ≤
      max C 0 * (2 : ℝ) ^ m * (1 + ‖(u₀, v₀)‖) ^ m := by
    rw [← Real.norm_eq_abs]
    calc
      ‖fderiv ℝ F (fun k ↦ Real.sqrt s * u₀ k + Real.sqrt (1 - s) * v₀ k) (Pi.single i 1)‖
          ≤ ‖fderiv ℝ F (fun k ↦ Real.sqrt s * u₀ k + Real.sqrt (1 - s) * v₀ k)‖ *
              ‖(Pi.single i 1 : ι → ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (max C 0 * (1 + ‖fun k ↦ Real.sqrt s * u₀ k + Real.sqrt (1 - s) * v₀ k‖) ^ m) * 1 :=
          mul_le_mul ((hFd _).trans
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
            (norm_pi_single_one_le i) (norm_nonneg _) (by positivity)
      _ ≤ max C 0 * (2 * (1 + ‖(u₀, v₀)‖)) ^ m := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (one_add_norm_smartPath_le_two_mul u₀ v₀ hs01) m)
            (le_max_right C 0)
      _ = max C 0 * (2 : ℝ) ^ m * (1 + ‖(u₀, v₀)‖) ^ m := by rw [mul_pow]; ring
  rw [abs_mul]
  calc
    |(2 * Real.sqrt s)⁻¹ * u₀ i - (2 * Real.sqrt (1 - s))⁻¹ * v₀ i| *
        |fderiv ℝ F (fun k ↦ Real.sqrt s * u₀ k + Real.sqrt (1 - s) * v₀ k) (Pi.single i 1)|
        ≤ (((2 * Real.sqrt a)⁻¹ + (2 * Real.sqrt (1 - b))⁻¹) * (1 + ‖(u₀, v₀)‖)) *
            (max C 0 * (2 : ℝ) ^ m * (1 + ‖(u₀, v₀)‖) ^ m) :=
          mul_le_mul hcoeff hfd (abs_nonneg _) (by positivity)
    _ = ((2 * Real.sqrt a)⁻¹ + (2 * Real.sqrt (1 - b))⁻¹) * (max C 0 * (2 : ℝ) ^ m) *
          (1 + ‖(u₀, v₀)‖) ^ (m + 1) := by rw [pow_succ']; ring

private lemma integrable_proj_mul_fderiv_smartPath
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {u v : Ω → (ι → ℝ)} (huv_gauss : HasGaussianLaw (fun ω ↦ (u ω, v ω)) P)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {C : ℝ} {m : ℕ} (hFd : ∀ x : ι → ℝ, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ m)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (isFst : Bool) (i : ι) :
    Integrable (fun ω ↦ (if isFst then u ω i else v ω i) *
      fderiv ℝ F (gaussianSmartPath u v r ω) (Pi.single i 1)) P := by
  let Gi : (ι → ℝ) → ℝ := fun x ↦ fderiv ℝ F x (Pi.single i 1)
  have hGi_cd : ContDiff ℝ 1 Gi := by
    change ContDiff ℝ 1 ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) ∘ fderiv ℝ F)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.comp
      (hF.fderiv_right (m := 1) (by norm_num))
  have hae : AEStronglyMeasurable
      (fun ω ↦ (if isFst then u ω i else v ω i) * Gi (gaussianSmartPath u v r ω)) P := by
    have hcoord : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦ if isFst then p.1 i else p.2 i) := by
      cases isFst
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (continuous_apply i).comp continuous_snd
      · simp only [↓reduceIte]; exact (continuous_apply i).comp continuous_fst
    have hcomp_c := hcoord.mul (hGi_cd.continuous.comp (smartPath_continuous r))
    exact (hcomp_c.measurable.comp_aemeasurable huv_gauss.aemeasurable).aestronglyMeasurable
  refine ((integrable_one_add_norm_pow_of_hasGaussianLaw huv_gauss (m + 1)).const_mul
    (max C 0 * (2 : ℝ) ^ m)).mono' hae (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, pow_succ', ← mul_assoc]
  have h1 : |if isFst then u ω i else v ω i| ≤ 1 + ‖(u ω, v ω)‖ := by
    cases isFst
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : |v ω i| ≤ ‖v ω‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v ω) i
      linarith [norm_snd_le (u ω, v ω)]
    · simp only [↓reduceIte]
      have : |u ω i| ≤ ‖u ω‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u ω) i
      linarith [norm_fst_le (u ω, v ω)]
  have h2 : |Gi (gaussianSmartPath u v r ω)| ≤
      max C 0 * (2 : ℝ) ^ m * (1 + ‖(u ω, v ω)‖) ^ m := by
    rw [← Real.norm_eq_abs]
    calc
      ‖Gi (gaussianSmartPath u v r ω)‖
          ≤ ‖fderiv ℝ F (gaussianSmartPath u v r ω)‖ * ‖(Pi.single i 1 : ι → ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (max C 0 * (1 + ‖gaussianSmartPath u v r ω‖) ^ m) * 1 :=
          mul_le_mul ((hFd _).trans
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
            (norm_pi_single_one_le i) (norm_nonneg _) (by positivity)
      _ ≤ max C 0 * (2 * (1 + ‖(u ω, v ω)‖)) ^ m := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (one_add_norm_smartPath_le_two_mul (u ω) (v ω) hr) m)
            (le_max_right C 0)
      _ = max C 0 * (2 : ℝ) ^ m * (1 + ‖(u ω, v ω)‖) ^ m := by rw [mul_pow]; ring
  calc
    |if isFst then u ω i else v ω i| * |Gi (gaussianSmartPath u v r ω)|
        ≤ (1 + ‖(u ω, v ω)‖) * (max C 0 * (2 : ℝ) ^ m * (1 + ‖(u ω, v ω)‖) ^ m) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = max C 0 * (2 : ℝ) ^ m * (1 + ‖(u ω, v ω)‖) * (1 + ‖(u ω, v ω)‖) ^ m := by ring

/-- **Talagrand's Gaussian Smart-Path Interpolation Formula** (`HasDerivAt` form):
for independent centered Gaussian vectors `u, v : Ω → (ι → ℝ)` and `F ∈ C²(ℝ^ι)` with polynomial
growth up to second order, `r ↦ 𝔼[F(√r · u + √(1 - r) · v)]` is differentiable on `(0, 1)` with
derivative `(1 / 2) ∑_{i, j} (𝔼[u_i u_j] - 𝔼[v_i v_j]) 𝔼[∂_i ∂_j F(Z_r)]`. -/
theorem hasDerivAt_integral_gaussianSmartPath
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {u v : Ω → (ι → ℝ)} (hu : HasGaussianLaw u P) (hv : HasGaussianLaw v P)
    (hu_mean : ∀ i : ι, ∫ ω, u ω i ∂P = 0) (hv_mean : ∀ i : ι, ∫ ω, v ω i ∂P = 0)
    (huv : IndepFun u v P)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_poly : ∃ (C : ℝ) (m : ℕ), ∀ x : ι → ℝ,
      |F x| ≤ C * (1 + ‖x‖) ^ m ∧ ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ m ∧
        ‖iteratedFDeriv ℝ 2 F x‖ ≤ C * (1 + ‖x‖) ^ m)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ ∫ ω, F (gaussianSmartPath u v s ω) ∂P)
      ((1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        ((∫ ω, u ω i * u ω j ∂P) - (∫ ω, v ω i * v ω j ∂P)) *
          ∫ ω, fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1))
            (gaussianSmartPath u v r ω) (Pi.single i 1) ∂P) r := by
  have : IsProbabilityMeasure P := hu.isProbabilityMeasure
  obtain ⟨C, m, hbound⟩ := hF_poly
  have huv_gauss : HasGaussianLaw (fun ω ↦ (u ω, v ω)) P := huv.hasGaussianLaw hu hv
  let a : ℝ := r / 2
  let b : ℝ := (r + 1) / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith [hr.1]
  have hb_lt_one : b < 1 := by dsimp [b]; linarith [hr.2]
  have hr_mem_ab : r ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith [hr.1], by dsimp [b]; linarith [hr.2]⟩
  have hab_sub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs ↦
    ⟨lt_trans ha_pos hs.1, lt_trans hs.2 hb_lt_one⟩
  let Φ : ℝ → Ω → ℝ := fun s ω ↦ F (gaussianSmartPath u v s ω)
  let Φ' : ℝ → Ω → ℝ := fun s ω ↦
    ∑ i : ι, ((2 * Real.sqrt s)⁻¹ * u ω i - (2 * Real.sqrt (1 - s))⁻¹ * v ω i) *
      fderiv ℝ F (gaussianSmartPath u v s ω) (Pi.single i 1)
  have hΦ_aem : ∀ s : ℝ, AEStronglyMeasurable (Φ s) P := fun s ↦
    ((hF.continuous.comp (smartPath_continuous s)).measurable.comp_aemeasurable
      huv_gauss.aemeasurable).aestronglyMeasurable
  have hterm_aem : ∀ (s : ℝ) (i : ι), AEStronglyMeasurable (fun ω ↦
      ((2 * Real.sqrt s)⁻¹ * u ω i - (2 * Real.sqrt (1 - s))⁻¹ * v ω i) *
        fderiv ℝ F (gaussianSmartPath u v s ω) (Pi.single i 1)) P := fun s i ↦ by
    have hcont_i : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
        ((2 * Real.sqrt s)⁻¹ * p.1 i - (2 * Real.sqrt (1 - s))⁻¹ * p.2 i) *
          fderiv ℝ F (fun k ↦ Real.sqrt s * p.1 k + Real.sqrt (1 - s) * p.2 k)
            (Pi.single i 1)) :=
      ((continuous_const.mul ((continuous_apply i).comp continuous_fst)).sub
        (continuous_const.mul ((continuous_apply i).comp continuous_snd))).mul
        (((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
          (smartPath_continuous s))
    exact (hcont_i.measurable.comp_aemeasurable huv_gauss.aemeasurable).aestronglyMeasurable
  have hΦ'_aem : ∀ s : ℝ, AEStronglyMeasurable (Φ' s) P := fun s ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hterm_aem s i
  have hΦr_int : Integrable (Φ r) P := by
    refine ((integrable_one_add_norm_pow_of_hasGaussianLaw huv_gauss m).const_mul
      (max C 0 * (2 : ℝ) ^ m)).mono' (hΦ_aem r) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc
      |F (gaussianSmartPath u v r ω)|
          ≤ max C 0 * (1 + ‖gaussianSmartPath u v r ω‖) ^ m :=
            (hbound _).1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      _ ≤ max C 0 * (2 * (1 + ‖(u ω, v ω)‖)) ^ m :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity)
                (one_add_norm_smartPath_le_two_mul (u ω) (v ω) hr) m)
              (le_max_right C 0)
      _ = max C 0 * (2 : ℝ) ^ m * (1 + ‖(u ω, v ω)‖) ^ m := by rw [mul_pow]; ring
  let M_ab : ℝ := ((2 * Real.sqrt a)⁻¹ + (2 * Real.sqrt (1 - b))⁻¹) * (max C 0 * (2 : ℝ) ^ m)
  let bound : Ω → ℝ := fun ω ↦ (Fintype.card ι : ℝ) * M_ab * (1 + ‖(u ω, v ω)‖) ^ (m + 1)
  have hbound_int : Integrable bound P :=
    (integrable_one_add_norm_pow_of_hasGaussianLaw huv_gauss (m + 1)).const_mul _
  have hdom : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioo a b, ‖Φ' s ω‖ ≤ bound ω := by
    refine ae_of_all _ fun ω s hs ↦ ?_
    rw [Real.norm_eq_abs]
    calc
      |Φ' s ω| ≤ ∑ i : ι, |((2 * Real.sqrt s)⁻¹ * u ω i - (2 * Real.sqrt (1 - s))⁻¹ * v ω i) *
          fderiv ℝ F (gaussianSmartPath u v s ω) (Pi.single i 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, M_ab * (1 + ‖(u ω, v ω)‖) ^ (m + 1) :=
          Finset.sum_le_sum fun i _ ↦
            norm_smartPath_term_le (fun x ↦ (hbound x).2.1) ha_pos hb_lt_one hs (u ω) (v ω) i
      _ = bound ω := by simp [Finset.sum_const, nsmul_eq_mul, bound, mul_assoc]
  have hdiff_pt : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioo a b, HasDerivAt (fun t ↦ Φ t ω) (Φ' s ω) s :=
    ae_of_all _ fun ω s hs ↦
      hasDerivAt_gaussianSmartPath_pointwise (hF.of_le (by norm_num)) (u ω) (v ω) (hab_sub hs)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds hr_mem_ab.1 hr_mem_ab.2)
    (Eventually.of_forall hΦ_aem) hΦr_int (hΦ'_aem r) hdom hbound_int hdiff_pt).2
  let W : Ω → (ι ⊕ ι → ℝ) := fun ω ↦ sumElimCLM ι (u ω, v ω)
  have hW : HasGaussianLaw W P := huv_gauss.map_fun (sumElimCLM ι)
  have hW_mean : ∀ k : ι ⊕ ι, ∫ ω, W ω k ∂P = 0 := fun k ↦ by
    rcases k with i | i
    · exact hu_mean i
    · exact hv_mean i
  have huv_orth : ∀ i j : ι, ∫ ω, u ω i * v ω j ∂P = 0 := fun i j ↦ by
    have hind_ij : IndepFun (fun ω ↦ u ω i) (fun ω ↦ v ω j) P :=
      huv.comp (measurable_pi_apply i) (measurable_pi_apply j)
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_ij
      (hu.eval i).integrable.aestronglyMeasurable
      (hv.eval j).integrable.aestronglyMeasurable, hu_mean i, hv_mean j, mul_zero]
  have hW_path : ∀ ω : Ω, smartPathCombCLM ι r (W ω) = gaussianSmartPath u v r ω := fun ω ↦ by
    ext i; simp [W, sumElimCLM, smartPathCombCLM]
  have hterm_ibp : ∀ i : ι,
      ∫ ω, ((2 * Real.sqrt r)⁻¹ * u ω i - (2 * Real.sqrt (1 - r))⁻¹ * v ω i) *
        fderiv ℝ F (gaussianSmartPath u v r ω) (Pi.single i 1) ∂P =
      (1 / 2 : ℝ) * ∑ j : ι, ((∫ ω, u ω i * u ω j ∂P) - (∫ ω, v ω i * v ω j ∂P)) *
        ∫ ω, fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1))
          (gaussianSmartPath u v r ω) (Pi.single i 1) ∂P := by
    intro i
    let Gi : (ι → ℝ) → ℝ := fun x ↦ fderiv ℝ F x (Pi.single i 1)
    let Hi : (ι ⊕ ι → ℝ) → ℝ := fun w ↦ Gi (smartPathCombCLM ι r w)
    have hGi_cd : ContDiff ℝ 1 Gi := by
      change ContDiff ℝ 1 ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) ∘ fderiv ℝ F)
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.comp
        (hF.fderiv_right (m := 1) (by norm_num))
    have hHi_cd : ContDiff ℝ 1 Hi := hGi_cd.comp (smartPathCombCLM ι r).contDiff
    have hGi_fderiv : ∀ x w : ι → ℝ,
        fderiv ℝ Gi x w = fderiv ℝ (fderiv ℝ F) x w (Pi.single i 1) := fun x w ↦ by
      have h1 : HasFDerivAt ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) ∘ fderiv ℝ F)
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).hasFDerivAt.comp x
          ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) ∘ fderiv ℝ F) x w = _
      rw [h1.fderiv]; rfl
    have hHi_poly : ∃ (C' : ℝ) (m' : ℕ), ∀ w : ι ⊕ ι → ℝ,
        |Hi w| ≤ C' * (1 + ‖w‖) ^ m' ∧ ‖fderiv ℝ Hi w‖ ≤ C' * (1 + ‖w‖) ^ m' := by
      let Lφ := smartPathCombCLM ι r
      let K : ℝ := 1 + ‖Lφ‖
      refine ⟨max C 0 * K ^ (m + 1), m, fun w ↦ ?_⟩
      have hw_norm : 1 + ‖Lφ w‖ ≤ K * (1 + ‖w‖) := by
        have := Lφ.le_opNorm w; dsimp [K]; nlinarith [norm_nonneg Lφ, norm_nonneg w]
      have hw_pow : (1 + ‖Lφ w‖) ^ m ≤ K ^ m * (1 + ‖w‖) ^ m :=
        (pow_le_pow_left₀ (by positivity) hw_norm m).trans_eq (mul_pow K (1 + ‖w‖) m)
      refine ⟨?_, ?_⟩
      · rw [← Real.norm_eq_abs]
        calc
          ‖Gi (Lφ w)‖ ≤ ‖fderiv ℝ F (Lφ w)‖ * ‖(Pi.single i 1 : ι → ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ (max C 0 * (1 + ‖Lφ w‖) ^ m) * 1 :=
              mul_le_mul ((hbound _).2.1.trans
                (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
                (norm_pi_single_one_le i) (norm_nonneg _) (by positivity)
          _ ≤ max C 0 * (K ^ m * (1 + ‖w‖) ^ m) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hw_pow (le_max_right C 0)
          _ ≤ max C 0 * K ^ (m + 1) * (1 + ‖w‖) ^ m := by
              rw [pow_succ]
              have hK1 : 1 ≤ K := by dsimp [K]; linarith [norm_nonneg Lφ]
              have hle : max C 0 * K ^ m ≤ max C 0 * (K ^ m * K) :=
                mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hK1)
                  (le_max_right C 0)
              nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + ‖w‖) m]
      · have hHi_fd : fderiv ℝ Hi w = (fderiv ℝ Gi (Lφ w)).comp Lφ :=
          ((hGi_cd.differentiable one_ne_zero (Lφ w)).hasFDerivAt.comp w Lφ.hasFDerivAt).fderiv
        rw [hHi_fd]
        have hGi_norm : ‖fderiv ℝ Gi (Lφ w)‖ ≤ max C 0 * (1 + ‖Lφ w‖) ^ m := by
          rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
          intro v_vec
          rw [hGi_fderiv]
          calc
            ‖fderiv ℝ (fderiv ℝ F) (Lφ w) v_vec (Pi.single i 1)‖
                ≤ ‖fderiv ℝ (fderiv ℝ F) (Lφ w) v_vec‖ * ‖(Pi.single i 1 : ι → ℝ)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖fderiv ℝ (fderiv ℝ F) (Lφ w)‖ * ‖v_vec‖) * 1 :=
                mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (norm_pi_single_one_le i)
                  (norm_nonneg _) (by positivity)
            _ = ‖iteratedFDeriv ℝ 2 F (Lφ w)‖ * ‖v_vec‖ := by
                rw [mul_one, norm_iteratedFDeriv_two_eq]
            _ ≤ (max C 0 * (1 + ‖Lφ w‖) ^ m) * ‖v_vec‖ :=
                mul_le_mul_of_nonneg_right ((hbound _).2.2.trans
                  (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))) (norm_nonneg _)
        calc
          ‖(fderiv ℝ Gi (Lφ w)).comp Lφ‖ ≤ ‖fderiv ℝ Gi (Lφ w)‖ * ‖Lφ‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (max C 0 * (1 + ‖Lφ w‖) ^ m) * K :=
              mul_le_mul hGi_norm (by dsimp [K]; linarith [norm_nonneg Lφ])
                (norm_nonneg Lφ) (by positivity)
          _ ≤ (max C 0 * (K ^ m * (1 + ‖w‖) ^ m)) * K :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hw_pow (le_max_right C 0)) (by positivity)
          _ = max C 0 * K ^ (m + 1) * (1 + ‖w‖) ^ m := by rw [pow_succ]; ring
    have hHi_fd_map : ∀ (ω : Ω) (k : ι ⊕ ι),
        fderiv ℝ Hi (W ω) (Pi.single k 1) =
          fderiv ℝ Gi (gaussianSmartPath u v r ω) (smartPathCombCLM ι r (Pi.single k 1)) := by
      intro ω k
      have hHi_fd : fderiv ℝ Hi (W ω) =
          (fderiv ℝ Gi (smartPathCombCLM ι r (W ω))).comp (smartPathCombCLM ι r) :=
        ((hGi_cd.differentiable one_ne_zero _).hasFDerivAt.comp (W ω)
          (smartPathCombCLM ι r).hasFDerivAt).fderiv
      rw [hHi_fd, ContinuousLinearMap.comp_apply, hW_path]
    have hibp_u : ∫ ω, u ω i * Gi (gaussianSmartPath u v r ω) ∂P =
        ∑ j : ι, (∫ ω, u ω i * u ω j ∂P) *
          (Real.sqrt r * ∫ ω, fderiv ℝ Gi (gaussianSmartPath u v r ω) (Pi.single j 1) ∂P) := by
      have h1 := integral_coord_mul_gaussian_eq_sum_cov hW hW_mean hHi_cd hHi_poly (Sum.inl i)
      have hW_inl : ∀ ω : Ω, W ω (Sum.inl i) * Hi (W ω) = u ω i * Gi (gaussianSmartPath u v r ω) :=
        fun ω ↦ by dsimp only [Hi]; rw [hW_path]; rfl
      simp_rw [hW_inl] at h1
      rw [h1, Fintype.sum_sum_type]
      have hr_zero : ∑ j : ι, (∫ ω, W ω (Sum.inl i) * W ω (Sum.inr j) ∂P) *
          ∫ ω, fderiv ℝ Hi (W ω) (Pi.single (Sum.inr j) 1) ∂P = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          change (∫ ω, u ω i * v ω j ∂P) * _ = 0; rw [huv_orth i j, zero_mul]
      rw [hr_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (∫ ω, u ω i * u ω j ∂P) * _ = _
      congr 1
      simp_rw [hHi_fd_map _ (Sum.inl j), smartPathCombCLM_single_inl, map_smul, smul_eq_mul]
      rw [integral_const_mul]
    have hibp_v : ∫ ω, v ω i * Gi (gaussianSmartPath u v r ω) ∂P =
        ∑ j : ι, (∫ ω, v ω i * v ω j ∂P) *
          (Real.sqrt (1 - r) *
            ∫ ω, fderiv ℝ Gi (gaussianSmartPath u v r ω) (Pi.single j 1) ∂P) := by
      have h1 := integral_coord_mul_gaussian_eq_sum_cov hW hW_mean hHi_cd hHi_poly (Sum.inr i)
      have hW_inr : ∀ ω : Ω, W ω (Sum.inr i) * Hi (W ω) = v ω i * Gi (gaussianSmartPath u v r ω) :=
        fun ω ↦ by dsimp only [Hi]; rw [hW_path]; rfl
      simp_rw [hW_inr] at h1
      rw [h1, Fintype.sum_sum_type]
      have hl_zero : ∑ j : ι, (∫ ω, W ω (Sum.inr i) * W ω (Sum.inl j) ∂P) *
          ∫ ω, fderiv ℝ Hi (W ω) (Pi.single (Sum.inl j) 1) ∂P = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have : (fun ω ↦ W ω (Sum.inr i) * W ω (Sum.inl j)) = fun ω ↦ u ω j * v ω i := by
            ext ω; exact mul_comm _ _
          rw [this, huv_orth j i, zero_mul]
      rw [hl_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (∫ ω, v ω i * v ω j ∂P) * _ = _
      congr 1
      simp_rw [hHi_fd_map _ (Sum.inr j), smartPathCombCLM_single_inr, map_smul, smul_eq_mul]
      rw [integral_const_mul]
    have h_int_uGi : Integrable (fun ω ↦ u ω i * Gi (gaussianSmartPath u v r ω)) P :=
      integrable_proj_mul_fderiv_smartPath huv_gauss hF (fun x ↦ (hbound x).2.1) hr true i
    have h_int_vGi : Integrable (fun ω ↦ v ω i * Gi (gaussianSmartPath u v r ω)) P :=
      integrable_proj_mul_fderiv_smartPath huv_gauss hF (fun x ↦ (hbound x).2.1) hr false i
    have hsymm : ∀ (z : ι → ℝ) (j : ι),
        fderiv ℝ Gi z (Pi.single j 1) =
          fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1)) z (Pi.single i 1) := fun z j ↦ by
      have h1 : HasFDerivAt ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ F)
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp (fderiv ℝ (fderiv ℝ F) z)) z :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp z
          ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
      change fderiv ℝ Gi z (Pi.single j 1) =
        fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ F) z (Pi.single i 1)
      rw [hGi_fderiv, h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      exact ((hF.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq
        (Pi.single i 1) (Pi.single j 1)).symm
    have hsplit : (fun ω ↦ ((2 * Real.sqrt r)⁻¹ * u ω i - (2 * Real.sqrt (1 - r))⁻¹ * v ω i) *
          Gi (gaussianSmartPath u v r ω)) =
        fun ω ↦ (2 * Real.sqrt r)⁻¹ * (u ω i * Gi (gaussianSmartPath u v r ω)) -
          (2 * Real.sqrt (1 - r))⁻¹ * (v ω i * Gi (gaussianSmartPath u v r ω)) := by
      ext ω; ring
    have hsqrt_r_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr.1).ne'
    have hsqrt_1r_ne : Real.sqrt (1 - r) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)).ne'
    change ∫ ω, ((2 * Real.sqrt r)⁻¹ * u ω i - (2 * Real.sqrt (1 - r))⁻¹ * v ω i) *
      Gi (gaussianSmartPath u v r ω) ∂P = _
    rw [hsplit, integral_sub (h_int_uGi.const_mul _) (h_int_vGi.const_mul _),
      integral_const_mul, integral_const_mul, hibp_u, hibp_v, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [hsymm _ j]
    have hc1 : (2 * Real.sqrt r)⁻¹ * Real.sqrt r = 1 / 2 := by field_simp [hsqrt_r_ne]
    have hc2 : (2 * Real.sqrt (1 - r))⁻¹ * Real.sqrt (1 - r) = 1 / 2 := by
      field_simp [hsqrt_1r_ne]
    calc
      (2 * Real.sqrt r)⁻¹ * ((∫ ω, u ω i * u ω j ∂P) *
          (Real.sqrt r * ∫ ω, fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1))
            (gaussianSmartPath u v r ω) (Pi.single i 1) ∂P)) -
        (2 * Real.sqrt (1 - r))⁻¹ * ((∫ ω, v ω i * v ω j ∂P) *
          (Real.sqrt (1 - r) * ∫ ω, fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1))
            (gaussianSmartPath u v r ω) (Pi.single i 1) ∂P))
          = ((2 * Real.sqrt r)⁻¹ * Real.sqrt r) * (∫ ω, u ω i * u ω j ∂P) *
              ∫ ω, fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1))
                (gaussianSmartPath u v r ω) (Pi.single i 1) ∂P -
            ((2 * Real.sqrt (1 - r))⁻¹ * Real.sqrt (1 - r)) * (∫ ω, v ω i * v ω j ∂P) *
              ∫ ω, fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1))
                (gaussianSmartPath u v r ω) (Pi.single i 1) ∂P := by ring
      _ = (1 / 2 : ℝ) * (((∫ ω, u ω i * u ω j ∂P) - (∫ ω, v ω i * v ω j ∂P)) *
            ∫ ω, fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1))
              (gaussianSmartPath u v r ω) (Pi.single i 1) ∂P) := by rw [hc1, hc2]; ring
  have hterm_int : ∀ i : ι, Integrable (fun ω ↦
      ((2 * Real.sqrt r)⁻¹ * u ω i - (2 * Real.sqrt (1 - r))⁻¹ * v ω i) *
        fderiv ℝ F (gaussianSmartPath u v r ω) (Pi.single i 1)) P := fun i ↦ by
    refine hbound_int.mono' (hterm_aem r i) (ae_of_all _ fun ω ↦ ?_)
    have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      have : Nonempty ι := ⟨i⟩; exact_mod_cast Fintype.card_pos (α := ι)
    rw [Real.norm_eq_abs]
    refine (norm_smartPath_term_le (fun x ↦ (hbound x).2.1) ha_pos hb_lt_one hr_mem_ab
      (u ω) (v ω) i).trans ?_
    dsimp only [bound]; rw [mul_assoc (Fintype.card ι : ℝ)]; dsimp only [M_ab]
    exact le_mul_of_one_le_left (by positivity) hcard_ge_one
  have hΦ'_sum : ∫ ω, Φ' r ω ∂P =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        ((∫ ω, u ω i * u ω j ∂P) - (∫ ω, v ω i * v ω j ∂P)) *
          ∫ ω, fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1))
            (gaussianSmartPath u v r ω) (Pi.single i 1) ∂P := by
    dsimp only [Φ']
    rw [integral_finsetSum _ fun i _ ↦ hterm_int i]
    simp_rw [hterm_ibp]; rw [← Finset.mul_sum]
  exact hderiv_int.congr_deriv hΦ'_sum

/-- Derivative form of Talagrand's Gaussian smart-path interpolation formula. -/
theorem deriv_integral_gaussianSmartPath
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {u v : Ω → (ι → ℝ)} (hu : HasGaussianLaw u P) (hv : HasGaussianLaw v P)
    (hu_mean : ∀ i : ι, ∫ ω, u ω i ∂P = 0) (hv_mean : ∀ i : ι, ∫ ω, v ω i ∂P = 0)
    (huv : IndepFun u v P)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_poly : ∃ (C : ℝ) (m : ℕ), ∀ x : ι → ℝ,
      |F x| ≤ C * (1 + ‖x‖) ^ m ∧ ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ m ∧
        ‖iteratedFDeriv ℝ 2 F x‖ ≤ C * (1 + ‖x‖) ^ m)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun s ↦ ∫ ω, F (gaussianSmartPath u v s ω) ∂P) r =
      ∫ ω, gaussianSmartPathOp u v P F (gaussianSmartPath u v r ω) ∂P := by
  have : IsProbabilityMeasure P := hu.isProbabilityMeasure
  obtain ⟨C, m, hbound⟩ := hF_poly
  have huv_gauss : HasGaussianLaw (fun ω ↦ (u ω, v ω)) P := huv.hasGaussianLaw hu hv
  rw [(hasDerivAt_integral_gaussianSmartPath hu hv hu_mean hv_mean huv hF ⟨C, m, hbound⟩ hr).deriv]
  have h2_int : ∀ i j : ι,
      Integrable (fun ω ↦ fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1))
        (gaussianSmartPath u v r ω) (Pi.single i 1)) P := fun i j ↦ by
    have hGj_cd : ContDiff ℝ 1 ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ F) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
        (hF.fderiv_right (m := 1) (by norm_num))
    have hae : AEStronglyMeasurable (fun ω ↦ fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1))
        (gaussianSmartPath u v r ω) (Pi.single i 1)) P :=
      ((((hGj_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
        (smartPath_continuous r)).measurable.comp_aemeasurable
        huv_gauss.aemeasurable).aestronglyMeasurable
    refine ((integrable_one_add_norm_pow_of_hasGaussianLaw huv_gauss m).const_mul
      (max C 0 * (2 : ℝ) ^ m)).mono' hae (ae_of_all _ fun ω ↦ ?_)
    have h1 : HasFDerivAt ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ F)
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp
          (fderiv ℝ (fderiv ℝ F) (gaussianSmartPath u v r ω))) (gaussianSmartPath u v r ω) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp _
        ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).hasFDerivAt
    change ‖fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ F)
      (gaussianSmartPath u v r ω) (Pi.single i 1)‖ ≤ _
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    calc
      ‖fderiv ℝ (fderiv ℝ F) (gaussianSmartPath u v r ω) (Pi.single i 1) (Pi.single j 1)‖
          ≤ ‖fderiv ℝ (fderiv ℝ F) (gaussianSmartPath u v r ω) (Pi.single i 1)‖ *
              ‖(Pi.single j 1 : ι → ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F) (gaussianSmartPath u v r ω)‖ * ‖(Pi.single i 1 : ι → ℝ)‖) * 1 :=
            mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (norm_pi_single_one_le j)
              (norm_nonneg _) (by positivity)
      _ ≤ ‖iteratedFDeriv ℝ 2 F (gaussianSmartPath u v r ω)‖ * 1 * 1 := by
            rw [norm_iteratedFDeriv_two_eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (norm_pi_single_one_le i) (norm_nonneg _)) zero_le_one
      _ ≤ max C 0 * (1 + ‖gaussianSmartPath u v r ω‖) ^ m := by
            rw [mul_one, mul_one]
            exact (hbound _).2.2.trans
              (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      _ ≤ max C 0 * (2 * (1 + ‖(u ω, v ω)‖)) ^ m := by
            have hpow := pow_le_pow_left₀ (by positivity)
              (one_add_norm_smartPath_le_two_mul (u ω) (v ω) hr) m
            exact mul_le_mul_of_nonneg_left hpow (le_max_right C 0)
      _ = max C 0 * (2 : ℝ) ^ m * (1 + ‖(u ω, v ω)‖) ^ m := by rw [mul_pow]; ring
  simp only [gaussianSmartPathOp_apply]
  rw [integral_const_mul]; congr 1
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (h2_int i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (h2_int i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm

/-- Base-case sanity theorem: if `u` and `v` have identical covariance matrices, the smart-path
expectation has zero derivative throughout `(0, 1)`. -/
theorem deriv_integral_gaussianSmartPath_eq_zero_of_cov_eq
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {P : Measure Ω}
    {u v : Ω → (ι → ℝ)} (hu : HasGaussianLaw u P) (hv : HasGaussianLaw v P)
    (hu_mean : ∀ i : ι, ∫ ω, u ω i ∂P = 0) (hv_mean : ∀ i : ι, ∫ ω, v ω i ∂P = 0)
    (huv : IndepFun u v P)
    (hcov : ∀ i j : ι, ∫ ω, u ω i * u ω j ∂P = ∫ ω, v ω i * v ω j ∂P)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_poly : ∃ (C : ℝ) (m : ℕ), ∀ x : ι → ℝ,
      |F x| ≤ C * (1 + ‖x‖) ^ m ∧ ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ m ∧
        ‖iteratedFDeriv ℝ 2 F x‖ ≤ C * (1 + ‖x‖) ^ m)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun s ↦ ∫ ω, F (gaussianSmartPath u v s ω) ∂P) r = 0 := by
  classical
  rw [(hasDerivAt_integral_gaussianSmartPath hu hv hu_mean hv_mean huv hF hF_poly hr).deriv]
  simp [hcov]

/-- Base-case sanity theorem: along the Gaussian smart path, the derivative of the bilinear
coordinate moment `r ↦ 𝔼[Z_r(i₀) Z_r(j₀)]` equals `𝔼[u_{i₀} u_{j₀}] - 𝔼[v_{i₀} v_{j₀}]`. -/
theorem deriv_integral_quadratic_gaussianSmartPath
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Finite ι] {P : Measure Ω}
    {u v : Ω → (ι → ℝ)} (hu : HasGaussianLaw u P) (hv : HasGaussianLaw v P)
    (hu_mean : ∀ i : ι, ∫ ω, u ω i ∂P = 0) (hv_mean : ∀ i : ι, ∫ ω, v ω i ∂P = 0)
    (huv : IndepFun u v P) (i₀ j₀ : ι) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun s ↦ ∫ ω, gaussianSmartPath u v s ω i₀ * gaussianSmartPath u v s ω j₀ ∂P) r =
      (∫ ω, u ω i₀ * u ω j₀ ∂P) - (∫ ω, v ω i₀ * v ω j₀ ∂P) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have : IsProbabilityMeasure P := hu.isProbabilityMeasure
  let F : (ι → ℝ) → ℝ := fun x ↦ x i₀ * x j₀
  have hF : ContDiff ℝ 2 F :=
    ((ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i₀).contDiff).mul
      ((ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j₀).contDiff)
  have hF_fd : ∀ x : ι → ℝ, fderiv ℝ F x =
      x j₀ • ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i₀ +
        x i₀ • ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j₀ := fun x ↦ by
    have hi := (ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i₀).hasFDerivAt (x := x)
    have hj := (ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j₀).hasFDerivAt (x := x)
    have hfd : fderiv ℝ F x = x i₀ • ContinuousLinearMap.proj j₀ +
        x j₀ • ContinuousLinearMap.proj i₀ := (hi.mul hj).fderiv
    rw [hfd]; abel
  have hF_fd2 : ∀ (j : ι) (x : ι → ℝ),
      fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1)) x =
        ((Pi.single j (1 : ℝ) : ι → ℝ) j₀) •
          ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i₀ +
        ((Pi.single j (1 : ℝ) : ι → ℝ) i₀) •
          ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j₀ := fun j x ↦ by
    have heq : (fun y ↦ fderiv ℝ F y (Pi.single j 1)) =
        fun y ↦ (Pi.single j (1 : ℝ) : ι → ℝ) j₀ * y i₀ +
          (Pi.single j (1 : ℝ) : ι → ℝ) i₀ * y j₀ := by
      ext y; simp only [hF_fd y, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]; ring
    rw [heq]
    have hi := (ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i₀).hasFDerivAt (x := x)
    have hj := (ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j₀).hasFDerivAt (x := x)
    exact ((hi.const_mul _).add (hj.const_mul _)).fderiv
  have hF_poly : ∃ (C : ℝ) (m : ℕ), ∀ x : ι → ℝ,
      |F x| ≤ C * (1 + ‖x‖) ^ m ∧ ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ m ∧
        ‖iteratedFDeriv ℝ 2 F x‖ ≤ C * (1 + ‖x‖) ^ m := by
    refine ⟨2, 2, fun x ↦ ?_⟩
    have hi : |x i₀| ≤ 1 + ‖x‖ := by
      have : |x i₀| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i₀
      linarith
    have hj : |x j₀| ≤ 1 + ‖x‖ := by
      have : |x j₀| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j₀
      linarith
    have h1_le : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have h1_le_sq : 1 ≤ (1 + ‖x‖) ^ 2 := one_le_pow₀ h1_le
    have hp_le : ∀ k : ι,
        ‖ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) k‖ ≤ 1 := fun k ↦ by
      rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
      intro v_vec; rw [one_mul]; exact norm_le_pi_norm v_vec k
    refine ⟨?_, ?_, ?_⟩
    · dsimp [F]; rw [abs_mul]; nlinarith [abs_nonneg (x i₀), abs_nonneg (x j₀)]
    · rw [hF_fd]
      calc
        ‖x j₀ • ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i₀ +
            x i₀ • ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j₀‖
            ≤ ‖x j₀ • ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i₀‖ +
                ‖x i₀ • ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j₀‖ :=
              norm_add_le _ _
        _ = |x j₀| * ‖ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i₀‖ +
              |x i₀| * ‖ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j₀‖ := by
              simp [norm_smul, Real.norm_eq_abs]
        _ ≤ |x j₀| * 1 + |x i₀| * 1 := by gcongr; exacts [hp_le i₀, hp_le j₀]
        _ ≤ (1 + ‖x‖) + (1 + ‖x‖) := by linarith
        _ ≤ 2 * (1 + ‖x‖) ^ 2 := by nlinarith
    · rw [norm_iteratedFDeriv_two_eq, ContinuousLinearMap.opNorm_le_iff (by positivity)]
      intro v_vec
      rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
      intro w_vec
      have hfd2_eq : fderiv ℝ (fderiv ℝ F) x v_vec w_vec =
          v_vec j₀ * w_vec i₀ + v_vec i₀ * w_vec j₀ := by
        have h1 : HasFDerivAt ((ContinuousLinearMap.apply ℝ ℝ w_vec) ∘ fderiv ℝ F)
            ((ContinuousLinearMap.apply ℝ ℝ w_vec).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
          (ContinuousLinearMap.apply ℝ ℝ w_vec).hasFDerivAt.comp x
            ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
        have h2 : ((ContinuousLinearMap.apply ℝ ℝ w_vec) ∘ fderiv ℝ F) =
            fun y ↦ w_vec i₀ * y j₀ + w_vec j₀ * y i₀ := by
          ext y; simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, hF_fd y,
            add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
        have h3 : HasFDerivAt (fun y : ι → ℝ ↦ w_vec i₀ * y j₀ + w_vec j₀ * y i₀)
            (w_vec i₀ • ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j₀ +
              w_vec j₀ • ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i₀) x :=
          (((ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j₀).hasFDerivAt.const_mul
            (w_vec i₀)).add
            ((ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i₀).hasFDerivAt.const_mul
              (w_vec j₀)))
        rw [h2] at h1
        have h4 := DFunLike.congr_fun (h1.unique h3) v_vec
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at h4
        linarith
      rw [hfd2_eq, Real.norm_eq_abs]
      have hvi : |v_vec i₀| ≤ ‖v_vec‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v_vec i₀
      have hvj : |v_vec j₀| ≤ ‖v_vec‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v_vec j₀
      have hwi : |w_vec i₀| ≤ ‖w_vec‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w_vec i₀
      have hwj : |w_vec j₀| ≤ ‖w_vec‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w_vec j₀
      have h1 : |v_vec j₀| * |w_vec i₀| ≤ ‖v_vec‖ * ‖w_vec‖ :=
        mul_le_mul hvj hwi (abs_nonneg _) (norm_nonneg _)
      have h2 : |v_vec i₀| * |w_vec j₀| ≤ ‖v_vec‖ * ‖w_vec‖ :=
        mul_le_mul hvi hwj (abs_nonneg _) (norm_nonneg _)
      calc |v_vec j₀ * w_vec i₀ + v_vec i₀ * w_vec j₀|
          ≤ |v_vec j₀| * |w_vec i₀| + |v_vec i₀| * |w_vec j₀| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ 2 * (‖v_vec‖ * ‖w_vec‖) := by linarith
        _ ≤ 2 * (1 + ‖x‖) ^ 2 * ‖v_vec‖ * ‖w_vec‖ := by
          have hvw_nn : 0 ≤ ‖v_vec‖ * ‖w_vec‖ := by positivity
          calc 2 * (‖v_vec‖ * ‖w_vec‖)
              ≤ 2 * (1 + ‖x‖) ^ 2 * (‖v_vec‖ * ‖w_vec‖) := by nlinarith
            _ = 2 * (1 + ‖x‖) ^ 2 * ‖v_vec‖ * ‖w_vec‖ := by ring
  have hmain :=
    (hasDerivAt_integral_gaussianSmartPath hu hv hu_mean hv_mean huv hF hF_poly hr).deriv
  change deriv (fun s ↦ ∫ ω, F (gaussianSmartPath u v s ω) ∂P) r = _
  rw [hmain]
  have h2_eval : ∀ i j : ι,
      (∫ ω, fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1))
        (gaussianSmartPath u v r ω) (Pi.single i 1) ∂P) =
      (Pi.single j (1 : ℝ) : ι → ℝ) j₀ * (Pi.single i (1 : ℝ) : ι → ℝ) i₀ +
        (Pi.single j (1 : ℝ) : ι → ℝ) i₀ * (Pi.single i (1 : ℝ) : ι → ℝ) j₀ := fun i j ↦ by
    simp only [hF_fd2 j, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      integral_const, probReal_univ]; ring
  simp_rw [h2_eval, mul_add, Finset.sum_add_distrib]
  have hs1 : ∑ i : ι, ∑ j : ι, ((∫ ω, u ω i * u ω j ∂P) - (∫ ω, v ω i * v ω j ∂P)) *
      ((Pi.single j (1 : ℝ) : ι → ℝ) j₀ * (Pi.single i (1 : ℝ) : ι → ℝ) i₀) =
      (∫ ω, u ω i₀ * u ω j₀ ∂P) - (∫ ω, v ω i₀ * v ω j₀ ∂P) := by
    simp [Pi.single_apply, Finset.mem_univ]
  have hs2 : ∑ i : ι, ∑ j : ι, ((∫ ω, u ω i * u ω j ∂P) - (∫ ω, v ω i * v ω j ∂P)) *
      ((Pi.single j (1 : ℝ) : ι → ℝ) i₀ * (Pi.single i (1 : ℝ) : ι → ℝ) j₀) =
      (∫ ω, u ω j₀ * u ω i₀ ∂P) - (∫ ω, v ω j₀ * v ω i₀ ∂P) := by
    simp [Pi.single_apply, Finset.mem_univ]
  have hcu : ∫ ω, u ω j₀ * u ω i₀ ∂P = ∫ ω, u ω i₀ * u ω j₀ ∂P := by simp_rw [mul_comm (u _ j₀)]
  have hcv : ∫ ω, v ω j₀ * v ω i₀ ∂P = ∫ ω, v ω i₀ * v ω j₀ ∂P := by simp_rw [mul_comm (v _ j₀)]
  rw [hs1, hs2, hcu, hcv]; ring

/-! ### 4. Higher-Order Iterated Derivative Recursion -/

private lemma contDiff_and_poly_gaussianSmartPathOp
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    (u v : Ω → (ι → ℝ)) (P : Measure Ω) {N : ℕ} {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ (N + 2) F)
    (hF_poly : ∀ k ≤ N + 2, ∃ (C : ℝ) (m : ℕ), ∀ x : ι → ℝ,
      ‖iteratedFDeriv ℝ k F x‖ ≤ C * (1 + ‖x‖) ^ m) :
    ContDiff ℝ N (gaussianSmartPathOp u v P F) ∧
      ∀ k ≤ N, ∃ (C : ℝ) (m : ℕ), ∀ x : ι → ℝ,
        ‖iteratedFDeriv ℝ k (gaussianSmartPathOp u v P F) x‖ ≤ C * (1 + ‖x‖) ^ m := by
  have h1 : ContDiff ℝ (N + 1) (fderiv ℝ F) :=
    hF.fderiv_right (m := N + 1) (by exact_mod_cast le_rfl)
  have h2 : ∀ j : ι,
      ContDiff ℝ (N + 1) ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ F) :=
    fun j ↦ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.of_le le_top).comp h1
  have h3 : ∀ j : ι,
      ContDiff ℝ N (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ F)) :=
    fun j ↦ (h2 j).fderiv_right (m := N) (by exact_mod_cast le_rfl)
  have hG_cd : ∀ i j : ι,
      ContDiff ℝ N (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1)) x (Pi.single i 1)) := by
    intro i j
    change ContDiff ℝ N ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) ∘
      fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ F))
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.of_le le_top).comp (h3 j)
  have hOp_cd : ContDiff ℝ N (gaussianSmartPathOp u v P F) := by
    dsimp only [gaussianSmartPathOp_def]
    exact contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      contDiff_const.mul (hG_cd i j))
  refine ⟨hOp_cd, fun k hk ↦ ?_⟩
  obtain ⟨C, m, hbound⟩ := hF_poly (k + 2) (Nat.add_le_add_right hk 2)
  let c_ij : ι → ι → ℝ := fun i j ↦ (∫ ω, u ω i * u ω j ∂P) - (∫ ω, v ω i * v ω j ∂P)
  let B : ℝ := ∑ i : ι, ∑ j : ι, |c_ij i j|
  refine ⟨(1 / 2 : ℝ) * B * max C 0, m, fun x ↦ ?_⟩
  have hG_bound : ∀ (i j : ι),
      ‖iteratedFDeriv ℝ k
        (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1)) z (Pi.single i 1)) x‖ ≤
        max C 0 * (1 + ‖x‖) ^ m := fun i j ↦ by
    let ev_i : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
    let ev_j : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
    have hcomp1 : iteratedFDeriv ℝ k
        (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1)) z (Pi.single i 1)) x =
        ev_i.compContinuousMultilinearMap
          (iteratedFDeriv ℝ k (fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1))) x) :=
      ev_i.iteratedFDeriv_comp_left (h3 j).contDiffAt (by exact_mod_cast hk)
    have hcomp2 : iteratedFDeriv ℝ (k + 1) (fun y ↦ fderiv ℝ F y (Pi.single j 1)) x =
        ev_j.compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 1) (fderiv ℝ F) x) :=
      ev_j.iteratedFDeriv_comp_left h1.contDiffAt (by exact_mod_cast Nat.add_le_add_right hk 1)
    have happly_le : ∀ w : ι → ℝ, ‖w‖ ≤ 1 →
        ‖(ContinuousLinearMap.apply ℝ ℝ w : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ)‖ ≤ 1 := fun w hw ↦ by
      rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
      intro L; rw [ContinuousLinearMap.apply_apply, one_mul]
      exact (L.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg L) hw)
    calc
      ‖iteratedFDeriv ℝ k
          (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1)) z (Pi.single i 1)) x‖
          ≤ ‖ev_i‖ *
              ‖iteratedFDeriv ℝ k (fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1))) x‖ := by
            rw [hcomp1]; exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) (fun y ↦ fderiv ℝ F y (Pi.single j 1)) x‖ := by
            rw [norm_iteratedFDeriv_fderiv]
            exact mul_le_mul_of_nonneg_right
              (happly_le _ (norm_pi_single_one_le i)) (norm_nonneg _)
      _ ≤ ‖ev_j‖ * ‖iteratedFDeriv ℝ (k + 1) (fderiv ℝ F) x‖ := by
            rw [one_mul, hcomp2]; exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 2) F x‖ := by
            rw [norm_iteratedFDeriv_fderiv]
            exact mul_le_mul_of_nonneg_right
              (happly_le _ (norm_pi_single_one_le j)) (norm_nonneg _)
      _ ≤ max C 0 * (1 + ‖x‖) ^ m := by
            rw [one_mul]
            exact (hbound x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  let g_ij : ι → ι → (ι → ℝ) → ℝ := fun i j z ↦
    c_ij i j • fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1)) z (Pi.single i 1)
  have hkN : (k : WithTop ℕ∞) ≤ (N : WithTop ℕ∞) := by exact_mod_cast hk
  have hsum2_cd : ∀ i j : ι, ContDiff ℝ k (g_ij i j) :=
    fun i j ↦ ((hG_cd i j).of_le hkN).const_smul (c_ij i j)
  have hsum1_cd : ∀ i : ι, ContDiff ℝ k (fun z ↦ ∑ j : ι, g_ij i j z) :=
    fun i ↦ ContDiff.sum fun j _ ↦ hsum2_cd i j
  have hsum_cd : ContDiff ℝ k (fun z ↦ ∑ i : ι, ∑ j : ι, g_ij i j z) :=
    ContDiff.sum fun i _ ↦ hsum1_cd i
  have hsum_eq : (fun z ↦ ∑ i : ι, ∑ j : ι, g_ij i j z) =
      ∑ i : ι, fun z ↦ ∑ j : ι, g_ij i j z := by ext z; simp
  have hop_eq : gaussianSmartPathOp u v P F =
      (1 / 2 : ℝ) • ∑ i : ι, fun z ↦ ∑ j : ι, g_ij i j z := by
    ext z; simp [gaussianSmartPathOp_apply, g_ij, c_ij, smul_eq_mul]
  rw [hop_eq, iteratedFDeriv_const_smul_apply (hsum_eq ▸ hsum_cd.contDiffAt),
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    iteratedFDeriv_sum_apply fun i _ ↦ (hsum1_cd i).contDiffAt]
  calc
    (1 / 2 : ℝ) * ‖∑ i : ι, iteratedFDeriv ℝ k (fun z ↦ ∑ j : ι, g_ij i j z) x‖
        ≤ (1 / 2 : ℝ) * ∑ i : ι, ‖iteratedFDeriv ℝ k (fun z ↦ ∑ j : ι, g_ij i j z) x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, |c_ij i j| * (max C 0 * (1 + ‖x‖) ^ m) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
          have hi_eq : (fun z ↦ ∑ j : ι, g_ij i j z) = ∑ j : ι, g_ij i j := by ext z; simp
          rw [hi_eq, iteratedFDeriv_sum_apply fun j _ ↦ (hsum2_cd i j).contDiffAt]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          dsimp only [g_ij]
          change ‖iteratedFDeriv ℝ k (c_ij i j • fun z ↦
            (fderiv ℝ (fun y ↦ (fderiv ℝ F y) (Pi.single j 1)) z) (Pi.single i 1)) x‖ ≤ _
          rw [iteratedFDeriv_const_smul_apply ((hG_cd i j).of_le hkN).contDiffAt,
            norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hG_bound i j) (abs_nonneg _)
    _ = (1 / 2 : ℝ) * B * max C 0 * (1 + ‖x‖) ^ m := by dsimp [B]; simp_rw [← Finset.sum_mul]; ring

/-- **Higher-Order Iterated Smart-Path Derivative**: for `F ∈ C^{2n}(ℝ^ι)` with polynomial growth
for all derivatives up to order `2n`, the `n`-th derivative of `r ↦ 𝔼[F(Z_r)]` on `(0, 1)` equals
`𝔼[(L_{u,v}^n F)(Z_r)]`. -/
theorem iteratedDeriv_integral_gaussianSmartPath
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {u v : Ω → (ι → ℝ)} (hu : HasGaussianLaw u P) (hv : HasGaussianLaw v P)
    (hu_mean : ∀ i : ι, ∫ ω, u ω i ∂P = 0) (hv_mean : ∀ i : ι, ∫ ω, v ω i ∂P = 0)
    (huv : IndepFun u v P) (n : ℕ) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ (2 * n) F)
    (hF_poly : ∀ k ≤ 2 * n, ∃ (C : ℝ) (m : ℕ), ∀ x : ι → ℝ,
      ‖iteratedFDeriv ℝ k F x‖ ≤ C * (1 + ‖x‖) ^ m)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv n (fun s ↦ ∫ ω, F (gaussianSmartPath u v s ω) ∂P) r =
      ∫ ω, ((gaussianSmartPathOp u v P)^[n] F) (gaussianSmartPath u v r ω) ∂P := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    have hF' : ContDiff ℝ (2 * n + 2) F :=
      (show (2 * ((n : WithTop ℕ∞) + 1)) = 2 * n + 2 by ring) ▸ hF
    have hF'_poly : ∀ k ≤ 2 * n + 2, ∃ (C : ℝ) (m : ℕ), ∀ x : ι → ℝ,
        ‖iteratedFDeriv ℝ k F x‖ ≤ C * (1 + ‖x‖) ^ m := fun k hk ↦ hF_poly k (by omega)
    obtain ⟨hOp_cd, hOp_poly⟩ := contDiff_and_poly_gaussianSmartPathOp u v P hF' hF'_poly
    have hF_c2_poly : ∃ (C : ℝ) (m : ℕ), ∀ x : ι → ℝ,
        |F x| ≤ C * (1 + ‖x‖) ^ m ∧ ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ m ∧
          ‖iteratedFDeriv ℝ 2 F x‖ ≤ C * (1 + ‖x‖) ^ m := by
      obtain ⟨C₀, m₀, h0⟩ := hF'_poly 0 (by omega)
      obtain ⟨C₁, m₁, h1⟩ := hF'_poly 1 (by omega)
      obtain ⟨C₂, m₂, h2⟩ := hF'_poly 2 (by omega)
      refine ⟨max (max C₀ C₁) (max C₂ 0), max (max m₀ m₁) m₂, fun x ↦ ?_⟩
      have hC_nn : 0 ≤ max (max C₀ C₁) (max C₂ 0) := le_trans (le_max_right C₂ 0) (le_max_right _ _)
      have h1_le : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
      refine ⟨?_, ?_, ?_⟩
      · simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (h0 x).trans (mul_le_mul
          (le_trans (le_max_left C₀ C₁) (le_max_left _ _))
          (pow_le_pow_right₀ h1_le (le_trans (le_max_left m₀ m₁) (le_max_left _ _)))
          (by positivity) hC_nn)
      · simpa [norm_iteratedFDeriv_one] using (h1 x).trans (mul_le_mul
          (le_trans (le_max_right C₀ C₁) (le_max_left _ _))
          (pow_le_pow_right₀ h1_le (le_trans (le_max_right m₀ m₁) (le_max_left _ _)))
          (by positivity) hC_nn)
      · exact (h2 x).trans (mul_le_mul (le_trans (le_max_left C₂ 0) (le_max_right _ _))
          (pow_le_pow_right₀ h1_le (le_max_right _ _)) (by positivity) hC_nn)
    have hev : deriv (fun s ↦ ∫ ω, F (gaussianSmartPath u v s ω) ∂P) =ᶠ[𝓝 r]
        fun s ↦ ∫ ω, gaussianSmartPathOp u v P F (gaussianSmartPath u v s ω) ∂P := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact deriv_integral_gaussianSmartPath hu hv hu_mean hv_mean huv
        (hF'.of_le (by norm_cast; omega)) hF_c2_poly hs
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, ih hOp_cd hOp_poly,
      show n + 1 = n.succ from rfl, Function.iterate_succ_apply]

/-- One-step recursion for higher-order derivatives along Talagrand's Gaussian smart path. -/
theorem iteratedDeriv_succ_integral_gaussianSmartPath
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {u v : Ω → (ι → ℝ)} (hu : HasGaussianLaw u P) (hv : HasGaussianLaw v P)
    (hu_mean : ∀ i : ι, ∫ ω, u ω i ∂P = 0) (hv_mean : ∀ i : ι, ∫ ω, v ω i ∂P = 0)
    (huv : IndepFun u v P) (n : ℕ) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ (2 * (n + 1)) F)
    (hF_poly : ∀ k ≤ 2 * (n + 1), ∃ (C : ℝ) (m : ℕ), ∀ x : ι → ℝ,
      ‖iteratedFDeriv ℝ k F x‖ ≤ C * (1 + ‖x‖) ^ m)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv (n + 1) (fun s ↦ ∫ ω, F (gaussianSmartPath u v s ω) ∂P) r =
      iteratedDeriv n (fun s ↦
        ∫ ω, gaussianSmartPathOp u v P F (gaussianSmartPath u v s ω) ∂P) r := by
  have hop := contDiff_and_poly_gaussianSmartPathOp u v P
    ((show (2 * ((n : WithTop ℕ∞) + 1)) = 2 * n + 2 by ring) ▸ hF)
    fun k hk ↦ hF_poly k (by omega)
  rw [iteratedDeriv_integral_gaussianSmartPath hu hv hu_mean hv_mean huv (n + 1) hF hF_poly hr,
    iteratedDeriv_integral_gaussianSmartPath hu hv hu_mean hv_mean huv n hop.1 hop.2 hr,
    show n + 1 = n.succ from rfl, Function.iterate_succ_apply]

end SmartPath

end ProbabilityTheory
