/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Multivariate Independent Weibull Distributions

This module defines the `d`-dimensional multivariate independent Weibull distribution on
`Fin d → ℝ` as the product measure `Measure.pi (fun j ↦ weibullMeasure (k j) (lam j))`, develops
its Lebesgue density, coordinate real-power moments, canonical exponential family representation,
log-partition derivatives, and minimal sufficient-statistic affine independence, and provides a
concrete three-dimensional non-degenerate witness.

## Main declarations

* `ProbabilityTheory.multivariateWeibullPDFReal`,
  `ProbabilityTheory.multivariateWeibullPDF`,
  `ProbabilityTheory.multivariateWeibullMeasure`: product density and product measure on
  `Fin d → ℝ`, with `multivariateWeibullPDFReal_def`, `multivariateWeibullPDFReal_apply`,
  `multivariateWeibullPDFReal_of_pos`, `multivariateWeibullPDFReal_nonneg`,
  `measurable_multivariateWeibullPDFReal`, `multivariateWeibullPDF_def`,
  `multivariateWeibullPDF_eq_ofReal`, `multivariateWeibullMeasure_def`,
  `isProbabilityMeasure_multivariateWeibullMeasure`, `ae_pos_multivariateWeibullMeasure`, and
  `multivariateWeibullMeasure_eq_withDensity`.
* `ProbabilityTheory.integrable_coord_rpow_multivariateWeibullMeasure_iff`,
  `ProbabilityTheory.integral_coord_rpow_multivariateWeibullMeasure`,
  `ProbabilityTheory.integral_coord_id_multivariateWeibullMeasure`,
  `ProbabilityTheory.integral_coord_rpow_shape_multivariateWeibullMeasure`: exact real-power
  integrability threshold `-k j < q`, closed-form coordinate moments, coordinate means, and
  shape-power moments.
* `ProbabilityTheory.weibullBaseA`, `ProbabilityTheory.weibullSuffStat`,
  `ProbabilityTheory.weibullNaturalParam`, `ProbabilityTheory.weibullLogPartition`,
  `ProbabilityTheory.multivariateWeibullPDFReal_eq_expForm`,
  `ProbabilityTheory.integral_weibullBaseA_mul_exp_eq`,
  `ProbabilityTheory.partialDeriv_weibullLogPartition`,
  `ProbabilityTheory.weibullSuffStat_affine_indep`: canonical exponential family factorization,
  global Laplace normalization on `(-∞, 0)^d`, partial derivatives of the log-partition function,
  and affine independence (minimality) of the sufficient statistics.
* `ProbabilityTheory.witness_fin_three_isProbabilityMeasure`,
  `ProbabilityTheory.witness_fin_three_moments`,
  `ProbabilityTheory.witness_fin_three_expForm`,
  `ProbabilityTheory.witness_fin_three_suffStat_affine_indep`,
  `ProbabilityTheory.not_weibullSuffStat_affine_indep_of_zero_shape`: concrete `d = 3`
  non-degenerate witness and shape-positivity sharpness counterexample.

## References

* Djemel Ziou, Issam Fakir, *Deriving Lehmer and H\"older means as maximum weighted likelihood
  estimates for the multivariate exponential family*, arXiv:2405.00964 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

open TauCeti.Probability

/-! ### Density and product measure -/

/-- The real-valued multivariate independent Weibull density on `Fin d → ℝ` with coordinate shapes
`k` and coordinate scales `lam`. -/
def multivariateWeibullPDFReal {d : ℕ} (k lam x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, weibullPDFReal (k j) (lam j) (x j)

/-- Definitional unfolding of `multivariateWeibullPDFReal` as a function of `x`. -/
theorem multivariateWeibullPDFReal_def {d : ℕ} (k lam : Fin d → ℝ) :
    multivariateWeibullPDFReal k lam =
      fun x ↦ ∏ j : Fin d, weibullPDFReal (k j) (lam j) (x j) :=
  rfl

/-- Pointwise evaluation of `multivariateWeibullPDFReal`. -/
@[simp, grind =]
theorem multivariateWeibullPDFReal_apply {d : ℕ} (k lam x : Fin d → ℝ) :
    multivariateWeibullPDFReal k lam x =
      ∏ j : Fin d, weibullPDFReal (k j) (lam j) (x j) :=
  rfl

/-- On the positive orthant `(0, ∞)^d` with positive shapes and scales, `multivariateWeibullPDFReal`
equals the product of the closed-form univariate Weibull densities. -/
theorem multivariateWeibullPDFReal_of_pos {d : ℕ} {k lam x : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) (hx : ∀ j, 0 < x j) :
    multivariateWeibullPDFReal k lam x =
      ∏ j : Fin d, (k j / lam j) * (x j / lam j) ^ (k j - 1) *
        Real.exp (-(x j / lam j) ^ k j) := by
  simp [hk, hlam, hx]

/-- The real-valued multivariate independent Weibull density is everywhere nonnegative. -/
theorem multivariateWeibullPDFReal_nonneg {d : ℕ} (k lam x : Fin d → ℝ) :
    0 ≤ multivariateWeibullPDFReal k lam x :=
  Finset.prod_nonneg fun j _ ↦ weibullPDFReal_nonneg (k j) (lam j) (x j)

/-- The real-valued multivariate independent Weibull density is Borel measurable. -/
@[fun_prop]
theorem measurable_multivariateWeibullPDFReal {d : ℕ} (k lam : Fin d → ℝ) :
    Measurable (multivariateWeibullPDFReal k lam) := by
  rw [multivariateWeibullPDFReal_def]
  exact Finset.measurable_prod Finset.univ fun j _ ↦ by fun_prop

/-- The `ℝ≥0∞`-valued multivariate independent Weibull density on `Fin d → ℝ`. -/
def multivariateWeibullPDF {d : ℕ} (k lam x : Fin d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (multivariateWeibullPDFReal k lam x)

/-- Definitional unfolding of `multivariateWeibullPDF` as a function of `x`. -/
theorem multivariateWeibullPDF_def {d : ℕ} (k lam : Fin d → ℝ) :
    multivariateWeibullPDF k lam =
      fun x ↦ ENNReal.ofReal (multivariateWeibullPDFReal k lam x) :=
  rfl

/-- The `ℝ≥0∞`-valued multivariate Weibull density is the `ENNReal.ofReal` lift of
`multivariateWeibullPDFReal`. -/
@[simp, grind =]
theorem multivariateWeibullPDF_eq_ofReal {d : ℕ} (k lam x : Fin d → ℝ) :
    multivariateWeibullPDF k lam x = ENNReal.ofReal (multivariateWeibullPDFReal k lam x) :=
  rfl

/-- The `ℝ≥0∞`-valued multivariate Weibull density factors as the product of the coordinate
`weibullPDF` factors. -/
theorem multivariateWeibullPDF_eq_prod {d : ℕ} (k lam x : Fin d → ℝ) :
    multivariateWeibullPDF k lam x = ∏ j : Fin d, weibullPDF (k j) (lam j) (x j) := by
  simp only [multivariateWeibullPDF_eq_ofReal, multivariateWeibullPDFReal_apply,
    weibullPDF_eq_ofReal]
  exact ENNReal.ofReal_prod_of_nonneg fun j _ ↦ weibullPDFReal_nonneg (k j) (lam j) (x j)

/-- The `ℝ≥0∞`-valued multivariate independent Weibull density is Borel measurable. -/
@[fun_prop]
theorem measurable_multivariateWeibullPDF {d : ℕ} (k lam : Fin d → ℝ) :
    Measurable (multivariateWeibullPDF k lam) :=
  (measurable_multivariateWeibullPDFReal k lam).ennreal_ofReal

/-- Coercing `multivariateWeibullPDF` back to `ℝ` via `ENNReal.toReal` recovers
`multivariateWeibullPDFReal`. -/
theorem toReal_multivariateWeibullPDF {d : ℕ} (k lam x : Fin d → ℝ) :
    (multivariateWeibullPDF k lam x).toReal = multivariateWeibullPDFReal k lam x :=
  ENNReal.toReal_ofReal (multivariateWeibullPDFReal_nonneg k lam x)

/-- The multivariate independent Weibull measure on `Fin d → ℝ` with coordinate shapes `k` and
scales `lam`, defined as the finite product of univariate `weibullMeasure` laws. -/
def multivariateWeibullMeasure {d : ℕ} (k lam : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun j ↦ weibullMeasure (k j) (lam j))

/-- Definitional unfolding of `multivariateWeibullMeasure`. -/
theorem multivariateWeibullMeasure_def {d : ℕ} (k lam : Fin d → ℝ) :
    multivariateWeibullMeasure k lam = Measure.pi (fun j ↦ weibullMeasure (k j) (lam j)) :=
  rfl

/-- Every multivariate independent Weibull measure is a finite measure. -/
instance isFiniteMeasure_multivariateWeibullMeasure {d : ℕ} (k lam : Fin d → ℝ) :
    IsFiniteMeasure (multivariateWeibullMeasure k lam) := by
  rw [multivariateWeibullMeasure_def]
  infer_instance

/-- When all coordinate shapes and scales are strictly positive, `multivariateWeibullMeasure k lam`
is a probability measure. -/
theorem isProbabilityMeasure_multivariateWeibullMeasure {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) :
    IsProbabilityMeasure (multivariateWeibullMeasure k lam) := by
  have : ∀ j, IsProbabilityMeasure (weibullMeasure (k j) (lam j)) :=
    fun j ↦ isProbabilityMeasure_weibullMeasure (hk j) (hlam j)
  rw [multivariateWeibullMeasure_def]
  infer_instance

/-- Every coordinate is almost surely strictly positive under `multivariateWeibullMeasure k lam`. -/
theorem ae_pos_multivariateWeibullMeasure {d : ℕ} (k lam : Fin d → ℝ) :
    ∀ᵐ x ∂multivariateWeibullMeasure k lam, ∀ j, 0 < x j := by
  rw [multivariateWeibullMeasure_def, eventually_all]
  intro j
  exact (Measure.tendsto_eval_ae_ae (μ := fun i ↦ weibullMeasure (k i) (lam i))).eventually
    (ae_pos_weibullMeasure (k j) (lam j))

/-- The multivariate independent Weibull measure equals Lebesgue measure on `Fin d → ℝ` weighted
by `multivariateWeibullPDF k lam`. -/
theorem multivariateWeibullMeasure_eq_withDensity {d : ℕ} (k lam : Fin d → ℝ) :
    multivariateWeibullMeasure k lam =
      volume.withDensity (multivariateWeibullPDF k lam) := by
  have hsf : ∀ j : Fin d,
      SigmaFinite ((volume : Measure ℝ).withDensity (weibullPDF (k j) (lam j))) :=
    fun j ↦ by simpa only [← weibullMeasure_def] using
      (inferInstance : IsFiniteMeasure (weibullMeasure (k j) (lam j))).toSigmaFinite
  have hpi := TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure ℝ))
    (fun j ↦ measurable_weibullPDF (k j) (lam j))
  rw [multivariateWeibullMeasure_def]
  simp_rw [weibullMeasure_def]
  rw [hpi, ← MeasureTheory.volume_pi]
  congr 1
  ext x
  exact (multivariateWeibullPDF_eq_prod k lam x).symm

/-- For positive shapes and scales, `multivariateWeibullPDFReal k lam` integrates to `1` over
`Fin d → ℝ`. -/
theorem integral_multivariateWeibullPDFReal {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) :
    ∫ x : Fin d → ℝ, multivariateWeibullPDFReal k lam x = 1 := by
  simp_rw [multivariateWeibullPDFReal_apply]
  rw [integral_fin_nat_prod_volume_eq_prod]
  exact Finset.prod_eq_one fun j _ ↦ integral_weibullPDFReal (hk j) (hlam j)

section DensityInterface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability transfer between `multivariateWeibullMeasure k lam` and Lebesgue measure weighted
by `multivariateWeibullPDFReal k lam`. -/
theorem integrable_multivariateWeibullMeasure_iff {d : ℕ} (k lam : Fin d → ℝ)
    {g : (Fin d → ℝ) → E} :
    Integrable g (multivariateWeibullMeasure k lam) ↔
      Integrable (fun x ↦ multivariateWeibullPDFReal k lam x • g x) := by
  rw [multivariateWeibullMeasure_eq_withDensity,
    funext (multivariateWeibullPDF_eq_ofReal k lam)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_multivariateWeibullPDFReal k lam).aemeasurable
    (ae_of_all _ (multivariateWeibullPDFReal_nonneg k lam))

/-- Integral transfer between `multivariateWeibullMeasure k lam` and Lebesgue measure weighted
by `multivariateWeibullPDFReal k lam`. -/
theorem integral_multivariateWeibullMeasure_eq {d : ℕ} (k lam : Fin d → ℝ)
    (g : (Fin d → ℝ) → E) :
    ∫ x, g x ∂multivariateWeibullMeasure k lam =
      ∫ x, multivariateWeibullPDFReal k lam x • g x := by
  rw [multivariateWeibullMeasure_eq_withDensity,
    funext (multivariateWeibullPDF_eq_ofReal k lam)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_multivariateWeibullPDFReal k lam).aemeasurable
    (ae_of_all _ (multivariateWeibullPDFReal_nonneg k lam)) g

end DensityInterface

/-- A random vector with law `multivariateWeibullMeasure k lam` admits a Lebesgue density. -/
theorem hasPDF_of_hasLaw_multivariateWeibullMeasure {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Fin d → ℝ} {k lam : Fin d → ℝ}
    (hX : HasLaw X (multivariateWeibullMeasure k lam) P) :
    HasPDF X P volume := by
  rw [multivariateWeibullMeasure_eq_withDensity] at hX
  exact hX.hasPDF (measurable_multivariateWeibullPDF k lam).aemeasurable

/-- The Lebesgue density of a random vector with law `multivariateWeibullMeasure k lam` equals
`multivariateWeibullPDF k lam` almost everywhere. -/
theorem pdf_eq_multivariateWeibullPDF_of_hasLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Fin d → ℝ} {k lam : Fin d → ℝ}
    (hX : HasLaw X (multivariateWeibullMeasure k lam) P) :
    pdf X P volume =ᵐ[volume] multivariateWeibullPDF k lam := by
  rw [multivariateWeibullMeasure_eq_withDensity] at hX
  exact hX.pdf_eq (measurable_multivariateWeibullPDF k lam).aemeasurable

/-- The Radon–Nikodym derivative of `multivariateWeibullMeasure k lam` with respect to Lebesgue
measure equals `multivariateWeibullPDF k lam` almost everywhere. -/
theorem rnDeriv_multivariateWeibullMeasure {d : ℕ} (k lam : Fin d → ℝ) :
    (multivariateWeibullMeasure k lam).rnDeriv volume =ᵐ[volume]
      multivariateWeibullPDF k lam := by
  rw [multivariateWeibullMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity volume (measurable_multivariateWeibullPDF k lam)

/-! ### Coordinate real-power moments -/

/-- Each coordinate evaluation `x ↦ x j` is measure-preserving from
`multivariateWeibullMeasure k lam` to `weibullMeasure (k j) (lam j)` when all shapes and scales
are positive. -/
theorem measurePreserving_eval_multivariateWeibullMeasure {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) (j : Fin d) :
    MeasurePreserving (Function.eval j) (multivariateWeibullMeasure k lam)
      (weibullMeasure (k j) (lam j)) := by
  have : ∀ i, IsProbabilityMeasure (weibullMeasure (k i) (lam i)) :=
    fun i ↦ isProbabilityMeasure_weibullMeasure (hk i) (hlam i)
  exact measurePreserving_eval (fun i ↦ weibullMeasure (k i) (lam i)) j

/-- A coordinate real power `x ↦ x j ^ q` is integrable under `multivariateWeibullMeasure k lam`
if and only if `-k j < q`. -/
@[simp]
theorem integrable_coord_rpow_multivariateWeibullMeasure_iff {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) (j : Fin d) (q : ℝ) :
    Integrable (fun x : Fin d → ℝ ↦ x j ^ q) (multivariateWeibullMeasure k lam) ↔
      -k j < q := by
  have hp := measurePreserving_eval_multivariateWeibullMeasure hk hlam j
  have hcomp : (fun x : Fin d → ℝ ↦ x j ^ q) = (fun y : ℝ ↦ y ^ q) ∘ Function.eval j := rfl
  rw [hcomp, ← integrable_map_measure (by fun_prop) hp.aemeasurable, hp.map_eq,
    integrable_rpow_weibullMeasure_iff (hk j) (hlam j) q]

/-- The `q`th real-power moment of coordinate `j` under `multivariateWeibullMeasure k lam` equals
`lam j ^ q * Real.Gamma (1 + q / k j)` whenever `-k j < q`. -/
theorem integral_coord_rpow_multivariateWeibullMeasure {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) {j : Fin d} {q : ℝ} (hq : -k j < q) :
    ∫ x : Fin d → ℝ, x j ^ q ∂multivariateWeibullMeasure k lam =
      lam j ^ q * Real.Gamma (1 + q / k j) := by
  have hp := measurePreserving_eval_multivariateWeibullMeasure hk hlam j
  rw [← integral_rpow_weibullMeasure (hk j) (hlam j) hq, ← hp.map_eq,
    integral_map hp.aemeasurable (by fun_prop)]

/-- The `j`th coordinate mean under `multivariateWeibullMeasure k lam`. -/
@[simp]
theorem integral_coord_id_multivariateWeibullMeasure {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) (j : Fin d) :
    ∫ x : Fin d → ℝ, x j ∂multivariateWeibullMeasure k lam =
      lam j * Real.Gamma (1 + 1 / k j) := by
  have hq : -k j < (1 : ℝ) := by linarith [hk j]
  simpa only [Real.rpow_one] using integral_coord_rpow_multivariateWeibullMeasure hk hlam hq

/-- The `k j`th shape-power moment of coordinate `j` under `multivariateWeibullMeasure k lam`
equals `lam j ^ k j`. -/
theorem integral_coord_rpow_shape_multivariateWeibullMeasure {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) (j : Fin d) :
    ∫ x : Fin d → ℝ, x j ^ k j ∂multivariateWeibullMeasure k lam = lam j ^ k j := by
  have hq : -k j < k j := by linarith [hk j]
  rw [integral_coord_rpow_multivariateWeibullMeasure hk hlam hq, div_self (hk j).ne',
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one]

/-! ### Exponential family representation and minimality -/

/-- The base carrier function `a_k(x) = ∏ j, x j ^ (k j - 1)` on `(0, ∞)^d` (and `0` outside)
for the fixed-shape multivariate independent Weibull exponential family. -/
def weibullBaseA {d : ℕ} (k x : Fin d → ℝ) : ℝ :=
  if ∀ j, 0 < x j then ∏ j : Fin d, x j ^ (k j - 1) else 0

/-- Definitional unfolding of `weibullBaseA` as a function of `x`. -/
theorem weibullBaseA_def {d : ℕ} (k : Fin d → ℝ) :
    weibullBaseA k = fun x ↦ if ∀ j, 0 < x j then ∏ j : Fin d, x j ^ (k j - 1) else 0 :=
  rfl

/-- Pointwise evaluation of `weibullBaseA`. -/
@[simp, grind =]
theorem weibullBaseA_apply {d : ℕ} (k x : Fin d → ℝ) :
    weibullBaseA k x = if ∀ j, 0 < x j then ∏ j : Fin d, x j ^ (k j - 1) else 0 :=
  rfl

/-- On the positive orthant `(0, ∞)^d`, `weibullBaseA k x` equals `∏ j, x j ^ (k j - 1)`. -/
theorem weibullBaseA_of_pos {d : ℕ} {k x : Fin d → ℝ} (hx : ∀ j, 0 < x j) :
    weibullBaseA k x = ∏ j : Fin d, x j ^ (k j - 1) := by
  simp [hx]

/-- The exponential family base carrier `weibullBaseA k x` is everywhere nonnegative. -/
theorem weibullBaseA_nonneg {d : ℕ} (k x : Fin d → ℝ) : 0 ≤ weibullBaseA k x := by
  rw [weibullBaseA_apply]
  split_ifs with hx
  · exact Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hx j).le _
  · exact le_rfl

/-- The exponential family base carrier `weibullBaseA k` is Borel measurable. -/
@[fun_prop]
theorem measurable_weibullBaseA {d : ℕ} (k : Fin d → ℝ) : Measurable (weibullBaseA k) := by
  rw [weibullBaseA_def]
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- The canonical sufficient statistic map `T_k(x)_j = x j ^ k j` for the fixed-shape
multivariate independent Weibull exponential family. -/
def weibullSuffStat {d : ℕ} (k x : Fin d → ℝ) (j : Fin d) : ℝ :=
  x j ^ k j

/-- Definitional unfolding of `weibullSuffStat` as a function of `x`. -/
theorem weibullSuffStat_def {d : ℕ} (k : Fin d → ℝ) :
    weibullSuffStat k = fun x j ↦ x j ^ k j :=
  rfl

/-- Pointwise evaluation of `weibullSuffStat`. -/
@[simp, grind =]
theorem weibullSuffStat_apply {d : ℕ} (k x : Fin d → ℝ) (j : Fin d) :
    weibullSuffStat k x j = x j ^ k j :=
  rfl

/-- The sufficient statistic map `weibullSuffStat k : (Fin d → ℝ) → (Fin d → ℝ)` is Borel
measurable. -/
@[fun_prop]
theorem measurable_weibullSuffStat {d : ℕ} (k : Fin d → ℝ) :
    Measurable (weibullSuffStat k) := by
  rw [weibullSuffStat_def]
  fun_prop

/-- Each coordinate of the sufficient statistic map `x ↦ weibullSuffStat k x j` is Borel
measurable. -/
@[fun_prop]
theorem measurable_weibullSuffStat_coord {d : ℕ} (k : Fin d → ℝ) (j : Fin d) :
    Measurable (fun x ↦ weibullSuffStat k x j) :=
  (measurable_pi_apply j).comp (measurable_weibullSuffStat k)

/-- The canonical natural parameter vector `η(k, lam)_j = -lam j ^ (-k j)` for the fixed-shape
multivariate independent Weibull exponential family. -/
def weibullNaturalParam {d : ℕ} (k lam : Fin d → ℝ) (j : Fin d) : ℝ :=
  -(lam j) ^ (-(k j))

/-- Definitional unfolding of `weibullNaturalParam`. -/
theorem weibullNaturalParam_def {d : ℕ} (k lam : Fin d → ℝ) :
    weibullNaturalParam k lam = fun j ↦ -(lam j) ^ (-(k j)) :=
  rfl

/-- Pointwise evaluation of `weibullNaturalParam`. -/
@[simp, grind =]
theorem weibullNaturalParam_apply {d : ℕ} (k lam : Fin d → ℝ) (j : Fin d) :
    weibullNaturalParam k lam j = -(lam j) ^ (-(k j)) :=
  rfl

/-- For strictly positive scale parameters, every coordinate of `weibullNaturalParam k lam` is
strictly negative. -/
theorem weibullNaturalParam_neg {d : ℕ} (k : Fin d → ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ j, 0 < lam j) (j : Fin d) :
    weibullNaturalParam k lam j < 0 := by
  rw [weibullNaturalParam_apply, neg_lt_zero]
  exact Real.rpow_pos_of_pos (hlam j) _

/-- The log-partition function `A_k(η) = ∑ j, (-Real.log (k j) - Real.log (-η j))` on the
negative orthant `(-∞, 0)^d`. -/
def weibullLogPartition {d : ℕ} (k η : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (-Real.log (k j) - Real.log (-η j))

/-- Definitional unfolding of `weibullLogPartition` as a function of `η`. -/
theorem weibullLogPartition_def {d : ℕ} (k : Fin d → ℝ) :
    weibullLogPartition k = fun η ↦ ∑ j : Fin d, (-Real.log (k j) - Real.log (-η j)) :=
  rfl

/-- Pointwise evaluation of `weibullLogPartition`. -/
@[simp, grind =]
theorem weibullLogPartition_apply {d : ℕ} (k η : Fin d → ℝ) :
    weibullLogPartition k η = ∑ j : Fin d, (-Real.log (k j) - Real.log (-η j)) :=
  rfl

/-- **Canonical exponential family density identity.** On `(0, ∞)^d`, for positive shape and scale
vectors `k` and `lam`, the multivariate independent Weibull density factors as
`weibullBaseA k x * exp (∑ j, η_j * T_j(x) - A_k(η))` with `η = weibullNaturalParam k lam`. -/
theorem multivariateWeibullPDFReal_eq_expForm {d : ℕ} {k lam x : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) (hx : ∀ j, 0 < x j) :
    multivariateWeibullPDFReal k lam x =
      weibullBaseA k x * Real.exp
        (∑ j : Fin d, weibullNaturalParam k lam j * weibullSuffStat k x j -
          weibullLogPartition k (weibullNaturalParam k lam)) := by
  rw [multivariateWeibullPDFReal_of_pos hk hlam hx, weibullBaseA_of_pos hx,
    weibullLogPartition_apply, ← Finset.sum_sub_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hkj : 0 < k j := hk j
  have hlj : 0 < lam j := hlam j
  have hxj : 0 < x j := hx j
  simp only [weibullNaturalParam_apply, weibullSuffStat_apply, neg_neg]
  rw [Real.log_rpow hlj (-k j)]
  have hexp_arg :
      -(lam j ^ (-k j)) * x j ^ k j - (-Real.log (k j) - -k j * Real.log (lam j)) =
        -(x j / lam j) ^ k j + (Real.log (k j) - Real.log (lam j ^ k j)) := by
    rw [Real.log_rpow hlj (k j), Real.div_rpow hxj.le hlj.le, Real.rpow_neg hlj.le]
    ring
  rw [hexp_arg, Real.exp_add, Real.exp_sub, Real.exp_log hkj,
    Real.exp_log (Real.rpow_pos_of_pos hlj (k j)), Real.div_rpow hxj.le hlj.le]
  have hpow : lam j ^ k j = lam j * lam j ^ (k j - 1) := by
    conv_lhs => rw [show k j = 1 + (k j - 1) by ring, Real.rpow_add hlj, Real.rpow_one]
  rw [hpow]
  have h1 : lam j ≠ 0 := hlj.ne'
  have h2 : lam j ^ (k j - 1) ≠ 0 := (Real.rpow_pos_of_pos hlj (k j - 1)).ne'
  field_simp

/-- **Global exponential family normalization.** For any positive shape vector `k` and any natural
parameter vector `η` in the open negative orthant `(-∞, 0)^d`, integrating the tilted base carrier
`weibullBaseA k x * exp (∑ j, η j * weibullSuffStat k x j)` over `Fin d → ℝ` yields
`Real.exp (weibullLogPartition k η)`. -/
theorem integral_weibullBaseA_mul_exp_eq {d : ℕ} {k η : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hη : ∀ j, η j < 0) :
    ∫ x : Fin d → ℝ,
        weibullBaseA k x * Real.exp (∑ j : Fin d, η j * weibullSuffStat k x j) =
      Real.exp (weibullLogPartition k η) := by
  let lam : Fin d → ℝ := fun j ↦ (-η j) ^ (-(1 / k j))
  have hlam : ∀ j, 0 < lam j :=
    fun j ↦ Real.rpow_pos_of_pos (neg_pos.mpr (hη j)) _
  have hnat : weibullNaturalParam k lam = η := by
    ext j
    have hpos : 0 < -η j := neg_pos.mpr (hη j)
    rw [weibullNaturalParam_apply, ← Real.rpow_mul hpos.le]
    have hexp : -(1 / k j) * -k j = 1 := by
      have hkne : k j ≠ 0 := (hk j).ne'
      field_simp
    rw [hexp, Real.rpow_one, neg_neg]
  have hpt : ∀ x : Fin d → ℝ,
      weibullBaseA k x * Real.exp (∑ j : Fin d, η j * weibullSuffStat k x j) =
        Real.exp (weibullLogPartition k η) * multivariateWeibullPDFReal k lam x := by
    intro x
    by_cases hx : ∀ j, 0 < x j
    · rw [multivariateWeibullPDFReal_eq_expForm hk hlam hx, hnat, Real.exp_sub]
      have hexp_ne : Real.exp (weibullLogPartition k η) ≠ 0 := Real.exp_ne_zero _
      field_simp
    · have hbase : weibullBaseA k x = 0 := by simp [weibullBaseA_apply, hx]
      obtain ⟨j₀, hj₀⟩ := not_forall.mp hx
      have hpdf0 : weibullPDFReal (k j₀) (lam j₀) (x j₀) = 0 :=
        weibullPDFReal_of_nonpos (not_lt.mp hj₀) (k j₀) (lam j₀)
      have hmpdf0 : multivariateWeibullPDFReal k lam x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) hpdf0
      rw [hbase, hmpdf0, zero_mul, mul_zero]
  simp_rw [hpt, integral_const_mul, integral_multivariateWeibullPDFReal hk hlam, mul_one]

/-- **First partial derivatives of the log-partition function.** For `η` in the negative orthant
`(-∞, 0)^d` and any coordinate `j : Fin d`, the partial derivative of `weibullLogPartition k` with
respect to `η j` equals `-1 / η j`. -/
theorem partialDeriv_weibullLogPartition {d : ℕ} (k : Fin d → ℝ) {η : Fin d → ℝ}
    (hη : ∀ j, η j < 0) (j : Fin d) :
    HasDerivAt (fun t ↦ weibullLogPartition k (Function.update η j t)) (-1 / η j) (η j) := by
  have hfun : (fun t ↦ weibullLogPartition k (Function.update η j t)) =
      fun t ↦ (-Real.log (k j) - Real.log (-t)) +
        ∑ i ∈ Finset.univ.erase j, (-Real.log (k i) - Real.log (-η i)) := by
    ext t
    rw [weibullLogPartition_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hfun]
  have hne : η j ≠ 0 := (hη j).ne
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (-t)) ((-η j)⁻¹ * (-1)) (η j) :=
    (Real.hasDerivAt_log (neg_ne_zero.mpr hne)).comp (η j) (hasDerivAt_id (η j)).neg
  have hfull := ((hasDerivAt_const (η j) (-Real.log (k j))).sub hlog).add_const
    (∑ i ∈ Finset.univ.erase j, (-Real.log (k i) - Real.log (-η i)))
  refine hfull.congr_deriv ?_
  field_simp
  ring

/-- At the canonical natural parameter `η = weibullNaturalParam k lam` with `0 < lam j`,
`-1 / η j` equals `lam j ^ k j`. -/
theorem neg_one_div_weibullNaturalParam {d : ℕ} (k : Fin d → ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ j, 0 < lam j) (j : Fin d) :
    -1 / weibullNaturalParam k lam j = lam j ^ k j := by
  rw [weibullNaturalParam_apply, Real.rpow_neg (hlam j).le]
  have hpos : lam j ^ k j ≠ 0 := (Real.rpow_pos_of_pos (hlam j) (k j)).ne'
  field_simp

/-- At the canonical natural parameter `η = weibullNaturalParam k lam`, the `j`th partial
derivative of `weibullLogPartition k` equals `lam j ^ k j`, matching the expectation
`∫ x, weibullSuffStat k x j ∂multivariateWeibullMeasure k lam`. -/
theorem partialDeriv_weibullLogPartition_naturalParam {d : ℕ} (k : Fin d → ℝ)
    {lam : Fin d → ℝ} (hlam : ∀ j, 0 < lam j) (j : Fin d) :
    HasDerivAt
      (fun t ↦ weibullLogPartition k (Function.update (weibullNaturalParam k lam) j t))
      (lam j ^ k j) (weibullNaturalParam k lam j) := by
  rw [← neg_one_div_weibullNaturalParam k hlam j]
  exact partialDeriv_weibullLogPartition k (weibullNaturalParam_neg k hlam) j

/-- **Affine independence of the sufficient statistics (minimality).** If all shape and scale
parameters are strictly positive and a linear combination `∑ j, y j * weibullSuffStat k x j` is
almost surely constant under `multivariateWeibullMeasure k lam`, then `y = 0`. -/
theorem weibullSuffStat_affine_indep {d : ℕ} {k lam y : Fin d → ℝ} {c : ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j)
    (hae : ∀ᵐ x ∂multivariateWeibullMeasure k lam,
      ∑ j : Fin d, y j * weibullSuffStat k x j = c) :
    y = 0 := by
  ext j₀
  let U : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Ioi 0
  have hU_open : IsOpen U := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi
  have hmem_U : ∀ x : Fin d → ℝ, x ∈ U ↔ ∀ j, 0 < x j := fun x ↦ by simp [U]
  let f : (Fin d → ℝ) → ℝ := fun x ↦ ∑ j : Fin d, y j * weibullSuffStat k x j
  have hf_cont : ContinuousOn f U := by
    refine continuousOn_finsetSum Finset.univ fun j _ ↦
      ContinuousOn.mul continuousOn_const fun x hx ↦ ContinuousAt.continuousWithinAt ?_
    exact (continuous_apply j).continuousAt.rpow_const
      (Or.inl ((hmem_U x).1 hx j).ne')
  let W : Set (Fin d → ℝ) := U ∩ (f ⁻¹' {c}ᶜ)
  have hW_open : IsOpen W := hf_cont.isOpen_inter_preimage hU_open isOpen_compl_singleton
  have hW_vol : volume W = 0 := by
    have hae' : ∀ᵐ x ∂volume.withDensity (multivariateWeibullPDF k lam), f x = c := by
      simpa only [← multivariateWeibullMeasure_eq_withDensity] using hae
    rw [ae_withDensity_iff (measurable_multivariateWeibullPDF k lam)] at hae'
    refine measure_mono_null (fun x hx ↦ ?_) hae'
    intro hne
    apply hx.2
    refine hne ?_
    rw [multivariateWeibullPDF_eq_ofReal, ENNReal.ofReal_ne_zero_iff,
      multivariateWeibullPDFReal_of_pos hk hlam ((hmem_U x).1 hx.1)]
    exact Finset.prod_pos fun j _ ↦ mul_pos
      (mul_pos (div_pos (hk j) (hlam j))
        (Real.rpow_pos_of_pos (div_pos ((hmem_U x).1 hx.1 j) (hlam j)) _))
      (Real.exp_pos _)
  have hW_empty : W = ∅ := hW_open.eq_empty_of_measure_zero hW_vol
  have hpos_eq : ∀ x : Fin d → ℝ, (∀ j, 0 < x j) → f x = c := by
    intro x hx
    by_contra hne
    have hxW : x ∈ W := ⟨(hmem_U x).2 hx, hne⟩
    rw [hW_empty] at hxW
    exact hxW
  let x₁ : Fin d → ℝ := fun _ ↦ 1
  let x₂ : Fin d → ℝ := Function.update (fun _ : Fin d ↦ (1 : ℝ)) j₀ 2
  have hx₁ : ∀ j, 0 < x₁ j := fun _ ↦ zero_lt_one
  have hx₂ : ∀ j, 0 < x₂ j := fun j ↦ by
    by_cases hj : j = j₀
    · subst hj
      simp [x₂]
    · simp [x₂, hj]
  have hdiff : f x₂ - f x₁ = 0 := by rw [hpos_eq x₂ hx₂, hpos_eq x₁ hx₁, sub_self]
  have hfx₁ : f x₁ = y j₀ + ∑ j ∈ Finset.univ.erase j₀, y j := by
    simp only [f, x₁, weibullSuffStat_apply, Real.one_rpow, mul_one]
    exact (Finset.add_sum_erase Finset.univ y (Finset.mem_univ j₀)).symm
  have hfx₂ : f x₂ = y j₀ * (2 : ℝ) ^ k j₀ + ∑ j ∈ Finset.univ.erase j₀, y j := by
    simp only [f, weibullSuffStat_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [x₂, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfx₂, hfx₁] at hdiff
  have hmul : y j₀ * ((2 : ℝ) ^ k j₀ - 1) = 0 := by linarith
  have hpow_ne : (2 : ℝ) ^ k j₀ - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_rpow one_lt_two (hk j₀)).ne'
  exact (mul_eq_zero.mp hmul).resolve_right hpow_ne

/-! ### Concrete three-dimensional witness and sharpness counterexample -/

private lemma witness_fin_three_shape_pos :
    ∀ j : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℝ) j := by
  intro j
  fin_cases j <;> norm_num

private lemma witness_fin_three_scale_pos :
    ∀ j : Fin 3, 0 < (![2, 3, 5] : Fin 3 → ℝ) j := by
  intro j
  fin_cases j <;> norm_num

/-- Concrete `d = 3` non-degenerate witness: for `k = ![1, 2, 3]` and `lam = ![2, 3, 5]`,
`multivariateWeibullMeasure k lam` is a probability measure on `Fin 3 → ℝ`. -/
theorem witness_fin_three_isProbabilityMeasure :
    IsProbabilityMeasure
      (multivariateWeibullMeasure (![1, 2, 3] : Fin 3 → ℝ) (![2, 3, 5] : Fin 3 → ℝ)) :=
  isProbabilityMeasure_multivariateWeibullMeasure
    witness_fin_three_shape_pos witness_fin_three_scale_pos

/-- Concrete `d = 3` moment evaluations for `k = ![1, 2, 3]` and `lam = ![2, 3, 5]`:
explicit coordinate means (`2` and `3 * √π / 2`) and shape-power moments `2`, `9`, `125`. -/
theorem witness_fin_three_moments :
    (∫ x : Fin 3 → ℝ, x 0 ∂multivariateWeibullMeasure ![1, 2, 3] ![2, 3, 5] = 2) ∧
    (∫ x : Fin 3 → ℝ, x 1 ∂multivariateWeibullMeasure ![1, 2, 3] ![2, 3, 5] = 3 * √π / 2) ∧
    (∫ x : Fin 3 → ℝ, x 2 ∂multivariateWeibullMeasure ![1, 2, 3] ![2, 3, 5] =
      5 * Real.Gamma (1 + 1 / 3)) ∧
    (∫ x : Fin 3 → ℝ, x 0 ^ (1 : ℝ) ∂multivariateWeibullMeasure ![1, 2, 3] ![2, 3, 5] = 2) ∧
    (∫ x : Fin 3 → ℝ, x 1 ^ (2 : ℝ) ∂multivariateWeibullMeasure ![1, 2, 3] ![2, 3, 5] = 9) ∧
    (∫ x : Fin 3 → ℝ, x 2 ^ (3 : ℝ) ∂multivariateWeibullMeasure ![1, 2, 3] ![2, 3, 5] = 125) := by
  have hk := witness_fin_three_shape_pos
  have hl := witness_fin_three_scale_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_coord_id_multivariateWeibullMeasure hk hl 0]
    norm_num
  · rw [integral_coord_id_multivariateWeibullMeasure hk hl 1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (1 : ℝ) + 1 / 2 = (1 / 2 : ℝ) + 1 by ring,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  · rw [integral_coord_id_multivariateWeibullMeasure hk hl 2]
    norm_num
  · simpa using integral_coord_rpow_shape_multivariateWeibullMeasure hk hl 0
  · simpa using (by
      have h := integral_coord_rpow_shape_multivariateWeibullMeasure hk hl 1
      norm_num at h
      exact h)
  · simpa using (by
      have h := integral_coord_rpow_shape_multivariateWeibullMeasure hk hl 2
      norm_num at h
      exact h)

/-- Concrete `d = 3` exponential family density witness for `k = ![1, 2, 3]` and
`lam = ![2, 3, 5]`: both the general positive-orthant factorization and the explicit evaluation
at `x = ![1, 2, 4]`. -/
theorem witness_fin_three_expForm :
    (∀ x : Fin 3 → ℝ, (∀ j, 0 < x j) →
      multivariateWeibullPDFReal ![1, 2, 3] ![2, 3, 5] x =
        weibullBaseA ![1, 2, 3] x * Real.exp
          (∑ j : Fin 3,
            weibullNaturalParam ![1, 2, 3] ![2, 3, 5] j * weibullSuffStat ![1, 2, 3] x j -
            weibullLogPartition ![1, 2, 3] (weibullNaturalParam ![1, 2, 3] ![2, 3, 5]))) ∧
    multivariateWeibullPDFReal ![1, 2, 3] ![2, 3, 5] ![1, 2, 4] =
      (32 / 375 : ℝ) * Real.exp (-3277 / 2250) := by
  have hk := witness_fin_three_shape_pos
  have hl := witness_fin_three_scale_pos
  refine ⟨fun x hx ↦ multivariateWeibullPDFReal_eq_expForm hk hl hx, ?_⟩
  have hx : ∀ j : Fin 3, 0 < (![1, 2, 4] : Fin 3 → ℝ) j := by
    intro j
    fin_cases j <;> norm_num
  rw [multivariateWeibullPDFReal_of_pos hk hl hx, Fin.prod_univ_three]
  norm_num
  rw [show (1 / 2 : ℝ) * Real.exp (-(1 / 2)) * (4 / 9 * Real.exp (-(4 / 9))) *
      (48 / 125 * Real.exp (-(64 / 125))) =
      (32 / 375 : ℝ) * (Real.exp (-(1 / 2)) * Real.exp (-(4 / 9)) * Real.exp (-(64 / 125)))
      by ring,
    ← Real.exp_add, ← Real.exp_add]
  norm_num

/-- Concrete `d = 3` minimality witness: the sufficient statistics `(x 0 ^ 1, x 1 ^ 2, x 2 ^ 3)`
under `multivariateWeibullMeasure ![1, 2, 3] ![2, 3, 5]` have no nontrivial almost-sure affine
relation. -/
theorem witness_fin_three_suffStat_affine_indep {y : Fin 3 → ℝ} {c : ℝ}
    (hae : ∀ᵐ x ∂multivariateWeibullMeasure ![1, 2, 3] ![2, 3, 5],
      ∑ j : Fin 3, y j * weibullSuffStat ![1, 2, 3] x j = c) :
    y = 0 :=
  weibullSuffStat_affine_indep witness_fin_three_shape_pos witness_fin_three_scale_pos hae

/-- Sharpness counterexample for shape positivity in minimality: when `k = ![0, 2, 3]` (violating
`0 < k 0`), `weibullSuffStat k x 0 = x 0 ^ 0 = 1` identically, so `y = ![1, 0, 0] ≠ 0` satisfies
`∑ j, y j * weibullSuffStat k x j = 1` everywhere even at valid scales `lam = ![2, 3, 5]`. -/
theorem not_weibullSuffStat_affine_indep_of_zero_shape :
    ∃ (k lam y : Fin 3 → ℝ) (c : ℝ),
      (∀ j, 0 < lam j) ∧
      (∀ᵐ x ∂multivariateWeibullMeasure k lam,
        ∑ j : Fin 3, y j * weibullSuffStat k x j = c) ∧
      y ≠ 0 := by
  refine ⟨![0, 2, 3], ![2, 3, 5], ![1, 0, 0], 1, witness_fin_three_scale_pos, ?_, ?_⟩
  · refine ae_of_all _ fun x ↦ ?_
    simp [Fin.sum_univ_three, weibullSuffStat_apply]
  · intro h
    have h0 : (![1, 0, 0] : Fin 3 → ℝ) 0 = 0 := congrFun h 0
    norm_num at h0

end ProbabilityTheory
