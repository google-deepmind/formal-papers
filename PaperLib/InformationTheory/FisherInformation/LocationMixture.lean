/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Finite Mixtures, Pullback Information Matrices, and Gaussian Mixture Fisher Limits

This module develops finite mixture densities and cumulative distribution functions, pullback
Fisher and Wasserstein information matrices for parametric density and CDF perturbations, sharp
Gaussian tail-to-density upper bounds, and the dominant-component small-scale limit of the Fisher
information integral for one-dimensional Gaussian location-scale mixtures, all proved
unconditionally under standard Lean axioms.

## Main definitions

- `InformationTheory.mixturePDF`, `InformationTheory.mixtureCDF`: finite mixture probability
  density functions and cumulative distribution functions.
- `InformationTheory.pullbackFisherMatrix`, `InformationTheory.pullbackWassersteinMatrix`:
  pullback Fisher–Rao and 1D Wasserstein information matrices.
- `ProbabilityTheory.gaussianTailDensityConst`: the sharp universal constant
  $\frac{\sqrt{2\pi e}}{2}$ bounding the Gaussian tail $Q(x)$ by a multiple of the density
  $\phi(x)$ on $[0, \infty)$.

## Main results

- `InformationTheory.mixturePDF_nonneg`, `InformationTheory.mixturePDF_pos`,
  `InformationTheory.integrable_mixturePDF`, `InformationTheory.integral_mixturePDF`,
  `InformationTheory.hasDerivAt_mixtureCDF`,
  `InformationTheory.hasDerivAt_mixtureCDF_eq_mixturePDF`: positivity, integrability, expectation
  linearity, and pointwise differentiation of finite mixtures.
- `InformationTheory.isSymm_pullbackFisherMatrix`,
  `InformationTheory.posSemidef_pullbackFisherMatrix`,
  `InformationTheory.isSymm_pullbackWassersteinMatrix`,
  `InformationTheory.posSemidef_pullbackWassersteinMatrix`: symmetry and positive semidefiniteness
  of pullback Fisher and Wasserstein matrices under nonnegative background density.
- `ProbabilityTheory.gaussianQ_le_const_mul_gaussianPDFReal`,
  `ProbabilityTheory.gaussianQ_div_le_mul_gaussianPDFReal`,
  `ProbabilityTheory.one_sub_cdf_gaussianReal_le_mul_pdf`,
  `ProbabilityTheory.cdf_gaussianReal_le_mul_pdf`,
  `ProbabilityTheory.gaussianQ_div_le_sq_mul_gaussianPDFReal_of_one_le`,
  `ProbabilityTheory.one_sub_cdf_gaussianReal_le_sq_mul_pdf_of_one_le`,
  `ProbabilityTheory.cdf_gaussianReal_le_sq_mul_pdf_of_one_le`,
  `ProbabilityTheory.not_gaussianQ_div_le_sq_mul_gaussianPDFReal`: sharp global Gaussian
  tail-to-density bounds and small-scale sharpness counterexample.
- `InformationTheory.tendsto_integral_gaussianPDFReal_mul_div_mixturePDF`: small-scale
  $\sigma \to 0^+$ dominant-component limit of the pairwise Fisher integral for 1D Gaussian
  location-scale mixtures with distinct component locations.

## References

- Aad van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  `doi:10.1017/cbo9780511802256`.
- Cédric Villani, *Optimal Transport*, Springer, 2008, `doi:10.1007/978-3-540-71050-9`.
- Shun-ichi Amari and Hiroshi Nagaoka, *Methods of Information Geometry*, American Mathematical
  Society, 2007, `doi:10.1090/mmono/191`.
- Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities*, Oxford
  University Press, 2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
* Wuchen Li, Jiaxi Zhao, *Scaling Limits of the Wasserstein information matrix on Gaussian
  Mixture Models*, arXiv:2309.12997 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal Topology

namespace InformationTheory

/-! ### Finite Mixture Densities and Cumulative Distribution Functions -/

/-- Finite mixture probability density function $x \mapsto \sum_{i=0}^{N-1} p_i \rho_i(x)$. -/
def mixturePDF {N : ℕ} (p : Fin N → ℝ) (ρ : Fin N → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i, p i * ρ i x

/-- Definitional unfolding of `mixturePDF`. -/
lemma mixturePDF_def {N : ℕ} (p : Fin N → ℝ) (ρ : Fin N → ℝ → ℝ) :
    mixturePDF p ρ = fun x ↦ ∑ i, p i * ρ i x := by rfl

/-- Pointwise evaluation of `mixturePDF`. -/
@[simp, grind =]
theorem mixturePDF_apply {N : ℕ} (p : Fin N → ℝ) (ρ : Fin N → ℝ → ℝ) (x : ℝ) :
    mixturePDF p ρ x = ∑ i, p i * ρ i x := by rfl

/-- Nonnegativity of `mixturePDF p ρ x` when weights and component densities at `x` are
nonnegative. -/
theorem mixturePDF_nonneg {N : ℕ} {p : Fin N → ℝ} {ρ : Fin N → ℝ → ℝ} {x : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hρ : ∀ i, 0 ≤ ρ i x) :
    0 ≤ mixturePDF p ρ x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (hρ i)

/-- Strict positivity of `mixturePDF p ρ x` when weights and component densities at `x` are
nonnegative and at least one component has strictly positive weight and density at `x`. -/
theorem mixturePDF_pos {N : ℕ} {p : Fin N → ℝ} {ρ : Fin N → ℝ → ℝ} {x : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hρ : ∀ i, 0 ≤ ρ i x) (hpos : ∃ i, 0 < p i ∧ 0 < ρ i x) :
    0 < mixturePDF p ρ x :=
  Finset.sum_pos' (fun i _ ↦ mul_nonneg (hp i) (hρ i))
    (let ⟨i, hpi, hρi⟩ := hpos; ⟨i, Finset.mem_univ i, mul_pos hpi hρi⟩)

/-- Integrability of a finite mixture density when each component density is integrable. -/
theorem integrable_mixturePDF {N : ℕ} {μ : Measure ℝ} (p : Fin N → ℝ) {ρ : Fin N → ℝ → ℝ}
    (hρ : ∀ i, Integrable (ρ i) μ) :
    Integrable (mixturePDF p ρ) μ := by
  rw [mixturePDF_def]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hρ i).const_mul (p i)

/-- Linearity of integration for a finite mixture density. -/
theorem integral_mixturePDF {N : ℕ} {μ : Measure ℝ} (p : Fin N → ℝ) {ρ : Fin N → ℝ → ℝ}
    (hρ : ∀ i, Integrable (ρ i) μ) :
    ∫ x : ℝ, mixturePDF p ρ x ∂μ = ∑ i, p i * ∫ x : ℝ, ρ i x ∂μ := by
  simp_rw [mixturePDF_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hρ i).const_mul (p i)]
  refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul (p i) (ρ i)

/-- Finite mixture cumulative distribution function $x \mapsto \sum_{i=0}^{N-1} p_i F_i(x)$. -/
def mixtureCDF {N : ℕ} (p : Fin N → ℝ) (F : Fin N → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i, p i * F i x

/-- Definitional unfolding of `mixtureCDF`. -/
lemma mixtureCDF_def {N : ℕ} (p : Fin N → ℝ) (F : Fin N → ℝ → ℝ) :
    mixtureCDF p F = fun x ↦ ∑ i, p i * F i x := by rfl

/-- Pointwise evaluation of `mixtureCDF`. -/
@[simp, grind =]
theorem mixtureCDF_apply {N : ℕ} (p : Fin N → ℝ) (F : Fin N → ℝ → ℝ) (x : ℝ) :
    mixtureCDF p F x = ∑ i, p i * F i x := by rfl

/-- Pointwise derivative of `mixtureCDF p F` from derivatives of its components. -/
theorem hasDerivAt_mixtureCDF {N : ℕ} (p : Fin N → ℝ) {F : Fin N → ℝ → ℝ} {f : Fin N → ℝ}
    {x : ℝ} (hF : ∀ i, HasDerivAt (F i) (f i) x) :
    HasDerivAt (mixtureCDF p F) (∑ i, p i * f i) x := by
  rw [mixtureCDF_def]
  exact HasDerivAt.fun_sum fun i _ ↦ (hF i).const_mul (p i)

/-- Pointwise derivative of `mixtureCDF p F` expressed as `mixturePDF p ρ x` when each `F i` has
derivative `ρ i x` at `x`. -/
theorem hasDerivAt_mixtureCDF_eq_mixturePDF {N : ℕ} (p : Fin N → ℝ) {F ρ : Fin N → ℝ → ℝ}
    {x : ℝ} (hF : ∀ i, HasDerivAt (F i) (ρ i x) x) :
    HasDerivAt (mixtureCDF p F) (mixturePDF p ρ x) x :=
  (hasDerivAt_mixtureCDF p hF).congr_deriv (mixturePDF_apply p ρ x).symm

/-! ### Pullback Fisher and Wasserstein Information Matrices -/

/-- Pullback Fisher information matrix with $(i, j)$ entry $\int_{\mathbb{R}} v_i(x) v_j(x) /
\rho(x)\,dx$. -/
def pullbackFisherMatrix {m : ℕ} (v : Fin m → ℝ → ℝ) (ρ : ℝ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∫ x : ℝ, v i x * v j x / ρ x

/-- Definitional unfolding of `pullbackFisherMatrix`. -/
lemma pullbackFisherMatrix_def {m : ℕ} (v : Fin m → ℝ → ℝ) (ρ : ℝ → ℝ) :
    pullbackFisherMatrix v ρ = Matrix.of fun i j ↦ ∫ x : ℝ, v i x * v j x / ρ x := by rfl

/-- Entrywise evaluation of `pullbackFisherMatrix`. -/
@[simp, grind =]
theorem pullbackFisherMatrix_apply {m : ℕ} (v : Fin m → ℝ → ℝ) (ρ : ℝ → ℝ) (i j : Fin m) :
    pullbackFisherMatrix v ρ i j = ∫ x : ℝ, v i x * v j x / ρ x := by rfl

/-- Symmetry of `pullbackFisherMatrix`. -/
theorem isSymm_pullbackFisherMatrix {m : ℕ} (v : Fin m → ℝ → ℝ) (ρ : ℝ → ℝ) :
    (pullbackFisherMatrix v ρ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, pullbackFisherMatrix_apply, pullbackFisherMatrix_apply]
  simp_rw [mul_comm]

/-- Positive semidefiniteness of `pullbackFisherMatrix v ρ` when `ρ` is pointwise nonnegative and
each integrand $v_i v_j / \rho$ is Lebesgue integrable. -/
theorem posSemidef_pullbackFisherMatrix {m : ℕ} {v : Fin m → ℝ → ℝ} {ρ : ℝ → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (hint : ∀ i j, Integrable (fun x ↦ v i x * v j x / ρ x)) :
    (pullbackFisherMatrix v ρ).PosSemidef := by
  refine ⟨by rw [Matrix.isHermitian_iff_isSymm]; exact isSymm_pullbackFisherMatrix v ρ, fun c ↦ ?_⟩
  have hpt : ∀ x : ℝ,
      (∑ i ∈ c.support, ∑ j ∈ c.support, c i * (v i x * v j x / ρ x) * c j) =
        (∑ i ∈ c.support, c i * v i x) ^ 2 / ρ x := by
    intro x
    rw [sq, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint_ij : ∀ i j : Fin m,
      Integrable (fun x ↦ c i * (v i x * v j x / ρ x) * c j) := fun i j ↦
    ((hint i j).const_mul (c i)).mul_const (c j)
  have hint_i : ∀ i : Fin m,
      Integrable (fun x ↦ ∑ j ∈ c.support, c i * (v i x * v j x / ρ x) * c j) := fun i ↦
    integrable_finsetSum c.support fun j _ ↦ hint_ij i j
  have hsum_int :
      (∑ i ∈ c.support, ∑ j ∈ c.support, c i * (∫ x : ℝ, v i x * v j x / ρ x) * c j) =
        ∫ x : ℝ, (∑ i ∈ c.support, c i * v i x) ^ 2 / ρ x := by
    have h1 :
        (∑ i ∈ c.support, ∑ j ∈ c.support, c i * (∫ x : ℝ, v i x * v j x / ρ x) * c j) =
          ∑ i ∈ c.support, ∫ x : ℝ, ∑ j ∈ c.support, c i * (v i x * v j x / ρ x) * c j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [← integral_const_mul, ← integral_mul_const]
      exact (integral_finsetSum c.support fun j _ ↦ hint_ij i j).symm
    rw [h1, ← integral_finsetSum c.support fun i _ ↦ hint_i i]
    exact integral_congr_ae (ae_of_all _ hpt)
  have hquad :
      (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * pullbackFisherMatrix v ρ i j * cj) =
        ∫ x : ℝ, (∑ i ∈ c.support, c i * v i x) ^ 2 / ρ x := by
    simpa only [Finsupp.sum, star_trivial, pullbackFisherMatrix_apply] using hsum_int
  rw [hquad]
  exact integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hρ x)

/-- Pullback 1D Wasserstein information matrix with $(i, j)$ entry $\int_{\mathbb{R}} F_i(x)
F_j(x) / \rho(x)\,dx$. -/
def pullbackWassersteinMatrix {m : ℕ} (F : Fin m → ℝ → ℝ) (ρ : ℝ → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∫ x : ℝ, F i x * F j x / ρ x

/-- Definitional unfolding of `pullbackWassersteinMatrix`. -/
lemma pullbackWassersteinMatrix_def {m : ℕ} (F : Fin m → ℝ → ℝ) (ρ : ℝ → ℝ) :
    pullbackWassersteinMatrix F ρ = Matrix.of fun i j ↦ ∫ x : ℝ, F i x * F j x / ρ x := by rfl

/-- Entrywise evaluation of `pullbackWassersteinMatrix`. -/
@[simp, grind =]
theorem pullbackWassersteinMatrix_apply {m : ℕ} (F : Fin m → ℝ → ℝ) (ρ : ℝ → ℝ) (i j : Fin m) :
    pullbackWassersteinMatrix F ρ i j = ∫ x : ℝ, F i x * F j x / ρ x := by rfl

private lemma pullbackWassersteinMatrix_eq_pullbackFisherMatrix {m : ℕ} (F : Fin m → ℝ → ℝ)
    (ρ : ℝ → ℝ) :
    pullbackWassersteinMatrix F ρ = pullbackFisherMatrix F ρ := by
  ext i j
  simp

/-- Symmetry of `pullbackWassersteinMatrix`. -/
theorem isSymm_pullbackWassersteinMatrix {m : ℕ} (F : Fin m → ℝ → ℝ) (ρ : ℝ → ℝ) :
    (pullbackWassersteinMatrix F ρ).IsSymm := by
  rw [pullbackWassersteinMatrix_eq_pullbackFisherMatrix]
  exact isSymm_pullbackFisherMatrix F ρ

/-- Positive semidefiniteness of `pullbackWassersteinMatrix F ρ` when `ρ` is pointwise nonnegative
and each integrand $F_i F_j / \rho$ is Lebesgue integrable. -/
theorem posSemidef_pullbackWassersteinMatrix {m : ℕ} {F : Fin m → ℝ → ℝ} {ρ : ℝ → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (hint : ∀ i j, Integrable (fun x ↦ F i x * F j x / ρ x)) :
    (pullbackWassersteinMatrix F ρ).PosSemidef := by
  rw [pullbackWassersteinMatrix_eq_pullbackFisherMatrix]
  exact posSemidef_pullbackFisherMatrix hρ hint

end InformationTheory

/-! ### Gaussian Tail-to-Density Bounds -/

namespace ProbabilityTheory

/-- Universal constant $C = \frac{\sqrt{2\pi e}}{2}$ bounding $Q(x) \le C\,\phi(x)$ on
$[0, \infty)$. -/
def gaussianTailDensityConst : ℝ :=
  Real.sqrt (2 * Real.pi * Real.exp 1) / 2

/-- Definitional formula for `ProbabilityTheory.gaussianTailDensityConst`. -/
lemma gaussianTailDensityConst_def :
    gaussianTailDensityConst = Real.sqrt (2 * Real.pi * Real.exp 1) / 2 := by rfl

/-- Strict positivity of `ProbabilityTheory.gaussianTailDensityConst`. -/
theorem gaussianTailDensityConst_pos : 0 < gaussianTailDensityConst := by
  rw [gaussianTailDensityConst_def]
  positivity

/-- The constant `ProbabilityTheory.gaussianTailDensityConst` strictly exceeds `1`. -/
theorem one_lt_gaussianTailDensityConst : 1 < gaussianTailDensityConst := by
  rw [gaussianTailDensityConst_def, one_lt_div two_pos]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have h4 : (2 : ℝ) ^ 2 < 2 * Real.pi * Real.exp 1 := by nlinarith
  conv_lhs => rw [← Real.sqrt_sq zero_le_two]
  exact Real.sqrt_lt_sqrt (by positivity) h4

/-- Global tail-to-density upper bound on $[0, \infty)$: $Q(x) \le \frac{\sqrt{2\pi e}}{2}\,\phi(x)$
for every $x \ge 0$. -/
theorem gaussianQ_le_const_mul_gaussianPDFReal {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x ≤ gaussianTailDensityConst * gaussianPDFReal 0 1 x := by
  rcases le_total 1 x with hx1 | hx1
  · have hφ_nonneg : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
    have hq_le : gaussianQ x ≤ x * gaussianQ x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hx1 (gaussianQ_nonneg x)
    have hgordon : x * gaussianQ x < gaussianPDFReal 0 1 x := mul_gaussianQ_lt_gaussianPDFReal x
    have hconst : gaussianPDFReal 0 1 x ≤ gaussianTailDensityConst * gaussianPDFReal 0 1 x := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right one_lt_gaussianTailDensityConst.le hφ_nonneg
    exact hq_le.trans (hgordon.le.trans hconst)
  · have hq_le : gaussianQ x ≤ 1 / 2 := by
      simpa only [gaussianQ_zero] using antitone_gaussianQ hx
    have hexp_le : Real.exp (-(1 : ℝ) / 2) ≤ Real.exp (-x ^ 2 / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hxsq : x ^ 2 ≤ 1 := by nlinarith
      linarith
    have hpdf_eq :
        gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
    set A : ℝ := Real.sqrt (2 * Real.pi * Real.exp 1)
    set B : ℝ := Real.sqrt (2 * Real.pi)
    set E : ℝ := Real.exp (-(1 : ℝ) / 2)
    have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
    have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
    have hE_nn : 0 ≤ E := (Real.exp_pos _).le
    have hAE_sq : (A * E) ^ 2 = B ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hE2 : E ^ 2 = Real.exp (-1) := by
        dsimp only [E]
        rw [sq, ← Real.exp_add, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring]
      rw [hE2]
      calc 2 * Real.pi * Real.exp 1 * Real.exp (-1)
          = 2 * Real.pi * (Real.exp 1 * Real.exp (-1)) := by ring
        _ = 2 * Real.pi * Real.exp (1 + -1) := by rw [Real.exp_add]
        _ = 2 * Real.pi := by simp
    have hAE : A * E = B := by
      rw [← Real.sqrt_sq (mul_nonneg hA_nn hE_nn), hAE_sq, Real.sqrt_sq hB_pos.le]
    have hhalf_eq : 1 / 2 = gaussianTailDensityConst * (B⁻¹ * E) := by
      rw [gaussianTailDensityConst_def]
      change 1 / 2 = (A / 2) * (B⁻¹ * E)
      calc (1 : ℝ) / 2 = (B * B⁻¹) / 2 := by rw [mul_inv_cancel₀ hB_pos.ne']
        _ = ((A * E) * B⁻¹) / 2 := by rw [hAE]
        _ = (A / 2) * (B⁻¹ * E) := by ring
    have hBinv_nn : 0 ≤ B⁻¹ := inv_nonneg.mpr hB_pos.le
    calc gaussianQ x ≤ 1 / 2 := hq_le
      _ = gaussianTailDensityConst * (B⁻¹ * E) := hhalf_eq
      _ ≤ gaussianTailDensityConst * (B⁻¹ * Real.exp (-x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hBinv_nn)
            gaussianTailDensityConst_pos.le
      _ = gaussianTailDensityConst * gaussianPDFReal 0 1 x := by rw [hpdf_eq]

private lemma gaussianPDFReal_zero_one_div_eq {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    gaussianPDFReal 0 1 (y / σ) =
      σ * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ y := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hpdf := TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one 0 v y
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  rw [sub_zero, hsqrt, eq_div_iff hσ.ne', mul_comm] at hpdf
  exact hpdf.symm

/-- Scaled tail-to-density upper bound for $Q(x / \sigma)$ when $\sigma > 0$ and $x \ge 0$:
$Q(x / \sigma) \le \sigma\,\frac{\sqrt{2\pi e}}{2}\,f_{0, \sigma^2}(x)$. -/
theorem gaussianQ_div_le_mul_gaussianPDFReal {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    gaussianQ (x / σ) ≤
      σ * gaussianTailDensityConst * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  have hq := gaussianQ_le_const_mul_gaussianPDFReal (div_nonneg hx hσ.le)
  rw [gaussianPDFReal_zero_one_div_eq hσ x] at hq
  linarith

private lemma sq_nnreal_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
  intro h
  have hv0 : ((⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ) = 0 := congrArg NNReal.toReal h
  exact (pow_ne_zero 2 hσ.ne') hv0

/-- Upper-tail CDF bound for $\mathcal{N}(\mu, \sigma^2)$ when $\sigma > 0$ and $\mu \le x$:
$1 - F_{\mu, \sigma^2}(x) \le \sigma\,\frac{\sqrt{2\pi e}}{2}\,f_{\mu, \sigma^2}(x)$. -/
theorem one_sub_cdf_gaussianReal_le_mul_pdf {μ σ x : ℝ} (hσ : 0 < σ) (hx : μ ≤ x) :
    1 - cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) x ≤
      σ * gaussianTailDensityConst * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := sq_nnreal_ne_zero hσ
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  have hcdf : 1 - cdf (gaussianReal μ v) x = gaussianQ ((x - μ) / σ) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv x, hsqrt,
      gaussianQ_eq_one_sub_cdf]
  have hpdf : gaussianPDFReal 0 v (x - μ) = gaussianPDFReal μ v x := by
    simpa only [zero_add] using gaussianPDFReal_sub (μ := 0) (v := v) x μ
  rw [hcdf, ← hpdf]
  exact gaussianQ_div_le_mul_gaussianPDFReal hσ (sub_nonneg.mpr hx)

/-- Lower-tail CDF bound for $\mathcal{N}(\mu, \sigma^2)$ when $\sigma > 0$ and $x \le \mu$:
$F_{\mu, \sigma^2}(x) \le \sigma\,\frac{\sqrt{2\pi e}}{2}\,f_{\mu, \sigma^2}(x)$. -/
theorem cdf_gaussianReal_le_mul_pdf {μ σ x : ℝ} (hσ : 0 < σ) (hx : x ≤ μ) :
    cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) x ≤
      σ * gaussianTailDensityConst * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := sq_nnreal_ne_zero hσ
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  have hcdf : cdf (gaussianReal μ v) x = gaussianQ ((μ - x) / σ) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv x, hsqrt,
      show (x - μ) / σ = -((μ - x) / σ) by ring,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg, gaussianQ_eq_one_sub_cdf]
  have hpdf : gaussianPDFReal 0 v (μ - x) = gaussianPDFReal μ v x := by
    calc gaussianPDFReal 0 v (μ - x)
        = gaussianPDFReal 0 v (-(x - μ)) := by rw [neg_sub]
      _ = gaussianPDFReal 0 v (x - μ) := TauCeti.Probability.gaussianPDFReal_zero_neg v (x - μ)
      _ = gaussianPDFReal μ v x := by
          simpa only [zero_add] using gaussianPDFReal_sub (μ := 0) (v := v) x μ
  rw [hcdf, ← hpdf]
  exact gaussianQ_div_le_mul_gaussianPDFReal hσ (sub_nonneg.mpr hx)

private lemma scale_mul_le_sq_mul_of_one_le {σ μ x : ℝ} (hσ : 1 ≤ σ) :
    σ * gaussianTailDensityConst * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x ≤
      σ ^ 2 * gaussianTailDensityConst * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  have hσ_le : σ ≤ σ ^ 2 := by nlinarith
  have hfac : 0 ≤ gaussianTailDensityConst * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x :=
    mul_nonneg gaussianTailDensityConst_pos.le (gaussianPDFReal_nonneg _ _ _)
  rw [mul_assoc σ, mul_assoc (σ ^ 2)]
  exact mul_le_mul_of_nonneg_right hσ_le hfac

/-- Quadratic-scale tail-to-density bound for $Q(x / \sigma)$ when $\sigma \ge 1$ and $x \ge 0$. -/
theorem gaussianQ_div_le_sq_mul_gaussianPDFReal_of_one_le {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 ≤ x) :
    gaussianQ (x / σ) ≤
      σ ^ 2 * gaussianTailDensityConst * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x :=
  (gaussianQ_div_le_mul_gaussianPDFReal (zero_lt_one.trans_le hσ) hx).trans
    (scale_mul_le_sq_mul_of_one_le hσ)

/-- Quadratic-scale upper-tail CDF bound for $\mathcal{N}(\mu, \sigma^2)$ when $\sigma \ge 1$ and
$\mu \le x$. -/
theorem one_sub_cdf_gaussianReal_le_sq_mul_pdf_of_one_le {μ σ x : ℝ} (hσ : 1 ≤ σ) (hx : μ ≤ x) :
    1 - cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) x ≤
      σ ^ 2 * gaussianTailDensityConst * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x :=
  (one_sub_cdf_gaussianReal_le_mul_pdf (zero_lt_one.trans_le hσ) hx).trans
    (scale_mul_le_sq_mul_of_one_le hσ)

/-- Quadratic-scale lower-tail CDF bound for $\mathcal{N}(\mu, \sigma^2)$ when $\sigma \ge 1$ and
$x \le \mu$. -/
theorem cdf_gaussianReal_le_sq_mul_pdf_of_one_le {μ σ x : ℝ} (hσ : 1 ≤ σ) (hx : x ≤ μ) :
    cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) x ≤
      σ ^ 2 * gaussianTailDensityConst * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x :=
  (cdf_gaussianReal_le_mul_pdf (zero_lt_one.trans_le hσ) hx).trans
    (scale_mul_le_sq_mul_of_one_le hσ)

/-- Scale-exponent sharpness: replacing $\sigma$ by $\sigma^2$ in
`gaussianQ_div_le_mul_gaussianPDFReal` fails for $\sigma = 1/2$ and $x = 0$. -/
theorem not_gaussianQ_div_le_sq_mul_gaussianPDFReal :
    ¬ (∀ {σ x : ℝ}, 0 < σ → 0 ≤ x →
      gaussianQ (x / σ) ≤
        σ ^ 2 * gaussianTailDensityConst * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x) := by
  intro h
  have hspec := h (σ := (1 / 2 : ℝ)) (x := (0 : ℝ)) (by norm_num) le_rfl
  rw [zero_div, gaussianQ_zero] at hspec
  have hpdf0 :
      gaussianPDFReal 0 ⟨(1 / 2 : ℝ) ^ 2, sq_nonneg (1 / 2 : ℝ)⟩ 0 =
        2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hdiv := gaussianPDFReal_zero_one_div_eq (σ := (1 / 2 : ℝ)) (by norm_num) 0
    rw [zero_div, gaussianPDFReal_zero_one_zero] at hdiv
    linarith
  have hsp_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hrhs :
      (1 / 2 : ℝ) ^ 2 * gaussianTailDensityConst *
          gaussianPDFReal 0 ⟨(1 / 2 : ℝ) ^ 2, sq_nonneg (1 / 2 : ℝ)⟩ 0 =
        Real.sqrt (Real.exp 1) / 4 := by
    rw [hpdf0, gaussianTailDensityConst_def,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (Real.exp 1)]
    calc (1 / 2 : ℝ) ^ 2 * (Real.sqrt (2 * Real.pi) * Real.sqrt (Real.exp 1) / 2) *
          (2 * (Real.sqrt (2 * Real.pi))⁻¹)
        = (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.sqrt (Real.exp 1) / 4) := by ring
      _ = Real.sqrt (Real.exp 1) / 4 := by rw [mul_inv_cancel₀ hsp_pos.ne', one_mul]
  rw [hrhs] at hspec
  have hexp_lt : Real.exp 1 < 4 := Real.exp_one_lt_three.trans (by norm_num)
  have hsqrt_lt : Real.sqrt (Real.exp 1) < 2 := by
    conv_rhs => rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt (Real.exp_pos 1).le (by norm_num; exact hexp_lt)
  linarith

end ProbabilityTheory

/-! ### Dominant-Component Fisher Integral Limit for 1D Gaussian Mixtures -/

namespace InformationTheory

private lemma gaussianPDFReal_scale_eq (m s σ x : ℝ) (hs : 0 < s) (hσ : 0 < σ) :
    gaussianPDFReal m ⟨(s * σ) ^ 2, sq_nonneg (s * σ)⟩ x =
      (s * σ)⁻¹ * gaussianPDFReal 0 1 ((x - m) / (s * σ)) := by
  let v : ℝ≥0 := ⟨(s * σ) ^ 2, sq_nonneg (s * σ)⟩
  have hpdf := TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v x
  have hsqrt : √(v : ℝ) = s * σ := Real.sqrt_sq (mul_pos hs hσ).le
  rw [hsqrt, div_eq_inv_mul] at hpdf
  exact hpdf

private lemma integral_affine_scale (f : ℝ → ℝ) (m : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, f x = c * ∫ u : ℝ, f (m + c * u) := by
  have h1 : ∫ x : ℝ, f x = ∫ y : ℝ, f (y + m) :=
    (integral_add_right_eq_self f m).symm
  have h2 : ∫ y : ℝ, f (y + m) = c * ∫ u : ℝ, f (c * u + m) := by
    have hcomp := Measure.integral_comp_mul_left (fun y : ℝ ↦ f (y + m)) c
    rw [abs_of_pos (inv_pos.mpr hc), smul_eq_mul] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [h1, h2]
  refine congrArg (c * ·) (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
  dsimp only
  rw [add_comm m (c * u)]

private lemma tendsto_gaussianPDFReal_off_diag {Δ a b : ℝ} (hΔ : Δ ≠ 0) (ha : 0 < a) :
    Tendsto (fun σ : ℝ ↦ gaussianPDFReal 0 1 (Δ / (a * σ) + b))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hinv : Tendsto (fun σ : ℝ ↦ σ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero
  have harg : Tendsto (fun σ : ℝ ↦ |Δ / a| * σ⁻¹ - |b|)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (hinv.const_mul_atTop (abs_pos.mpr (div_ne_zero hΔ ha.ne'))).atTop_add tendsto_const_nhds
  have hsq : Tendsto (fun σ : ℝ ↦ (Δ / (a * σ) + b) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have h2 : Tendsto (fun σ : ℝ ↦ (|Δ / a| * σ⁻¹ - |b|) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      (tendsto_pow_atTop two_ne_zero).comp harg
    refine tendsto_atTop_mono' _ ?_ h2
    filter_upwards [self_mem_nhdsWithin,
      harg.eventually (eventually_ge_atTop (0 : ℝ))] with σ (hσ : 0 < σ) hnonneg
    have habs : |Δ / a| * σ⁻¹ - |b| ≤ |Δ / (a * σ) + b| := by
      have h1 := abs_sub_abs_le_abs_sub ((Δ / a) * σ⁻¹) (-b)
      rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos (inv_pos.mpr hσ)] at h1
      rwa [show Δ / (a * σ) = (Δ / a) * σ⁻¹ by ring]
    calc (|Δ / a| * σ⁻¹ - |b|) ^ 2
        ≤ |Δ / (a * σ) + b| ^ 2 := pow_le_pow_left₀ hnonneg habs 2
      _ = (Δ / (a * σ) + b) ^ 2 := sq_abs _
  have hexp : Tendsto (fun σ : ℝ ↦ Real.exp (-((Δ / (a * σ) + b) ^ 2) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hneg : Tendsto (fun σ : ℝ ↦ -((Δ / (a * σ) + b) ^ 2 / 2))
        (nhdsWithin 0 (Set.Ioi 0)) atBot :=
      tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const two_pos)
    exact hneg.congr fun σ ↦ by ring
  have hmul := hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [mul_zero] at hmul
  refine hmul.congr fun σ ↦ ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, neg_div]

/-- Dominant-component Fisher integral limit for 1D Gaussian location-scale mixtures: for distinct
locations $\mu_0, \dots, \mu_{N-1}$, positive weights $p_k > 0$, and positive scale multipliers
$s_k > 0$, the pairwise Fisher integrand $\rho_a \rho_b / \sum_k p_k \rho_k$ converges in integral
as $\sigma \to 0^+$ to $p_a^{-1}$ on the diagonal $a = b$ and to $0$ off the diagonal $a \ne b$. -/
theorem tendsto_integral_gaussianPDFReal_mul_div_mixturePDF {N : ℕ}
    {μ : Fin N → ℝ} (hμ : Function.Injective μ)
    {p : Fin N → ℝ} (hp : ∀ k, 0 < p k)
    {s : Fin N → ℝ} (hs : ∀ k, 0 < s k)
    (a b : Fin N) :
    Filter.Tendsto
      (fun σ : ℝ ↦
        ∫ x : ℝ,
          gaussianPDFReal (μ a) ⟨(s a * σ) ^ 2, sq_nonneg _⟩ x *
            gaussianPDFReal (μ b) ⟨(s b * σ) ^ 2, sq_nonneg _⟩ x /
            mixturePDF p (fun k x ↦ gaussianPDFReal (μ k) ⟨(s k * σ) ^ 2, sq_nonneg _⟩ x) x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if a = b then (p a)⁻¹ else 0)) := by
  let ρ : ℝ → Fin N → ℝ → ℝ := fun σ k x ↦
    gaussianPDFReal (μ k) ⟨(s k * σ) ^ 2, sq_nonneg (s k * σ)⟩ x
  let term : ℝ → Fin N → ℝ → ℝ := fun σ k u ↦
    (s a / s k) * gaussianPDFReal 0 1 ((μ a - μ k) / (s k * σ) + (s a / s k) * u)
  let g : ℝ → ℝ → ℝ := fun σ u ↦
    gaussianPDFReal 0 1 u * (term σ b u / ∑ k : Fin N, p k * term σ k u)
  let limFun : ℝ → ℝ := fun u ↦ if a = b then (p a)⁻¹ * gaussianPDFReal 0 1 u else 0
  -- Step 1: Rescale each mixture component around μ a
  have hterm_eq : ∀ σ : ℝ, 0 < σ → ∀ (k : Fin N) (u : ℝ),
      (s a * σ) * ρ σ k (μ a + (s a * σ) * u) = term σ k u := by
    intro σ hσ k u
    dsimp only [ρ, term]
    rw [gaussianPDFReal_scale_eq (μ k) (s k) σ (μ a + (s a * σ) * u) (hs k) hσ]
    have harg :
        (μ a + (s a * σ) * u - μ k) / (s k * σ) =
          (μ a - μ k) / (s k * σ) + (s a / s k) * u := by
      have hσ_ne : σ ≠ 0 := hσ.ne'
      have hsk_ne : s k ≠ 0 := (hs k).ne'
      field_simp
      ring
    have hpref : (s a * σ) * (s k * σ)⁻¹ = s a / s k := by
      have hσ_ne : σ ≠ 0 := hσ.ne'
      have hsk_ne : s k ≠ 0 := (hs k).ne'
      field_simp
    rw [harg, ← mul_assoc, hpref]
  have hterm_a (σ u : ℝ) : term σ a u = gaussianPDFReal 0 1 u := by
    dsimp only [term]
    rw [sub_self, zero_div, zero_add, div_self (hs a).ne', one_mul, one_mul]
  have hterm_pos (σ : ℝ) (k : Fin N) (u : ℝ) : 0 < term σ k u :=
    mul_pos (div_pos (hs a) (hs k)) (gaussianPDFReal_pos 0 1 _ one_ne_zero)
  -- Step 2: Change variables x = μ a + (s a * σ) * u in the integral
  have hint_eq : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∫ x : ℝ, ρ σ a x * ρ σ b x / mixturePDF p (ρ σ) x) = ∫ u : ℝ, g σ u := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hsaσ : 0 < s a * σ := mul_pos (hs a) hσ
    rw [integral_affine_scale (fun x ↦ ρ σ a x * ρ σ b x / mixturePDF p (ρ σ) x) (μ a) hsaσ,
      ← integral_const_mul (s a * σ)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    set x : ℝ := μ a + (s a * σ) * u
    have hva : (⟨(s a * σ) ^ 2, sq_nonneg (s a * σ)⟩ : ℝ≥0) ≠ 0 :=
      NNReal.coe_ne_zero.mp (pow_ne_zero 2 hsaσ.ne')
    have hden_pos : 0 < mixturePDF p (ρ σ) x :=
      mixturePDF_pos (fun k ↦ (hp k).le)
        (fun k ↦ gaussianPDFReal_nonneg _ _ _)
        ⟨a, hp a, gaussianPDFReal_pos _ _ _ hva⟩
    have ha_eq : (s a * σ) * ρ σ a x = gaussianPDFReal 0 1 u := by
      rw [hterm_eq σ hσ a u, hterm_a σ u]
    have hden_eq : (s a * σ) * mixturePDF p (ρ σ) x = ∑ k : Fin N, p k * term σ k u := by
      rw [mixturePDF_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hterm_eq σ hσ k u]
      ring
    dsimp only [g]
    rw [← hden_eq, ← hterm_eq σ hσ b u]
    have hden_ne : mixturePDF p (ρ σ) x ≠ 0 := hden_pos.ne'
    calc (s a * σ) * (ρ σ a x * ρ σ b x / mixturePDF p (ρ σ) x)
        = ((s a * σ) * ρ σ a x) * ((s a * σ) * ρ σ b x / ((s a * σ) * mixturePDF p (ρ σ) x)) := by
          field_simp
      _ = gaussianPDFReal 0 1 u *
            ((s a * σ) * ρ σ b x / ((s a * σ) * mixturePDF p (ρ σ) x)) := by
          rw [ha_eq]
  -- Step 3: Establish measurability and an integrable dominating bound
  have hmeas : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), AEStronglyMeasurable (g σ) volume := by
    filter_upwards [self_mem_nhdsWithin] with σ _
    have hcont_term : ∀ k : Fin N, Continuous (fun u : ℝ ↦ term σ k u) := fun k ↦ by
      dsimp only [term]
      fun_prop
    have hcont_den : Continuous (fun u : ℝ ↦ ∑ k : Fin N, p k * term σ k u) :=
      continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (hcont_term k)
    have hcont_g : Continuous (g σ) := by
      refine Continuous.mul (by fun_prop) ((hcont_term b).div hcont_den fun u ↦ ?_)
      exact (Finset.sum_pos (fun k _ ↦ mul_pos (hp k) (hterm_pos σ k u))
        ⟨a, Finset.mem_univ a⟩).ne'
    exact hcont_g.aestronglyMeasurable
  have hbound : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᵐ u ∂volume,
      ‖g σ u‖ ≤ (p b)⁻¹ * gaussianPDFReal 0 1 u := by
    filter_upwards [self_mem_nhdsWithin] with σ _
    refine ae_of_all _ fun u ↦ ?_
    have htb : 0 < term σ b u := hterm_pos σ b u
    have hsum_ge : p b * term σ b u ≤ ∑ k : Fin N, p k * term σ k u :=
      Finset.single_le_sum (fun k _ ↦ mul_nonneg (hp k).le (hterm_pos σ k u).le)
        (Finset.mem_univ b)
    have hpb_pos : 0 < p b * term σ b u := mul_pos (hp b) htb
    have hsum_pos : 0 < ∑ k : Fin N, p k * term σ k u := hpb_pos.trans_le hsum_ge
    have hratio_le : term σ b u / (∑ k : Fin N, p k * term σ k u) ≤ (p b)⁻¹ := by
      rw [div_le_iff₀ hsum_pos, inv_mul_eq_div, le_div_iff₀ (hp b)]
      linarith
    have hg_nn : 0 ≤ g σ u :=
      mul_nonneg (gaussianPDFReal_nonneg 0 1 u) (div_nonneg htb.le hsum_pos.le)
    rw [Real.norm_of_nonneg hg_nn, mul_comm (p b)⁻¹]
    exact mul_le_mul_of_nonneg_left hratio_le (gaussianPDFReal_nonneg 0 1 u)
  have hbound_int : Integrable (fun u : ℝ ↦ (p b)⁻¹ * gaussianPDFReal 0 1 u) volume :=
    (integrable_gaussianPDFReal 0 1).const_mul (p b)⁻¹
  -- Step 4: Compute the pointwise limit as σ → 0^+
  have hlim : ∀ᵐ u ∂volume,
      Tendsto (fun σ : ℝ ↦ g σ u) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (limFun u)) := by
    refine ae_of_all _ fun u ↦ ?_
    have hterm_lim : ∀ k : Fin N,
        Tendsto (fun σ : ℝ ↦ term σ k u) (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (if k = a then gaussianPDFReal 0 1 u else 0)) := by
      intro k
      by_cases hka : k = a
      · subst hka
        simp only [↓reduceIte]
        exact tendsto_const_nhds.congr fun σ ↦ (hterm_a σ u).symm
      · simp only [hka, ↓reduceIte]
        have hΔ : μ a - μ k ≠ 0 := sub_ne_zero.mpr fun h ↦ hka (hμ h).symm
        have ht := (tendsto_gaussianPDFReal_off_diag (b := (s a / s k) * u) hΔ (hs k)).const_mul
          (s a / s k)
        rwa [mul_zero] at ht
    have hden_lim :
        Tendsto (fun σ : ℝ ↦ ∑ k : Fin N, p k * term σ k u) (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (p a * gaussianPDFReal 0 1 u)) := by
      have hsum := tendsto_finsetSum Finset.univ fun k _ ↦ (hterm_lim k).const_mul (p k)
      have hsum_eq :
          (∑ k : Fin N, p k * (if k = a then gaussianPDFReal 0 1 u else 0)) =
            p a * gaussianPDFReal 0 1 u := by
        simp [mul_ite]
      rwa [hsum_eq] at hsum
    have hden_ne : p a * gaussianPDFReal 0 1 u ≠ 0 :=
      (mul_pos (hp a) (gaussianPDFReal_pos 0 1 u one_ne_zero)).ne'
    have hquot := (hterm_lim b).div hden_lim hden_ne
    have hg_lim := hquot.const_mul (gaussianPDFReal 0 1 u)
    have hlim_eq :
        gaussianPDFReal 0 1 u *
            ((if b = a then gaussianPDFReal 0 1 u else 0) / (p a * gaussianPDFReal 0 1 u)) =
          limFun u := by
      dsimp only [limFun]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        have hφ_ne : gaussianPDFReal 0 1 u ≠ 0 := (gaussianPDFReal_pos 0 1 u one_ne_zero).ne'
        field_simp
      · have hba : b ≠ a := Ne.symm hab
        simp only [hab, hba, ↓reduceIte, zero_div, mul_zero]
    rwa [hlim_eq] at hg_lim
  -- Step 5: Apply Dominated Convergence and evaluate the limit integral
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ (p b)⁻¹ * gaussianPDFReal 0 1 u) hmeas hbound hbound_int hlim
  have hint_lim : ∫ u : ℝ, limFun u = if a = b then (p a)⁻¹ else 0 := by
    by_cases hab : a = b
    · simp only [limFun, hab, ↓reduceIte]
      rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
    · simp only [limFun, hab, ↓reduceIte, integral_zero]
  rw [hint_lim] at hdct
  exact hdct.congr' (hint_eq.mono fun σ h ↦ h.symm)

end InformationTheory

end
