module

public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Finite Element Orthonormal $L^2$-Projection Stability and Polynomial Inverse Inequalities

This module establishes two core finite-element analytical estimates on canonical Mathlib and
PaperLib carriers:

1. **Uniform $L^\infty$-stability of orthonormal $L^2$-projections**: for a finite family
   `b : ι → E → ℝ` of $L^2$-normalized functions on a cell `K` satisfying the inverse-type
   pointwise scaling bound `|b i x| ≤ C_b * (Real.sqrt (μ.real K))⁻¹`, the projection
   `FiniteElement.orthonormalProjFun b μ K ρ` satisfies the $L^\infty$-stability estimate
   `|orthonormalProjFun b μ K ρ x| ≤ (Fintype.card ι : ℝ) * C_b * M_ρ`. When `b` is pushed
   forward from a reference basis on `KHat` along an invertible affine map `A : E ≃ᵃ[ℝ] E` via
   `FiniteElement.affineScaledBasis`, orthonormality is preserved and the stability constant is
   completely independent of `A` and the cell diameter.
2. **Finite-dimensional polynomial gradient and $L^\infty$–$L^1$ inverse inequalities**: on any
   finite-dimensional real normed space `E` and compact reference cell `KHat` with nonempty
   interior, a polynomial function `p ∈ Module.polyFunSubmodule E k` vanishing on `KHat` vanishes
   identically, yielding reference gradient and $L^\infty$–$L^1$ inverse estimates
   `‖fderiv ℝ p u‖ ≤ C_ref * supNormOn KHat p` and `supNormOn KHat p ≤ C_L1 * ∫ u in KHat, |p u| ∂μ`
   by compactness on the finite-dimensional polynomial space. Under any invertible affine
   pushforward `A : E ≃ᵃ[ℝ] E` (and homothetic rescaling `u ↦ x₀ + h • u`), change of variables and
   the chain rule yield the affine-invariant cell $L^\infty$–$L^1$ stability inequality
   `|q y - c| ≤ C_inv * (μ.real (A '' KHat))⁻¹ * ∫ x in A '' KHat, |q x - c| ∂μ` and gradient
   inverse scaling `C_ref * h⁻¹ * supNormOn ...`, together with a concrete
   `FiniteElement.HasPolynomialInverseInequality` realization on `C(K, ℝ)` and a sharpness witness
   on `[0, h]`.

## Main declarations

* `FiniteElement.orthonormalProjFun`, `FiniteElement.orthonormalProjFunLM`,
  `FiniteElement.orthonormalProjFun_basis`, `FiniteElement.abs_setIntegral_mul_le_sqrt_measureReal`,
  `FiniteElement.abs_orthonormalProjFun_le`: orthonormal $L^2$-projection operator and uniform
  $L^\infty$-stability bound.
* `FiniteElement.affineScaledBasis`, `FiniteElement.setIntegral_affineScaledBasis_mul`,
  `FiniteElement.setIntegral_affineScaledBasis_sq`,
  `FiniteElement.abs_orthonormalProjFun_affineScaledBasis_le`: affine pushforward of a reference
  orthonormal basis with transformation-independent $L^\infty$-stability constant.
* `FiniteElement.supNormOn`, `FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule`,
  `FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule`,
  `FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero`,
  `FiniteElement.exists_fderiv_norm_le_supNormOn_polyFunSubmodule`,
  `FiniteElement.exists_fderiv_norm_le_supNormOn_polyFunSubmodule_affine`,
  `FiniteElement.homothetyAffineEquiv`,
  `FiniteElement.exists_fderiv_norm_le_supNormOn_polyFunSubmodule_scale`,
  `FiniteElement.exists_supNormOn_le_integral_abs_polyFunSubmodule`,
  `FiniteElement.exists_supNormOn_le_integral_abs_polyFunSubmodule_affine`: supremum seminorm,
  identity principle for `Module.polyFunSubmodule`, reference gradient and $L^\infty$–$L^1$
  polynomial inverse inequalities, and affine / homothetic scaling.
* `FiniteElement.polyFunRestrictLM`, `FiniteElement.polyFunFDerivRestrictLM`,
  `FiniteElement.polyFunContinuousSubmodule`, `FiniteElement.polyFunGradLM`,
  `FiniteElement.exists_hasPolynomialInverseInequality_polyFunContinuousSubmodule`: concrete
  `HasPolynomialInverseInequality` realization on `C(K, ℝ)` for homothetically scaled cells.
* `FiniteElement.exists_orthonormalProjFun_affine_witness`,
  `FiniteElement.exists_polyFunSubmodule_inverse_sharpness_witness`: non-vacuity and sharpness
  witnesses on `[Nontrivial]` bases showing `h⁻¹` scaling is essential.
-/

@[expose] public section

namespace FiniteElement

open MeasureTheory Set

/-! ### 1. Orthonormal $L^2$-Projection and Uniform $L^\infty$-Stability -/

section OrthonormalProjection

variable {E ι : Type*} [MeasurableSpace E] [Fintype ι]

/-- Pointwise evaluation of the $L^2$-projection onto the span of an orthonormal family
`b : ι → E → ℝ` on a cell `K` with respect to a measure `μ`:
`x ↦ ∑ i, (∫ y in K, ρ y * b i y ∂μ) * b i x`. -/
noncomputable def orthonormalProjFun (b : ι → E → ℝ) (μ : Measure E) (K : Set E)
    (ρ : E → ℝ) (x : E) : ℝ :=
  ∑ i : ι, (∫ y in K, ρ y * b i y ∂μ) * b i x

theorem orthonormalProjFun_def (b : ι → E → ℝ) (μ : Measure E) (K : Set E)
    (ρ : E → ℝ) :
    orthonormalProjFun b μ K ρ = fun x ↦ ∑ i : ι, (∫ y in K, ρ y * b i y ∂μ) * b i x := rfl

@[simp, grind =]
theorem orthonormalProjFun_apply (b : ι → E → ℝ) (μ : Measure E) (K : Set E)
    (ρ : E → ℝ) (x : E) :
    orthonormalProjFun b μ K ρ x = ∑ i : ι, (∫ y in K, ρ y * b i y ∂μ) * b i x := rfl

@[simp]
theorem orthonormalProjFun_zero (b : ι → E → ℝ) (μ : Measure E) (K : Set E) :
    orthonormalProjFun b μ K 0 = 0 := by
  ext x; simp [orthonormalProjFun_apply]

theorem orthonormalProjFun_smul (b : ι → E → ℝ) (μ : Measure E) (K : Set E)
    (c : ℝ) (ρ : E → ℝ) :
    orthonormalProjFun b μ K (c • ρ) = c • orthonormalProjFun b μ K ρ := by
  ext x
  simp only [orthonormalProjFun_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : (fun y ↦ c * ρ y * b i y) = fun y ↦ c * (ρ y * b i y) := by
    ext y; ring
  rw [hmul, integral_const_mul, mul_assoc]

theorem orthonormalProjFun_add (b : ι → E → ℝ) (μ : Measure E) (K : Set E)
    {ρ₁ ρ₂ : E → ℝ}
    (h₁ : ∀ i : ι, IntegrableOn (fun y ↦ ρ₁ y * b i y) K μ)
    (h₂ : ∀ i : ι, IntegrableOn (fun y ↦ ρ₂ y * b i y) K μ) :
    orthonormalProjFun b μ K (ρ₁ + ρ₂) =
      orthonormalProjFun b μ K ρ₁ + orthonormalProjFun b μ K ρ₂ := by
  ext x
  simp only [orthonormalProjFun_apply, Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_add (h₁ i) (h₂ i), add_mul]

/-- The $L^2$-projection `orthonormalProjFun` as a linear map on the submodule of functions
whose products with each basis function `b i` are integrable on `K`. -/
noncomputable def orthonormalProjFunLM (b : ι → E → ℝ) (μ : Measure E) (K : Set E)
    (V : Submodule ℝ (E → ℝ))
    (hV : ∀ ρ ∈ V, ∀ i : ι, IntegrableOn (fun y ↦ ρ y * b i y) K μ) :
    V →ₗ[ℝ] (E → ℝ) where
  toFun ρ := orthonormalProjFun b μ K ρ.val
  map_add' ρ₁ ρ₂ := orthonormalProjFun_add b μ K (hV ρ₁.val ρ₁.property) (hV ρ₂.val ρ₂.property)
  map_smul' c ρ := by simpa using orthonormalProjFun_smul b μ K c ρ.val

theorem orthonormalProjFunLM_def (b : ι → E → ℝ) (μ : Measure E) (K : Set E)
    (V : Submodule ℝ (E → ℝ))
    (hV : ∀ ρ ∈ V, ∀ i : ι, IntegrableOn (fun y ↦ ρ y * b i y) K μ) (ρ : V) :
    orthonormalProjFunLM b μ K V hV ρ = orthonormalProjFun b μ K ρ.val := rfl

@[simp, grind =]
theorem orthonormalProjFunLM_apply (b : ι → E → ℝ) (μ : Measure E) (K : Set E)
    (V : Submodule ℝ (E → ℝ))
    (hV : ∀ ρ ∈ V, ∀ i : ι, IntegrableOn (fun y ↦ ρ y * b i y) K μ) (ρ : V) (x : E) :
    orthonormalProjFunLM b μ K V hV ρ x = orthonormalProjFun b μ K ρ.val x := rfl

/-- On an orthonormal family `b` on `K`, `orthonormalProjFun` reproduces each basis function `b j`.
-/
theorem orthonormalProjFun_basis (b : ι → E → ℝ) (μ : Measure E) (K : Set E)
    (hdiag : ∀ i : ι, ∫ y in K, b i y * b i y ∂μ = 1)
    (hoff : ∀ i j : ι, i ≠ j → ∫ y in K, b i y * b j y ∂μ = 0) (j : ι) :
    orthonormalProjFun b μ K (b j) = b j := by
  classical
  ext x
  rw [orthonormalProjFun_apply]
  have hterm : ∀ i : ι, (∫ y in K, b j y * b i y ∂μ) * b i x = if i = j then b j x else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · simp [hij, hoff j i (Ne.symm hij)]
  simp_rw [hterm]
  simp

private lemma setIntegral_abs_le_sqrt_measureReal_mul_sqrt_sq {μ : Measure E} {K : Set E}
    (hK_fin : μ K ≠ ⊤) {g : E → ℝ} (hg_sq : IntegrableOn (fun y ↦ (g y) ^ 2) K μ)
    (hg_int : IntegrableOn g K μ) :
    ∫ y in K, |g y| ∂μ ≤ Real.sqrt (μ.real K) * Real.sqrt (∫ y in K, (g y) ^ 2 ∂μ) := by
  have _ : IsFiniteMeasure (μ.restrict K) := ⟨by simp [lt_top_iff_ne_top.mpr hK_fin]⟩
  have hmeas_nonneg : 0 ≤ μ.real K := measureReal_nonneg
  have hsq_nonneg : 0 ≤ ∫ y in K, (g y) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have habs_int : IntegrableOn (fun y ↦ |g y|) K μ := hg_int.norm
  have hdisc : ∀ t : ℝ, 0 ≤ t ^ 2 * μ.real K - 2 * t * (∫ y in K, |g y| ∂μ) +
      ∫ y in K, (g y) ^ 2 ∂μ := by
    intro t
    have hnonneg : 0 ≤ ∫ y in K, (t - |g y|) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun y ↦ (t - |g y|) ^ 2) =
        fun y ↦ (t ^ 2 - 2 * t * |g y|) + (g y) ^ 2 := by
      ext y; rw [sub_sq, sq_abs]
    rw [hexp] at hnonneg
    have h1 : IntegrableOn (fun _ : E ↦ t ^ 2) K μ := integrableOn_const hK_fin
    have h2 : IntegrableOn (fun y ↦ 2 * t * |g y|) K μ := habs_int.const_mul (2 * t)
    have hsub : ∫ y in K, (t ^ 2 - 2 * t * |g y|) ∂μ =
        t ^ 2 * μ.real K - 2 * t * ∫ y in K, |g y| ∂μ := by
      rw [integral_sub h1 h2, setIntegral_const, smul_eq_mul, integral_const_mul,
        mul_comm (μ.real K)]
    have hadd : ∫ y in K, ((t ^ 2 - 2 * t * |g y|) + (g y) ^ 2) ∂μ =
        (∫ y in K, (t ^ 2 - 2 * t * |g y|) ∂μ) + ∫ y in K, (g y) ^ 2 ∂μ :=
      integral_add (h1.sub h2) hg_sq
    linarith
  have hsq_le : (∫ y in K, |g y| ∂μ) ^ 2 ≤ μ.real K * ∫ y in K, (g y) ^ 2 ∂μ := by
    by_cases hμ0 : μ.real K = 0
    · have h0 : μ K = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hμ0
        exact hμ0.resolve_right hK_fin
      simp [h0, hμ0]
    · have hμpos : 0 < μ.real K := lt_of_le_of_ne hmeas_nonneg (Ne.symm hμ0)
      have hval := hdisc ((∫ y in K, |g y| ∂μ) / μ.real K)
      have hmul := mul_nonneg hμpos.le hval
      have hsimp : μ.real K * (((∫ y in K, |g y| ∂μ) / μ.real K) ^ 2 * μ.real K -
          2 * ((∫ y in K, |g y| ∂μ) / μ.real K) * (∫ y in K, |g y| ∂μ) +
          ∫ y in K, (g y) ^ 2 ∂μ) =
          μ.real K * ∫ y in K, (g y) ^ 2 ∂μ - (∫ y in K, |g y| ∂μ) ^ 2 := by
        field_simp [hμpos.ne']
        ring
      linarith
  have hnonneg_rhs : 0 ≤ Real.sqrt (μ.real K) * Real.sqrt (∫ y in K, (g y) ^ 2 ∂μ) := by
    positivity
  refine le_of_sq_le_sq ?_ hnonneg_rhs
  rw [mul_pow, Real.sq_sqrt hmeas_nonneg, Real.sq_sqrt hsq_nonneg]
  exact hsq_le

/-- Cauchy–Schwarz bound for an $L^2$-normalized function `g` paired with a bounded function `ρ`
on a finite-measure set `K`: `|∫ y in K, ρ y * g y ∂μ| ≤ M_ρ * Real.sqrt (μ.real K)`. -/
theorem abs_setIntegral_mul_le_sqrt_measureReal {μ : Measure E} {K : Set E}
    (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ⊤)
    {g ρ : E → ℝ} (hg_sq : IntegrableOn (fun y ↦ (g y) ^ 2) K μ)
    (hg_int : IntegrableOn g K μ) (hg_norm : ∫ y in K, (g y) ^ 2 ∂μ = 1)
    {M_ρ : ℝ} (hM_ρ : 0 ≤ M_ρ) (hρ_bound : ∀ y ∈ K, |ρ y| ≤ M_ρ) :
    |∫ y in K, ρ y * g y ∂μ| ≤ M_ρ * Real.sqrt (μ.real K) := by
  have habs_le : |∫ y in K, ρ y * g y ∂μ| ≤ ∫ y in K, |ρ y * g y| ∂μ :=
    abs_integral_le_integral_abs
  have hdom : ∫ y in K, |ρ y * g y| ∂μ ≤ ∫ y in K, M_ρ * |g y| ∂μ := by
    by_cases hint : IntegrableOn (fun y ↦ |ρ y * g y|) K μ
    · refine setIntegral_mono_on hint (hg_int.norm.const_mul M_ρ) hK_meas fun y hy ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hρ_bound y hy) (abs_nonneg _)
    · rw [integral_undef hint]
      exact integral_nonneg fun y ↦ mul_nonneg hM_ρ (abs_nonneg _)
  have hcs := setIntegral_abs_le_sqrt_measureReal_mul_sqrt_sq hK_fin hg_sq hg_int
  rw [hg_norm, Real.sqrt_one, mul_one] at hcs
  calc |∫ y in K, ρ y * g y ∂μ|
    _ ≤ ∫ y in K, |ρ y * g y| ∂μ := habs_le
    _ ≤ ∫ y in K, M_ρ * |g y| ∂μ := hdom
    _ = M_ρ * ∫ y in K, |g y| ∂μ := integral_const_mul M_ρ _
    _ ≤ M_ρ * Real.sqrt (μ.real K) := mul_le_mul_of_nonneg_left hcs hM_ρ

/-- **Uniform $L^\infty$-stability of orthonormal $L^2$-projection**: if `b : ι → E → ℝ` is a
finite family of $L^2$-normalized functions on a measurable cell `K` with `0 < μ.real K`
(`μ K ≠ ⊤`) satisfying `|b i x| ≤ C_b * (Real.sqrt (μ.real K))⁻¹` on `K`, then for every function
`ρ` bounded by `M_ρ ≥ 0` on `K`,
`|orthonormalProjFun b μ K ρ x| ≤ (Fintype.card ι : ℝ) * C_b * M_ρ` for all `x ∈ K`. -/
theorem abs_orthonormalProjFun_le {b : ι → E → ℝ} {μ : Measure E} {K : Set E}
    (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ⊤) (hK_pos : 0 < μ.real K)
    (hb_sq : ∀ i : ι, IntegrableOn (fun y ↦ (b i y) ^ 2) K μ)
    (hb_int : ∀ i : ι, IntegrableOn (b i) K μ)
    (hb_norm : ∀ i : ι, ∫ y in K, (b i y) ^ 2 ∂μ = 1)
    {C_b : ℝ} (hb_bound : ∀ i : ι, ∀ x ∈ K, |b i x| ≤ C_b * (Real.sqrt (μ.real K))⁻¹)
    {ρ : E → ℝ} {M_ρ : ℝ} (hM_ρ : 0 ≤ M_ρ) (hρ_bound : ∀ y ∈ K, |ρ y| ≤ M_ρ)
    {x : E} (hx : x ∈ K) :
    |orthonormalProjFun b μ K ρ x| ≤ (Fintype.card ι : ℝ) * C_b * M_ρ := by
  have hsqrt_pos : 0 < Real.sqrt (μ.real K) := Real.sqrt_pos.mpr hK_pos
  rw [orthonormalProjFun_apply]
  calc |∑ i : ι, (∫ y in K, ρ y * b i y ∂μ) * b i x|
    _ ≤ ∑ i : ι, |(∫ y in K, ρ y * b i y ∂μ) * b i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, C_b * M_ρ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      have hcoeff := abs_setIntegral_mul_le_sqrt_measureReal hK_meas hK_fin
        (hb_sq i) (hb_int i) (hb_norm i) hM_ρ hρ_bound
      have hbi := hb_bound i x hx
      have hmul := mul_le_mul hcoeff hbi (abs_nonneg _) (by positivity)
      have hcancel : M_ρ * Real.sqrt (μ.real K) * (C_b * (Real.sqrt (μ.real K))⁻¹) =
          C_b * M_ρ := by
        field_simp [hsqrt_pos.ne']
      linarith
    _ = (Fintype.card ι : ℝ) * C_b * M_ρ := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end OrthonormalProjection

/-! ### 2. Affine Pushforward of Reference Orthonormal Bases -/

section AffineScaledBasisDefs

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- Pushforward of a reference family `bHat : ι → E → ℝ` along an invertible affine equivalence
`A : E ≃ᵃ[ℝ] E`, scaled by `|det A.linear|^{-1/2}` so that $L^2$-inner products are preserved
under Lebesgue/Haar measure. -/
noncomputable def affineScaledBasis (A : E ≃ᵃ[ℝ] E) (bHat : ι → E → ℝ) (i : ι) (x : E) : ℝ :=
  (Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ * bHat i (A.symm x)

theorem affineScaledBasis_def (A : E ≃ᵃ[ℝ] E) (bHat : ι → E → ℝ) (i : ι) :
    affineScaledBasis A bHat i =
      fun x ↦ (Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ * bHat i (A.symm x) := rfl

@[simp, grind =]
theorem affineScaledBasis_apply (A : E ≃ᵃ[ℝ] E) (bHat : ι → E → ℝ) (i : ι) (x : E) :
    affineScaledBasis A bHat i x =
      (Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ * bHat i (A.symm x) := rfl

private lemma det_affineEquiv_linear_ne_zero (A : E ≃ᵃ[ℝ] E) :
    LinearMap.det (A.linear : E →ₗ[ℝ] E) ≠ 0 :=
  (LinearEquiv.isUnit_det' A.linear).ne_zero

end AffineScaledBasisDefs

section AffineScaledBasis

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measure_image_affineEquiv (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E ≃ᵃ[ℝ] E) (s : Set E) :
    μ (A '' s) = ENNReal.ofReal |LinearMap.det (A.linear : E →ₗ[ℝ] E)| * μ s := by
  have himg : A '' s = (fun y ↦ -(A 0) + y) ⁻¹' ((A.linear : E →ₗ[ℝ] E) '' s) := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u, hu, ?_⟩
      have hv := A.map_vadd (0 : E) u
      rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
      change A.linear u = -(A 0) + A u
      rw [hv]; abel
    · rintro ⟨u, hu, hzu⟩
      refine ⟨u, hu, ?_⟩
      have hv := A.map_vadd (0 : E) u
      rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
      change A.linear u = -(A 0) + z at hzu
      rw [hv]
      have : A 0 + A.linear u = A 0 + (-(A 0) + z) := congrArg (A 0 + ·) hzu
      simpa [add_comm] using this
  rw [himg, measure_preimage_add, μ.addHaar_image_linearMap]

private lemma measureReal_image_affineEquiv (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E ≃ᵃ[ℝ] E) (s : Set E) :
    μ.real (A '' s) = |LinearMap.det (A.linear : E →ₗ[ℝ] E)| * μ.real s := by
  rw [Measure.real, measure_image_affineEquiv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), Measure.real]

private lemma setIntegral_image_affineEquiv (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E ≃ᵃ[ℝ] E) {s : Set E} (hs : MeasurableSet s) (g : E → ℝ) :
    ∫ x in A '' s, g x ∂μ =
      |LinearMap.det (A.linear : E →ₗ[ℝ] E)| * ∫ u in s, g (A u) ∂μ := by
  let Ac : E →ᴬ[ℝ] E := A.toContinuousAffineEquiv.toContinuousAffineMap
  have hAc : (Ac : E → E) = A := rfl
  have hf' : ∀ u ∈ s, HasFDerivWithinAt (A : E → E) Ac.contLinear s u := fun u _ ↦ by
    simpa [hAc] using (Ac.hasFDerivWithinAt (s := s) (x := u))
  have hdet : Ac.contLinear.det = LinearMap.det (A.linear : E →ₗ[ℝ] E) := rfl
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul μ hs hf' A.injective.injOn g]
  simp_rw [hdet, smul_eq_mul]
  rw [integral_const_mul]

private lemma integrableOn_comp_affineEquiv_symm (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E ≃ᵃ[ℝ] E) {s : Set E} (hs : MeasurableSet s) {g : E → ℝ}
    (hg : IntegrableOn g s μ) :
    IntegrableOn (fun x ↦ g (A.symm x)) (A '' s) μ := by
  let Ac : E →ᴬ[ℝ] E := A.toContinuousAffineEquiv.toContinuousAffineMap
  have hAe : AEMeasurable (fun x ↦ g (A.symm x)) (μ.restrict (A '' s)) := by
    have hcont : Continuous (A.symm : E → E) := A.symm.continuous_of_finiteDimensional
    have hqmp : QuasiMeasurePreserving (A.symm : E → E) (μ.restrict (A '' s))
        (μ.restrict s) := by
      refine ⟨hcont.aemeasurable, ?_⟩
      refine Measure.AbsolutelyContinuous.mk fun t ht h0 ↦ ?_
      rw [Measure.map_apply hcont.measurable ht, Measure.restrict_apply (hcont.measurable ht)]
      rw [Measure.restrict_apply ht] at h0
      have hpre : (A.symm ⁻¹' t) ∩ (A '' s) = A '' (t ∩ s) := by
        ext x
        constructor
        · rintro ⟨hx1, u, hu, rfl⟩
          exact ⟨u, ⟨by simpa using hx1, hu⟩, rfl⟩
        · rintro ⟨u, ⟨hut, hus⟩, rfl⟩
          exact ⟨by simpa using hut, u, hus, rfl⟩
      rw [hpre, measure_image_affineEquiv, h0, mul_zero]
    exact hg.aemeasurable.comp_quasiMeasurePreserving hqmp
  refine ⟨hAe.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hlin : ∫⁻ x in A '' s, ‖g (A.symm x)‖ₑ ∂μ =
      ENNReal.ofReal |LinearMap.det (A.linear : E →ₗ[ℝ] E)| * ∫⁻ u in s, ‖g u‖ₑ ∂μ := by
    have hf' : ∀ u ∈ s, HasFDerivWithinAt (A : E → E) Ac.contLinear s u := fun u _ ↦
      Ac.hasFDerivWithinAt
    have hdet : Ac.contLinear.det = LinearMap.det (A.linear : E →ₗ[ℝ] E) := rfl
    rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hf' A.injective.injOn
      (fun x ↦ ‖g (A.symm x)‖ₑ)]
    simp_rw [hdet, AffineEquiv.symm_apply_apply]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hlin]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2

/-- Affine pushforward `affineScaledBasis` preserves all $L^2$-inner products between basis
functions under any additive Haar measure `μ` (in particular Lebesgue measure `volume`). -/
theorem setIntegral_affineScaledBasis_mul (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E ≃ᵃ[ℝ] E) {KHat : Set E} (hKHat : MeasurableSet KHat)
    (bHat : ι → E → ℝ) (i j : ι) :
    ∫ x in A '' KHat, affineScaledBasis A bHat i x * affineScaledBasis A bHat j x ∂μ =
      ∫ u in KHat, bHat i u * bHat j u ∂μ := by
  have hdet_pos : 0 < |LinearMap.det (A.linear : E →ₗ[ℝ] E)| :=
    abs_pos.mpr (det_affineEquiv_linear_ne_zero A)
  rw [setIntegral_image_affineEquiv μ A hKHat]
  simp_rw [affineScaledBasis_apply, AffineEquiv.symm_apply_apply]
  have hpull : (fun u ↦
      (Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ * bHat i u *
        ((Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ * bHat j u)) =
      fun u ↦ (|LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ * (bHat i u * bHat j u) := by
    ext u
    have hsq : (Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ *
        (Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ =
        (|LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hdet_pos.le]
    calc (Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ * bHat i u *
          ((Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ * bHat j u)
      _ = ((Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ *
            (Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹) *
            (bHat i u * bHat j u) := by ring
      _ = (|LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ * (bHat i u * bHat j u) := by rw [hsq]
  rw [hpull, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hdet_pos.ne', one_mul]

/-- Affine pushforward `affineScaledBasis` preserves the $L^2$-norm squared of each basis
function. -/
theorem setIntegral_affineScaledBasis_sq (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E ≃ᵃ[ℝ] E) {KHat : Set E} (hKHat : MeasurableSet KHat)
    (bHat : ι → E → ℝ) (i : ι) :
    ∫ x in A '' KHat, (affineScaledBasis A bHat i x) ^ 2 ∂μ =
      ∫ u in KHat, (bHat i u) ^ 2 ∂μ := by
  simpa [sq] using setIntegral_affineScaledBasis_mul μ A hKHat bHat i i

/-- **Transformation-independent $L^\infty$-stability of $L^2$-projection**: for any reference
cell `KHat` of positive finite Haar measure, any $L^2$-normalized bounded reference family
`bHat : ι → E → ℝ` (`|bHat i u| ≤ B`), and any invertible affine map `A : E ≃ᵃ[ℝ] E`, the
orthonormal projection on `K = A '' KHat` satisfies
`|orthonormalProjFun (affineScaledBasis A bHat) μ (A '' KHat) ρ x| ≤
  (Fintype.card ι : ℝ) * (B * Real.sqrt (μ.real KHat)) * M_ρ`
with constant completely independent of `A` (and hence of cell diameter `h`). -/
theorem abs_orthonormalProjFun_affineScaledBasis_le [Fintype ι]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E ≃ᵃ[ℝ] E) {KHat : Set E} (hKHat_meas : MeasurableSet KHat)
    (hKHat_fin : μ KHat ≠ ⊤) (hKHat_pos : 0 < μ.real KHat)
    {bHat : ι → E → ℝ}
    (hbHat_sq : ∀ i : ι, IntegrableOn (fun u ↦ (bHat i u) ^ 2) KHat μ)
    (hbHat_int : ∀ i : ι, IntegrableOn (bHat i) KHat μ)
    (hbHat_norm : ∀ i : ι, ∫ u in KHat, (bHat i u) ^ 2 ∂μ = 1)
    {B : ℝ} (hbHat_bound : ∀ i : ι, ∀ u ∈ KHat, |bHat i u| ≤ B)
    {ρ : E → ℝ} {M_ρ : ℝ} (hM_ρ : 0 ≤ M_ρ) (hρ_bound : ∀ y ∈ A '' KHat, |ρ y| ≤ M_ρ)
    {x : E} (hx : x ∈ A '' KHat) :
    |orthonormalProjFun (affineScaledBasis A bHat) μ (A '' KHat) ρ x| ≤
      (Fintype.card ι : ℝ) * (B * Real.sqrt (μ.real KHat)) * M_ρ := by
  have hdet_pos : 0 < |LinearMap.det (A.linear : E →ₗ[ℝ] E)| :=
    abs_pos.mpr (det_affineEquiv_linear_ne_zero A)
  have hK_meas : MeasurableSet (A '' KHat) :=
    (A.toContinuousAffineEquiv.toHomeomorph).measurableEmbedding.measurableSet_image.mpr hKHat_meas
  have hK_fin : μ (A '' KHat) ≠ ⊤ := by
    rw [measure_image_affineEquiv]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKHat_fin
  have hK_real : μ.real (A '' KHat) = |LinearMap.det (A.linear : E →ₗ[ℝ] E)| * μ.real KHat :=
    measureReal_image_affineEquiv μ A KHat
  have hK_pos : 0 < μ.real (A '' KHat) := by rw [hK_real]; positivity
  have hb_int : ∀ i : ι, IntegrableOn (affineScaledBasis A bHat i) (A '' KHat) μ := fun i ↦
    (integrableOn_comp_affineEquiv_symm μ A hKHat_meas (hbHat_int i)).const_mul _
  have hb_sq : ∀ i : ι, IntegrableOn (fun y ↦ (affineScaledBasis A bHat i y) ^ 2)
      (A '' KHat) μ := by
    intro i
    have hfun : (fun y ↦ (affineScaledBasis A bHat i y) ^ 2) =
        fun y ↦ ((Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹) ^ 2 *
          (bHat i (A.symm y)) ^ 2 := by
      ext y; rw [affineScaledBasis_apply, mul_pow]
    rw [hfun]
    exact (integrableOn_comp_affineEquiv_symm μ A hKHat_meas (hbHat_sq i)).const_mul _
  have hb_norm : ∀ i : ι, ∫ y in A '' KHat, (affineScaledBasis A bHat i y) ^ 2 ∂μ = 1 :=
    fun i ↦ by rw [setIntegral_affineScaledBasis_sq μ A hKHat_meas, hbHat_norm i]
  have hb_bound : ∀ i : ι, ∀ y ∈ A '' KHat,
      |affineScaledBasis A bHat i y| ≤
        (B * Real.sqrt (μ.real KHat)) * (Real.sqrt (μ.real (A '' KHat)))⁻¹ := by
    rintro i y ⟨u, hu, rfl⟩
    rw [affineScaledBasis_apply, AffineEquiv.symm_apply_apply, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hK_real,
      Real.sqrt_mul hdet_pos.le, mul_inv]
    have hsqrt_khat_pos : 0 < Real.sqrt (μ.real KHat) := Real.sqrt_pos.mpr hKHat_pos
    have hrhs : B * Real.sqrt (μ.real KHat) *
        ((Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ *
          (Real.sqrt (μ.real KHat))⁻¹) =
        (Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ * B := by
      field_simp [hsqrt_khat_pos.ne']
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left (hbHat_bound i u hu) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  exact abs_orthonormalProjFun_le hK_meas hK_fin hK_pos hb_sq hb_int hb_norm hb_bound
    hM_ρ hρ_bound hx

end AffineScaledBasis

/-! ### 3. Supremum Seminorm and Polynomial Gradient Inverse Inequality -/

section SupNormOn

variable {E : Type*}

/-- Supremum of `|f x|` over a subset `K : Set E`: `sSup ((fun x ↦ |f x|) '' K)`. -/
noncomputable def supNormOn (K : Set E) (f : E → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' K)

theorem supNormOn_def (K : Set E) (f : E → ℝ) :
    supNormOn K f = sSup ((fun x ↦ |f x|) '' K) := rfl

@[simp]
theorem supNormOn_zero (K : Set E) : supNormOn K 0 = 0 := by
  rw [supNormOn_def]
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · have himg : (fun x ↦ |(0 : E → ℝ) x|) '' K = {0} := by
      ext y
      simp only [Pi.zero_apply, abs_zero, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hy ↦ ⟨x₀, hx₀, hy.symm⟩⟩
    rw [himg, csSup_singleton]

theorem supNormOn_nonneg {K : Set E} (f : E → ℝ) : 0 ≤ supNormOn K f := by
  rw [supNormOn_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _)

theorem abs_apply_le_supNormOn {K : Set E} {f : E → ℝ}
    (hbdd : BddAbove ((fun x ↦ |f x|) '' K)) {x : E} (hx : x ∈ K) :
    |f x| ≤ supNormOn K f :=
  le_csSup hbdd ⟨x, hx, rfl⟩

theorem supNormOn_le_of_forall {K : Set E} (hK : K.Nonempty) {f : E → ℝ} {M : ℝ}
    (hM : ∀ x ∈ K, |f x| ≤ M) : supNormOn K f ≤ M :=
  csSup_le (hK.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

theorem supNormOn_smul (K : Set E) (c : ℝ) (f : E → ℝ) :
    supNormOn K (c • f) = |c| * supNormOn K f := by
  open scoped Pointwise in
  have himg : (fun x ↦ |(c • f) x|) '' K = |c| • ((fun x ↦ |f x|) '' K) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨|f x|, ⟨x, hx, rfl⟩, by simp [abs_mul, smul_eq_mul]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [abs_mul, smul_eq_mul]⟩
  rw [supNormOn_def, supNormOn_def, himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

theorem supNormOn_image_comp {F : Type*} (g : E → F) (K : Set E) (f : F → ℝ) :
    supNormOn (g '' K) f = supNormOn K (f ∘ g) := by
  rw [supNormOn_def, supNormOn_def, Set.image_image]
  rfl

theorem supNormOn_eq_norm_continuousMap [TopologicalSpace E] {K : Set E} [CompactSpace K]
    {g : E → ℝ} (f : C(K, ℝ)) (hg : ∀ x : K, g x.val = f x) :
    supNormOn K g = ‖f‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · have _ : IsEmpty (∅ : Set E) := Set.isEmpty_coe_sort.mpr rfl
    have hf0 : f = 0 := Subsingleton.elim f 0
    subst hf0
    simp [supNormOn_def]
  · have _ : Nonempty K := hK.to_subtype
    apply le_antisymm
    · refine supNormOn_le_of_forall hK fun x hx ↦ ?_
      rw [hg ⟨x, hx⟩]
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩
    · refine (ContinuousMap.norm_le f (supNormOn_nonneg _)).mpr fun x ↦ ?_
      have hbdd : BddAbove ((fun y ↦ |g y|) '' K) := by
        refine ⟨‖f‖, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        change |g y| ≤ ‖f‖
        rw [hg ⟨y, hy⟩]
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩
      have hle := abs_apply_le_supNormOn hbdd x.property
      simpa [hg x, Real.norm_eq_abs] using hle

end SupNormOn

section HomothetyAffineEquiv

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Homothety affine equivalence `u ↦ x₀ + h • u` on `E` for `h ≠ 0`. -/
noncomputable def homothetyAffineEquiv (x₀ : E) {h : ℝ} (hh : h ≠ 0) : E ≃ᵃ[ℝ] E :=
  (LinearEquiv.smulOfNeZero (K := ℝ) (M := E) h hh).toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ x₀)

theorem homothetyAffineEquiv_def (x₀ : E) {h : ℝ} (hh : h ≠ 0) :
    homothetyAffineEquiv x₀ hh =
      (LinearEquiv.smulOfNeZero (K := ℝ) (M := E) h hh).toAffineEquiv.trans
        (AffineEquiv.vaddConst ℝ x₀) := rfl

@[simp, grind =]
theorem homothetyAffineEquiv_apply (x₀ : E) {h : ℝ} (hh : h ≠ 0) (u : E) :
    homothetyAffineEquiv x₀ hh u = x₀ + h • u := by
  simp [homothetyAffineEquiv_def, vadd_eq_add, add_comm]

@[simp, grind =]
theorem homothetyAffineEquiv_symm_apply (x₀ : E) {h : ℝ} (hh : h ≠ 0) (x : E) :
    (homothetyAffineEquiv x₀ hh).symm x = h⁻¹ • (x - x₀) := by
  apply (homothetyAffineEquiv x₀ hh).injective
  rw [AffineEquiv.apply_symm_apply, homothetyAffineEquiv_apply, smul_smul,
    mul_inv_cancel₀ hh, one_smul, add_sub_cancel]

end HomothetyAffineEquiv

section PolynomialInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every polynomial function `f ∈ Module.polyFunSubmodule E k` is real-analytic on all of `E`. -/
theorem analyticOnNhd_of_mem_polyFunSubmodule {k : ℕ} {f : E → ℝ}
    (hf : f ∈ Module.polyFunSubmodule E k) : AnalyticOnNhd ℝ f Set.univ := by
  let e := (Module.finBasis ℝ E).equivFun
  obtain ⟨p, _, hfp⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp hf
  have heq : f = fun x ↦ MvPolynomial.eval (e x) p := funext hfp
  rw [heq]
  exact AnalyticOnNhd.eval_linearMap e.toLinearMap p

/-- Every polynomial function `f ∈ Module.polyFunSubmodule E k` is everywhere Fréchet
differentiable and has a continuous Fréchet derivative `x ↦ fderiv ℝ f x`. -/
theorem differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule {k : ℕ} {f : E → ℝ}
    (hf : f ∈ Module.polyFunSubmodule E k) :
    Differentiable ℝ f ∧ Continuous (fun x ↦ fderiv ℝ f x) := by
  have han : AnalyticOnNhd ℝ f Set.univ := analyticOnNhd_of_mem_polyFunSubmodule hf
  have hcd : ContDiff ℝ (1 : ℕ∞) f := han.contDiff
  exact ⟨hcd.differentiable (by decide), hcd.continuous_fderiv (by decide)⟩

/-- **Identity principle for `Module.polyFunSubmodule E k`**: a polynomial function vanishing on
a subset `K : Set E` with nonempty interior vanishes identically on `E`. -/
theorem polyFunSubmodule_eq_zero_of_eqOn_zero {k : ℕ} {K : Set E}
    (hK : (interior K).Nonempty) {f : E → ℝ} (hf : f ∈ Module.polyFunSubmodule E k)
    (hzero : ∀ x ∈ K, f x = 0) : f = 0 := by
  obtain ⟨x₀, hx₀⟩ := hK
  have hmem : K ∈ nhds x₀ := mem_interior_iff_mem_nhds.mp hx₀
  have hev : f =ᶠ[nhds x₀] (0 : E → ℝ) :=
    Filter.eventually_of_mem hmem fun x hx ↦ hzero x hx
  exact (analyticOnNhd_of_mem_polyFunSubmodule hf).eq_of_eventuallyEq
    analyticOnNhd_const hev

/-- Restriction linear map `Module.polyFunSubmodule E k →ₗ[ℝ] C(K, ℝ)` sending a polynomial
function to its continuous restriction on `K`. -/
noncomputable def polyFunRestrictLM (k : ℕ) (K : Set E) :
    Module.polyFunSubmodule E k →ₗ[ℝ] C(K, ℝ) where
  toFun p := ⟨fun x ↦ p.val x.val,
    (Differentiable.continuous
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p.property).1).comp
      continuous_subtypeVal⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem polyFunRestrictLM_def (k : ℕ) (K : Set E) (p : Module.polyFunSubmodule E k) :
    polyFunRestrictLM k K p = ⟨fun x ↦ p.val x.val,
      (Differentiable.continuous
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p.property).1).comp
        continuous_subtypeVal⟩ := rfl

@[simp, grind =]
theorem polyFunRestrictLM_apply (k : ℕ) (K : Set E) (p : Module.polyFunSubmodule E k) (x : K) :
    polyFunRestrictLM k K p x = p.val x.val := rfl

/-- Fréchet-derivative restriction linear map
`Module.polyFunSubmodule E k →ₗ[ℝ] C(K, E →L[ℝ] ℝ)` sending a polynomial function to the
continuous restriction of `fderiv ℝ p` on `K`. -/
noncomputable def polyFunFDerivRestrictLM (k : ℕ) (K : Set E) :
    Module.polyFunSubmodule E k →ₗ[ℝ] C(K, E →L[ℝ] ℝ) where
  toFun p := ⟨fun x ↦ fderiv ℝ p.val x.val,
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p.property).2.comp
      continuous_subtypeVal⟩
  map_add' p q := by
    ext x v
    have hp := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p.property).1 x.val
    have hq := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule q.property).1 x.val
    change fderiv ℝ (p.val + q.val) x.val v = fderiv ℝ p.val x.val v + fderiv ℝ q.val x.val v
    rw [fderiv_add hp hq, add_apply]
  map_smul' c p := by
    ext x v
    have hp := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p.property).1 x.val
    change fderiv ℝ (c • p.val) x.val v = c • fderiv ℝ p.val x.val v
    rw [fderiv_const_smul hp, smul_apply]

@[simp, grind =]
theorem polyFunFDerivRestrictLM_apply (k : ℕ) (K : Set E) (p : Module.polyFunSubmodule E k)
    (x : K) : polyFunFDerivRestrictLM k K p x = fderiv ℝ p.val x.val := rfl

private lemma supNormOn_eq_norm_polyFunRestrictLM {k : ℕ} {KHat : Set E} [CompactSpace KHat]
    (p : Module.polyFunSubmodule E k) :
    supNormOn KHat p.val = ‖polyFunRestrictLM k KHat p‖ :=
  supNormOn_eq_norm_continuousMap (polyFunRestrictLM k KHat p) fun _ ↦ rfl

/-- **Reference polynomial gradient inverse inequality**: on any finite-dimensional real normed
space `E`, degree `k : ℕ`, and compact reference cell `KHat` with nonempty interior, there exists
a constant `C_ref ≥ 0` such that for every `p ∈ Module.polyFunSubmodule E k` and every `u ∈ KHat`,
`‖fderiv ℝ p u‖ ≤ C_ref * supNormOn KHat p`. -/
theorem exists_fderiv_norm_le_supNormOn_polyFunSubmodule (k : ℕ) {KHat : Set E}
    (hKHat_comp : IsCompact KHat) (hKHat_int : (interior KHat).Nonempty) :
    ∃ C_ref ≥ 0, ∀ p ∈ Module.polyFunSubmodule E k, ∀ u ∈ KHat,
      ‖fderiv ℝ p u‖ ≤ C_ref * supNormOn KHat p := by
  have _ : CompactSpace KHat := isCompact_iff_compactSpace.mp hKHat_comp
  let P := Module.polyFunSubmodule E k
  let b := Module.finBasis ℝ P
  let e : (Fin (Module.finrank ℝ P) → ℝ) ≃ₗ[ℝ] P := b.equivFun.symm
  let ιVal : (Fin (Module.finrank ℝ P) → ℝ) →ₗ[ℝ] C(KHat, ℝ) :=
    (polyFunRestrictLM k KHat).comp e.toLinearMap
  let ιGrad : (Fin (Module.finrank ℝ P) → ℝ) →ₗ[ℝ] C(KHat, E →L[ℝ] ℝ) :=
    (polyFunFDerivRestrictLM k KHat).comp e.toLinearMap
  have hιVal_inj : Function.Injective ιVal := by
    intro v₁ v₂ hv
    apply e.injective
    have hsub : e v₁ - e v₂ = 0 := Subtype.ext <|
      polyFunSubmodule_eq_zero_of_eqOn_zero hKHat_int (e v₁ - e v₂).property fun x hx ↦
        sub_eq_zero.mpr (DFunLike.congr_fun hv ⟨x, hx⟩)
    exact sub_eq_zero.mp hsub
  obtain ⟨c, _, hc_anti⟩ := ιVal.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hιVal_inj)
  obtain ⟨M, hM_pos, hM_bound⟩ := ιGrad.toContinuousLinearMap.bound
  let C_ref : ℝ := M * (c : ℝ)
  refine ⟨C_ref, mul_nonneg hM_pos.le c.coe_nonneg, fun p hp u hu ↦ ?_⟩
  let v := e.symm ⟨p, hp⟩
  have hev : e v = ⟨p, hp⟩ := e.apply_symm_apply ⟨p, hp⟩
  have hgrad_le : ‖fderiv ℝ p u‖ ≤ ‖ιGrad v‖ := by
    have h1 := ContinuousMap.norm_coe_le_norm (ιGrad v) ⟨u, hu⟩
    simpa [ιGrad, hev] using h1
  have hval_ge : ‖v‖ ≤ (c : ℝ) * ‖ιVal v‖ := by
    have h1 := hc_anti.le_mul_dist v 0
    simpa [dist_zero_right, map_zero] using h1
  have hval_eq : ‖ιVal v‖ = supNormOn KHat p := by
    have h1 := supNormOn_eq_norm_polyFunRestrictLM (KHat := KHat) ⟨p, hp⟩
    simpa [ιVal, hev] using h1.symm
  have hM_v : ‖ιGrad v‖ ≤ M * ‖v‖ := by
    simpa using hM_bound v
  calc ‖fderiv ℝ p u‖
    _ ≤ ‖ιGrad v‖ := hgrad_le
    _ ≤ M * ‖v‖ := hM_v
    _ ≤ M * ((c : ℝ) * ‖ιVal v‖) := mul_le_mul_of_nonneg_left hval_ge hM_pos.le
    _ = C_ref * supNormOn KHat p := by rw [hval_eq]; ring

/-- Chain-rule identity for the Fréchet derivative of a polynomial composed with an invertible
affine equivalence `A.symm`. -/
private lemma fderiv_comp_affineEquiv_symm {k : ℕ} (A : E ≃ᵃ[ℝ] E) {p : E → ℝ}
    (hp : p ∈ Module.polyFunSubmodule E k) (x : E) :
    fderiv ℝ (fun y ↦ p (A.symm y)) x =
      (fderiv ℝ p (A.symm x)).comp
        A.toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear := by
  let Ac : E ≃ᴬ[ℝ] E := A.toContinuousAffineEquiv
  have hp_diff : DifferentiableAt ℝ p (Ac.symm x) :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1 (Ac.symm x)
  have hA_diff : HasFDerivAt (Ac.symm : E → E) Ac.symm.toContinuousAffineMap.contLinear x :=
    Ac.symm.toContinuousAffineMap.hasFDerivAt
  exact (hp_diff.hasFDerivAt.comp x hA_diff).fderiv

/-- **Affine-rescaled polynomial gradient inverse inequality**: for any compact reference cell
`KHat` with nonempty interior and degree `k`, there exists a reference constant `C_ref ≥ 0`
(independent of `A`) such that for every invertible affine equivalence `A : E ≃ᵃ[ℝ] E`, every
`q ∈ Module.polyFunSubmodule E k`, and every `x ∈ A '' KHat`,
`‖fderiv ℝ q x‖ ≤ C_ref * ‖A.toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖ *
  supNormOn (A '' KHat) q`. -/
theorem exists_fderiv_norm_le_supNormOn_polyFunSubmodule_affine (k : ℕ) {KHat : Set E}
    (hKHat_comp : IsCompact KHat) (hKHat_int : (interior KHat).Nonempty) :
    ∃ C_ref ≥ 0, ∀ (A : E ≃ᵃ[ℝ] E), ∀ q ∈ Module.polyFunSubmodule E k, ∀ x ∈ A '' KHat,
      ‖fderiv ℝ q x‖ ≤
        C_ref * ‖A.toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖ *
          supNormOn (A '' KHat) q := by
  obtain ⟨C_ref, hC_nonneg, hC⟩ :=
    exists_fderiv_norm_le_supNormOn_polyFunSubmodule k hKHat_comp hKHat_int
  refine ⟨C_ref, hC_nonneg, fun A q hq x hx ↦ ?_⟩
  let p : E → ℝ := q ∘ A
  have hp : p ∈ Module.polyFunSubmodule E k := by
    let e := (Module.finBasis ℝ E).equivFun.toAffineEquiv
    obtain ⟨r, hr, hqr⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hq
    exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv (A.trans e)).mpr
      ⟨r, hr, fun u ↦ hqr (A u)⟩
  have hq_eq : q = fun y ↦ p (A.symm y) := by
    ext y; simp [p]
  obtain ⟨u, hu, rfl⟩ := hx
  have hfderiv : fderiv ℝ q (A u) =
      (fderiv ℝ p u).comp A.toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear := by
    conv_lhs => rw [hq_eq]
    simpa [AffineEquiv.symm_apply_apply] using fderiv_comp_affineEquiv_symm A hp (A u)
  have hnorm_comp : ‖fderiv ℝ q (A u)‖ ≤
      ‖fderiv ℝ p u‖ * ‖A.toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖ := by
    rw [hfderiv]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have href := hC p hp u hu
  have hsup : supNormOn (A '' KHat) q = supNormOn KHat p :=
    supNormOn_image_comp A KHat q
  rw [hsup]
  calc ‖fderiv ℝ q (A u)‖
    _ ≤ ‖fderiv ℝ p u‖ * ‖A.toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖ :=
        hnorm_comp
    _ ≤ (C_ref * supNormOn KHat p) *
          ‖A.toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖ :=
        mul_le_mul_of_nonneg_right href (norm_nonneg _)
    _ = C_ref * ‖A.toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖ *
          supNormOn KHat p := by ring

private lemma norm_homothetyAffineEquiv_symm_contLinear_le (x₀ : E) {h : ℝ} (hh : 0 < h) :
    ‖(homothetyAffineEquiv x₀ hh.ne').toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖
      ≤ h⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hh.le) fun v ↦ ?_
  have hlin :
      (homothetyAffineEquiv x₀ hh.ne').toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear
        v = h⁻¹ • v := by
    change (homothetyAffineEquiv x₀ hh.ne').symm.linear v = h⁻¹ • v
    have h0 := (homothetyAffineEquiv x₀ hh.ne').symm.map_vadd (0 : E) v
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h0
    have h2 : (homothetyAffineEquiv x₀ hh.ne').symm.linear v =
        (homothetyAffineEquiv x₀ hh.ne').symm v - (homothetyAffineEquiv x₀ hh.ne').symm 0 := by
      rw [h0, add_sub_cancel_right]
    rw [h2, homothetyAffineEquiv_symm_apply, homothetyAffineEquiv_symm_apply, zero_sub,
      ← smul_sub, sub_neg_eq_add, sub_add_cancel]
  rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hh.le)]

/-- **Homothetic-scaling polynomial gradient inverse inequality**: for any compact reference cell
`KHat` with nonempty interior and degree `k`, there exists `C_ref ≥ 0` such that for every
translation `x₀ : E`, every scale `h > 0`, every `q ∈ Module.polyFunSubmodule E k`, and every
`x ∈ (fun u ↦ x₀ + h • u) '' KHat`,
`‖fderiv ℝ q x‖ ≤ C_ref * h⁻¹ * supNormOn ((fun u ↦ x₀ + h • u) '' KHat) q`. -/
theorem exists_fderiv_norm_le_supNormOn_polyFunSubmodule_scale (k : ℕ) {KHat : Set E}
    (hKHat_comp : IsCompact KHat) (hKHat_int : (interior KHat).Nonempty) :
    ∃ C_ref ≥ 0, ∀ (x₀ : E) {h : ℝ}, 0 < h → ∀ q ∈ Module.polyFunSubmodule E k,
      ∀ x ∈ (fun u ↦ x₀ + h • u) '' KHat,
        ‖fderiv ℝ q x‖ ≤ C_ref * h⁻¹ * supNormOn ((fun u ↦ x₀ + h • u) '' KHat) q := by
  obtain ⟨C_ref, hC_nonneg, hC⟩ :=
    exists_fderiv_norm_le_supNormOn_polyFunSubmodule_affine k hKHat_comp hKHat_int
  refine ⟨C_ref, hC_nonneg, fun x₀ h hh q hq x hx ↦ ?_⟩
  let A := homothetyAffineEquiv x₀ hh.ne'
  have himg : A '' KHat = (fun u ↦ x₀ + h • u) '' KHat := by
    ext y; simp [A]
  have hxA : x ∈ A '' KHat := himg.symm ▸ hx
  have hbound := hC A q hq x hxA
  rw [himg] at hbound
  have hlin_le := norm_homothetyAffineEquiv_symm_contLinear_le x₀ hh
  calc ‖fderiv ℝ q x‖
    _ ≤ C_ref * ‖A.toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖ *
          supNormOn ((fun u ↦ x₀ + h • u) '' KHat) q := hbound
    _ ≤ C_ref * h⁻¹ * supNormOn ((fun u ↦ x₀ + h • u) '' KHat) q := by
        refine mul_le_mul_of_nonneg_right ?_ (supNormOn_nonneg _)
        exact mul_le_mul_of_nonneg_left hlin_le hC_nonneg

/-! ### 4. Concrete `HasPolynomialInverseInequality` Instance on `C(K, ℝ)` -/

/-- Submodule of `C(K, ℝ)` consisting of restrictions of degree-`≤ k` polynomial functions from
`Module.polyFunSubmodule E k`. -/
noncomputable def polyFunContinuousSubmodule (k : ℕ) (K : Set E) : Submodule ℝ C(K, ℝ) :=
  LinearMap.range (polyFunRestrictLM k K)

theorem polyFunContinuousSubmodule_def (k : ℕ) (K : Set E) :
    polyFunContinuousSubmodule k K = LinearMap.range (polyFunRestrictLM k K) := rfl

@[simp, grind =]
theorem mem_polyFunContinuousSubmodule_iff {k : ℕ} {K : Set E} {f : C(K, ℝ)} :
    f ∈ polyFunContinuousSubmodule k K ↔
      ∃ p ∈ Module.polyFunSubmodule E k, ∀ x : K, f x = p x.val := by
  rw [polyFunContinuousSubmodule_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact ⟨p, hp, fun _ ↦ rfl⟩
  · rintro ⟨p, hp, hfp⟩
    refine ⟨⟨p, hp⟩, ?_⟩
    ext x
    exact (hfp x).symm

/-- Fréchet-gradient linear map `C(K, ℝ) →ₗ[ℝ] C(K, E →L[ℝ] ℝ)` on a cell `K` with nonempty
interior, extending the polynomial gradient uniquely on `polyFunContinuousSubmodule k K` and
vanishing on a complementary subspace. -/
noncomputable def polyFunGradLM (k : ℕ) {K : Set E} (hK : (interior K).Nonempty) :
    C(K, ℝ) →ₗ[ℝ] C(K, E →L[ℝ] ℝ) :=
  let hinj : Function.Injective (polyFunRestrictLM k K) := fun p₁ p₂ h ↦ Subtype.ext <|
    sub_eq_zero.mp <| polyFunSubmodule_eq_zero_of_eqOn_zero hK (p₁ - p₂).property fun x hx ↦
      sub_eq_zero.mpr (DFunLike.congr_fun h ⟨x, hx⟩)
  let e : Module.polyFunSubmodule E k ≃ₗ[ℝ] LinearMap.range (polyFunRestrictLM k K) :=
    LinearEquiv.ofInjective (polyFunRestrictLM k K) hinj
  let hcompl := (LinearMap.range (polyFunRestrictLM k K)).exists_isCompl
  let proj : C(K, ℝ) →ₗ[ℝ] LinearMap.range (polyFunRestrictLM k K) :=
    (LinearMap.range (polyFunRestrictLM k K)).projectionOnto hcompl.choose hcompl.choose_spec
  ((polyFunFDerivRestrictLM k K).comp e.symm.toLinearMap).comp proj

theorem polyFunGradLM_apply_of_mem {k : ℕ} {K : Set E} (hK : (interior K).Nonempty)
    {p : E → ℝ} (hp : p ∈ Module.polyFunSubmodule E k) (x : K) :
    polyFunGradLM k hK (polyFunRestrictLM k K ⟨p, hp⟩) x = fderiv ℝ p x.val := by
  let hinj : Function.Injective (polyFunRestrictLM k K) := fun p₁ p₂ h ↦ Subtype.ext <|
    sub_eq_zero.mp <| polyFunSubmodule_eq_zero_of_eqOn_zero hK (p₁ - p₂).property fun y hy ↦
      sub_eq_zero.mpr (DFunLike.congr_fun h ⟨y, hy⟩)
  let e : Module.polyFunSubmodule E k ≃ₗ[ℝ] LinearMap.range (polyFunRestrictLM k K) :=
    LinearEquiv.ofInjective (polyFunRestrictLM k K) hinj
  let hcompl := (LinearMap.range (polyFunRestrictLM k K)).exists_isCompl
  have hmem : polyFunRestrictLM k K ⟨p, hp⟩ ∈ LinearMap.range (polyFunRestrictLM k K) :=
    ⟨⟨p, hp⟩, rfl⟩
  have hproj :
      ((LinearMap.range (polyFunRestrictLM k K)).projectionOnto hcompl.choose hcompl.choose_spec)
        (polyFunRestrictLM k K ⟨p, hp⟩) = ⟨polyFunRestrictLM k K ⟨p, hp⟩, hmem⟩ :=
    Submodule.projectionOnto_apply_left hcompl.choose_spec ⟨polyFunRestrictLM k K ⟨p, hp⟩, hmem⟩
  have he : e.symm ⟨polyFunRestrictLM k K ⟨p, hp⟩, hmem⟩ = ⟨p, hp⟩ := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext rfl
  change (polyFunFDerivRestrictLM k K
      (e.symm (((LinearMap.range (polyFunRestrictLM k K)).projectionOnto
        hcompl.choose hcompl.choose_spec) (polyFunRestrictLM k K ⟨p, hp⟩)))) x =
    fderiv ℝ p x.val
  rw [hproj, he]
  rfl

/-- Homothetic scaling of a set with nonempty interior preserves nonempty interior. -/
theorem interior_homothety_image_nonempty {KHat : Set E}
    (hKHat_int : (interior KHat).Nonempty) (x₀ : E) {h : ℝ} (hh : h ≠ 0) :
    (interior ((fun u ↦ x₀ + h • u) '' KHat)).Nonempty := by
  let A := homothetyAffineEquiv x₀ hh
  let H : E ≃ₜ E := A.toContinuousAffineEquiv.toHomeomorph
  have hHA : ∀ u : E, H u = x₀ + h • u := fun u ↦ by
    change A u = x₀ + h • u
    exact homothetyAffineEquiv_apply x₀ hh u
  have himg : (fun u ↦ x₀ + h • u) '' KHat = H '' KHat := by
    ext y; simp [hHA]
  rw [himg, ← H.image_interior]
  exact hKHat_int.image H

/-- **Concrete `HasPolynomialInverseInequality` realization on `C(K, ℝ)`**: for any compact
reference cell `KHat` with nonempty interior and degree `k`, there exists a reference constant
`C_ref ≥ 0` such that for every `x₀ : E` and `h > 0`, the polynomial subspace
`polyFunContinuousSubmodule k ((fun u ↦ x₀ + h • u) '' KHat)` satisfies
`FiniteElement.HasPolynomialInverseInequality` with scale `h` and constant `C_ref` for the
Fréchet-gradient operator `polyFunGradLM`. -/
theorem exists_hasPolynomialInverseInequality_polyFunContinuousSubmodule (k : ℕ) {KHat : Set E}
    (hKHat_comp : IsCompact KHat) (hKHat_int : (interior KHat).Nonempty) :
    ∃ C_ref ≥ 0, ∀ (x₀ : E) {h : ℝ} (hh : 0 < h),
      have hK_comp : IsCompact ((fun u ↦ x₀ + h • u) '' KHat) :=
        hKHat_comp.image (continuous_const.add (continuous_const.smul continuous_id))
      have _ : CompactSpace ((fun u ↦ x₀ + h • u) '' KHat) :=
        isCompact_iff_compactSpace.mp hK_comp
      HasPolynomialInverseInequality
        (polyFunContinuousSubmodule k ((fun u ↦ x₀ + h • u) '' KHat))
        (polyFunGradLM k (interior_homothety_image_nonempty hKHat_int x₀ hh.ne')) h C_ref := by
  obtain ⟨C_ref, hC_nonneg, hC⟩ :=
    exists_fderiv_norm_le_supNormOn_polyFunSubmodule_scale k hKHat_comp hKHat_int
  refine ⟨C_ref, hC_nonneg, fun x₀ h hh ↦ ?_⟩
  let K : Set E := (fun u ↦ x₀ + h • u) '' KHat
  have hK_comp : IsCompact K :=
    hKHat_comp.image (continuous_const.add (continuous_const.smul continuous_id))
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have hK_int : (interior K).Nonempty := interior_homothety_image_nonempty hKHat_int x₀ hh.ne'
  refine ⟨hh, hC_nonneg, fun f hf ↦ ?_⟩
  obtain ⟨p, hp, hfp⟩ := mem_polyFunContinuousSubmodule_iff.mp hf
  have hf_eq : f = polyFunRestrictLM k K ⟨p, hp⟩ := by
    ext x; exact hfp x
  rw [hf_eq]
  have hnonneg : 0 ≤ C_ref * h⁻¹ * ‖polyFunRestrictLM k K ⟨p, hp⟩‖ := by
    positivity
  refine (ContinuousMap.norm_le _ hnonneg).mpr fun x ↦ ?_
  rw [polyFunGradLM_apply_of_mem hK_int hp x]
  have hsup : supNormOn K p = ‖polyFunRestrictLM k K ⟨p, hp⟩‖ :=
    supNormOn_eq_norm_polyFunRestrictLM (KHat := K) ⟨p, hp⟩
  rw [← hsup]
  exact hC x₀ hh p hp x.val x.property

end PolynomialInverse

section PolynomialL1Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Reference polynomial $L^\infty$–$L^1$ inverse inequality**: on any finite-dimensional real
normed space `E` equipped with an additive Haar measure `μ` and any measurable compact reference
cell `KHat` with nonempty interior, there exists `C_L1 ≥ 0` such that for every
`p ∈ Module.polyFunSubmodule E k`, `supNormOn KHat p ≤ C_L1 * ∫ u in KHat, |p u| ∂μ`. -/
theorem exists_supNormOn_le_integral_abs_polyFunSubmodule (μ : Measure E) [μ.IsAddHaarMeasure]
    (k : ℕ) {KHat : Set E} (hKHat_meas : MeasurableSet KHat) (hKHat_comp : IsCompact KHat)
    (hKHat_int : (interior KHat).Nonempty) :
    ∃ C_L1 ≥ 0, ∀ p ∈ Module.polyFunSubmodule E k,
      supNormOn KHat p ≤ C_L1 * ∫ u in KHat, |p u| ∂μ := by
  have _ : CompactSpace KHat := isCompact_iff_compactSpace.mp hKHat_comp
  have hKHat_fin : μ KHat ≠ ⊤ := hKHat_comp.measure_lt_top.ne
  let P := Module.polyFunSubmodule E k
  let n := Module.finrank ℝ P
  let e : (Fin n → ℝ) ≃ₗ[ℝ] P := (Module.finBasis ℝ P).equivFun.symm
  let ιVal : (Fin n → ℝ) →ₗ[ℝ] C(KHat, ℝ) := (polyFunRestrictLM k KHat).comp e.toLinearMap
  obtain ⟨M, hM_pos, hM_bound⟩ := ιVal.toContinuousLinearMap.bound
  have hint_abs : ∀ p ∈ P, IntegrableOn (fun u ↦ |p u|) KHat μ := fun p hp ↦
    (continuous_abs.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous
      ).continuousOn.integrableOn_compact hKHat_comp
  let Φ : (Fin n → ℝ) → ℝ := fun v ↦ ∫ u in KHat, |(e v).val u| ∂μ
  have hΦ_lip : ∀ v₁ v₂ : Fin n → ℝ, |Φ v₁ - Φ v₂| ≤ (M * μ.real KHat) * ‖v₁ - v₂‖ :=
    fun v₁ v₂ ↦ by
      dsimp only [Φ]
      rw [← integral_sub (hint_abs _ (e v₁).property) (hint_abs _ (e v₂).property)]
      refine abs_integral_le_integral_abs.trans ?_
      have hpt : ∀ u ∈ KHat, |(|(e v₁).val u| - |(e v₂).val u|)| ≤ M * ‖v₁ - v₂‖ := fun u hu ↦ by
        calc |(|(e v₁).val u| - |(e v₂).val u|)|
            ≤ |(e v₁).val u - (e v₂).val u| := abs_abs_sub_abs_le_abs_sub _ _
          _ = ‖ιVal (v₁ - v₂) ⟨u, hu⟩‖ := by
              rw [Real.norm_eq_abs]; simp [ιVal, map_sub]
          _ ≤ ‖ιVal (v₁ - v₂)‖ := ContinuousMap.norm_coe_le_norm _ _
          _ ≤ M * ‖v₁ - v₂‖ := hM_bound (v₁ - v₂)
      have hint_diff : IntegrableOn (fun u ↦ |(|(e v₁).val u| - |(e v₂).val u|)|) KHat μ :=
        ((hint_abs _ (e v₁).property).sub (hint_abs _ (e v₂).property)).norm
      calc ∫ u in KHat, |(|(e v₁).val u| - |(e v₂).val u|)| ∂μ
          ≤ ∫ _ in KHat, M * ‖v₁ - v₂‖ ∂μ :=
            setIntegral_mono_on hint_diff (integrableOn_const hKHat_fin) hKHat_meas hpt
        _ = (M * μ.real KHat) * ‖v₁ - v₂‖ := by
            rw [setIntegral_const, smul_eq_mul]; ring
  have hΦ_cont : Continuous Φ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨M * μ.real KHat, mul_nonneg hM_pos.le measureReal_nonneg⟩)
      fun v₁ v₂ ↦ by rw [Real.dist_eq, dist_eq_norm]; exact hΦ_lip v₁ v₂).continuous
  by_cases hn : n = 0
  · refine ⟨0, le_rfl, fun p hp ↦ ?_⟩
    have hv0 : e.symm ⟨p, hp⟩ = 0 := by
      ext i; exact Fin.elim0 (hn ▸ i)
    have hsub0 : (⟨p, hp⟩ : P) = 0 := by
      calc (⟨p, hp⟩ : P) = e (e.symm ⟨p, hp⟩) := (e.apply_symm_apply ⟨p, hp⟩).symm
        _ = 0 := by rw [hv0, map_zero]
    have hp0 : p = 0 := congrArg Subtype.val hsub0
    subst hp0
    have hne : KHat.Nonempty := hKHat_int.mono interior_subset
    rw [zero_mul]
    exact supNormOn_le_of_forall hne fun _ _ ↦ by simp
  · have hpos_n : 0 < n := Nat.pos_of_ne_zero hn
    let v₀ : Fin n → ℝ := Pi.single ⟨0, hpos_n⟩ 1
    have hv₀_mem : v₀ ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      simp [v₀, Pi.norm_single]
    obtain ⟨v_min, hv_sphere, hv_min⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn ⟨v₀, hv₀_mem⟩ hΦ_cont.continuousOn
    have hv_norm : ‖v_min‖ = 1 := by simpa [Metric.mem_sphere] using hv_sphere
    have hv_ne : v_min ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
    have hp_ne : (e v_min).val ≠ 0 :=
        fun h0 ↦ hv_ne <| e.injective <| Subtype.ext (by simpa using h0)
    have hex_int : ∃ u₀ ∈ interior KHat, (e v_min).val u₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hInt : (interior (interior KHat)).Nonempty := by rwa [interior_interior]
      exact hp_ne (polyFunSubmodule_eq_zero_of_eqOn_zero hInt (e v_min).property hall)
    obtain ⟨u₀, hu₀_int, hu₀_nz⟩ := hex_int
    let c₀ : ℝ := |(e v_min).val u₀| / 2
    have hc₀_pos : 0 < c₀ := half_pos (abs_pos.mpr hu₀_nz)
    let U : Set E := interior KHat ∩ {u : E | c₀ < |(e v_min).val u|}
    have hU_open : IsOpen U := isOpen_interior.inter <| isOpen_lt continuous_const <|
      continuous_abs.comp
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            (e v_min).property).1.continuous
    have hu₀_U : u₀ ∈ U := ⟨hu₀_int, half_lt_self (abs_pos.mpr hu₀_nz)⟩
    have hU_sub : U ⊆ KHat := Set.inter_subset_left.trans interior_subset
    have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨u₀, hu₀_U⟩
    have hU_fin : μ U ≠ ⊤ := ne_top_of_le_ne_top hKHat_fin (measure_mono hU_sub)
    have hU_real_pos : 0 < μ.real U :=
      ENNReal.toReal_pos hU_pos.ne' hU_fin
    have hΦ_pos : 0 < Φ v_min := by
      have h1 : c₀ * μ.real U ≤ ∫ u in U, |(e v_min).val u| ∂μ := by
        have hconst : c₀ * μ.real U = ∫ _ in U, c₀ ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [hconst]
        exact setIntegral_mono_on (integrableOn_const hU_fin)
          ((hint_abs _ (e v_min).property).mono_set hU_sub) hU_open.measurableSet
          fun u hu ↦ le_of_lt hu.2
      have h2 : ∫ u in U, |(e v_min).val u| ∂μ ≤ Φ v_min :=
        setIntegral_mono_set (hint_abs _ (e v_min).property)
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hU_sub.eventuallySubset
      exact lt_of_lt_of_le (mul_pos hc₀_pos hU_real_pos) (h1.trans h2)
    refine ⟨M * (Φ v_min)⁻¹, mul_nonneg hM_pos.le (inv_nonneg.mpr hΦ_pos.le), fun p hp ↦ ?_⟩
    let v : Fin n → ℝ := e.symm ⟨p, hp⟩
    have hev : e v = ⟨p, hp⟩ := e.apply_symm_apply ⟨p, hp⟩
    have hsup_eq : supNormOn KHat p = ‖ιVal v‖ := by
      have h1 := supNormOn_eq_norm_polyFunRestrictLM (KHat := KHat) ⟨p, hp⟩
      simpa [ιVal, hev] using h1
    have hΦ_eq : Φ v = ∫ u in KHat, |p u| ∂μ := by
      dsimp only [Φ]; rw [hev]
    rw [hsup_eq, ← hΦ_eq]
    by_cases hv0 : v = 0
    · rw [hv0, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hM_pos.le (inv_nonneg.mpr hΦ_pos.le))
        (setIntegral_nonneg hKHat_meas fun _ _ ↦ abs_nonneg _)
    · have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let w : Fin n → ℝ := ‖v‖⁻¹ • v
      have hw_mem : w ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ hvn_pos.ne']
      have hmin_w : Φ v_min ≤ Φ w := isMinOn_iff.mp hv_min w hw_mem
      have hΦ_w : Φ w = ‖v‖⁻¹ * Φ v := by
        dsimp only [Φ, w]
        have hpt : (fun u ↦ |(e (‖v‖⁻¹ • v)).val u|) = fun u ↦ ‖v‖⁻¹ * |(e v).val u| := by
          ext u
          rw [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hvn_pos)]
        rw [hpt, integral_const_mul]
      rw [hΦ_w] at hmin_w
      have hv_le : ‖v‖ ≤ (Φ v_min)⁻¹ * Φ v := by
        have hmul := mul_le_mul_of_nonneg_left hmin_w hvn_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hvn_pos.ne', one_mul] at hmul
        exact (le_inv_mul_iff₀ hΦ_pos).mpr (by rwa [mul_comm])
      calc ‖ιVal v‖
          ≤ M * ‖v‖ := hM_bound v
        _ ≤ M * ((Φ v_min)⁻¹ * Φ v) := mul_le_mul_of_nonneg_left hv_le hM_pos.le
        _ = M * (Φ v_min)⁻¹ * Φ v := by ring

/-- **Affine-invariant polynomial $L^\infty$–$L^1$ cell stability inequality**: on any
finite-dimensional real normed space `E` with additive Haar measure `μ` and measurable compact
reference cell `KHat` with nonempty interior, there exists `C_inv ≥ 0` (independent of `A` and `c`)
such that for every invertible affine map `A : E ≃ᵃ[ℝ] E`, every `q ∈ Module.polyFunSubmodule E k`,
every constant `c : ℝ`, and every `y ∈ A '' KHat`,
$$|q(y) - c| \le
  C_{\mathrm{inv}}\,\mu(A(\widehat{K}))^{-1} \int_{A(\widehat{K})} |q(x) - c|\,d\mu.$$
-/
theorem exists_supNormOn_le_integral_abs_polyFunSubmodule_affine
    (μ : Measure E) [μ.IsAddHaarMeasure] (k : ℕ) {KHat : Set E}
    (hKHat_meas : MeasurableSet KHat) (hKHat_comp : IsCompact KHat)
    (hKHat_int : (interior KHat).Nonempty) :
    ∃ C_inv ≥ 0, ∀ (A : E ≃ᵃ[ℝ] E), ∀ q ∈ Module.polyFunSubmodule E k, ∀ c : ℝ,
      ∀ y ∈ A '' KHat,
        |q y - c| ≤ C_inv * (μ.real (A '' KHat))⁻¹ * ∫ x in A '' KHat, |q x - c| ∂μ := by
  obtain ⟨C_L1, hCL1_nn, hCL1⟩ :=
    exists_supNormOn_le_integral_abs_polyFunSubmodule μ k hKHat_meas hKHat_comp hKHat_int
  have hKHat_fin : μ KHat ≠ ⊤ := hKHat_comp.measure_lt_top.ne
  have hKHat_pos : 0 < μ.real KHat :=
    ENNReal.toReal_pos (lt_of_lt_of_le (isOpen_interior.measure_pos μ hKHat_int)
      (measure_mono interior_subset)).ne' hKHat_fin
  refine ⟨C_L1 * μ.real KHat, mul_nonneg hCL1_nn hKHat_pos.le, fun A q hq c y hy ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := hy
  let p : E → ℝ := fun z ↦ q (A z) - c
  have hp : p ∈ Module.polyFunSubmodule E k := by
    let e := (Module.finBasis ℝ E).equivFun.toAffineEquiv
    obtain ⟨r, hr, hqr⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hq
    refine (Module.mem_polyFunSubmodule_iff_of_affineEquiv (A.trans e)).mpr
      ⟨r - MvPolynomial.C c, ?_, fun z ↦ by simp [p, hqr (A z)]⟩
    rw [MvPolynomial.mem_restrictTotalDegree] at hr ⊢
    exact (MvPolynomial.totalDegree_sub_C_le r c).trans hr
  have hp_bdd : BddAbove ((fun z ↦ |p z|) '' KHat) :=
    (hKHat_comp.image (continuous_abs.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous)).bddAbove
  have hdet_pos : 0 < |LinearMap.det (A.linear : E →ₗ[ℝ] E)| :=
    abs_pos.mpr (det_affineEquiv_linear_ne_zero A)
  have hmeas_A : μ.real (A '' KHat) = |LinearMap.det (A.linear : E →ₗ[ℝ] E)| * μ.real KHat :=
    measureReal_image_affineEquiv μ A KHat
  have hint_A : ∫ x in A '' KHat, |q x - c| ∂μ =
      |LinearMap.det (A.linear : E →ₗ[ℝ] E)| * ∫ z in KHat, |p z| ∂μ :=
    setIntegral_image_affineEquiv μ A hKHat_meas (fun x ↦ |q x - c|)
  calc |q (A u) - c|
      = |p u| := rfl
    _ ≤ supNormOn KHat p := abs_apply_le_supNormOn hp_bdd hu
    _ ≤ C_L1 * ∫ z in KHat, |p z| ∂μ := hCL1 p hp
    _ = (C_L1 * μ.real KHat) * (μ.real (A '' KHat))⁻¹ * ∫ x in A '' KHat, |q x - c| ∂μ := by
        rw [hmeas_A, hint_A]
        field_simp [hdet_pos.ne', hKHat_pos.ne']

end PolynomialL1Inverse

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Positive affine $L^2$-projection witness on a `[Nontrivial]` 2-element basis (`Fin 2`)**: on
`[0, 1] ⊂ ℝ` with the 2-element Legendre orthonormal basis `bHat 0 u = 1` and
`bHat 1 u = √3 * (2 * u - 1)` of $\mathcal{P}^1([0, 1])$, pushing forward along
`u ↦ x₀ + h * u` (`h > 0`) preserves full $L^2$-orthonormality and yields the scale-independent
$L^\infty$-stability bound `|orthonormalProjFun ...| ≤ 2 * √3 * M_ρ`. -/
theorem exists_orthonormalProjFun_affine_witness (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ (bHat : Fin 2 → ℝ → ℝ),
      bHat 0 ≠ bHat 1 ∧
      (∀ i j : Fin 2, ∫ x in homothetyAffineEquiv x₀ hh.ne' '' Set.Icc (0 : ℝ) 1,
        affineScaledBasis (homothetyAffineEquiv x₀ hh.ne') bHat i x *
          affineScaledBasis (homothetyAffineEquiv x₀ hh.ne') bHat j x ∂volume =
          if i = j then 1 else 0) ∧
      ∀ (ρ : ℝ → ℝ) (M_ρ : ℝ), 0 ≤ M_ρ →
        (∀ y ∈ homothetyAffineEquiv x₀ hh.ne' '' Set.Icc (0 : ℝ) 1, |ρ y| ≤ M_ρ) →
        ∀ x ∈ homothetyAffineEquiv x₀ hh.ne' '' Set.Icc (0 : ℝ) 1,
          |orthonormalProjFun (affineScaledBasis (homothetyAffineEquiv x₀ hh.ne') bHat)
            volume (homothetyAffineEquiv x₀ hh.ne' '' Set.Icc (0 : ℝ) 1) ρ x| ≤
            2 * Real.sqrt 3 * M_ρ := by
  let bHat : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun u ↦ Real.sqrt 3 * (2 * u - 1)]
  have hKHat_meas : MeasurableSet (Set.Icc (0 : ℝ) 1) := measurableSet_Icc
  have hKHat_vol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hKHat_real : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.real, hKHat_vol]; simp
  have hKHat_fin : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by rw [hKHat_vol]; exact ENNReal.one_ne_top
  have hKHat_pos : 0 < volume.real (Set.Icc (0 : ℝ) 1) := by rw [hKHat_real]; norm_num
  have hb_cont : ∀ i : Fin 2, Continuous (bHat i) := fun i ↦ by
    fin_cases i <;> dsimp [bHat] <;> fun_prop
  have horth_ref : ∀ i j : Fin 2,
      ∫ u in Set.Icc (0 : ℝ) 1, bHat i u * bHat j u ∂volume = if i = j then 1 else 0 := by
    intro i j
    have hint_ij : IntervalIntegrable (fun u ↦ bHat i u * bHat j u) volume 0 1 :=
      ((hb_cont i).mul (hb_cont j)).intervalIntegrable 0 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] at hint_ij ⊢
    · simp [bHat]
    · have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ Real.sqrt 3 * (t ^ 2 - t))
            (bHat 0 u * bHat 1 u) u := fun u _ ↦ by
        dsimp [bHat]
        have h1 := ((hasDerivAt_pow 2 u).sub (hasDerivAt_id u)).const_mul (Real.sqrt 3)
        exact h1.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ij]
      simp
    · have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ Real.sqrt 3 * (t ^ 2 - t))
            (bHat 1 u * bHat 0 u) u := fun u _ ↦ by
        dsimp [bHat]
        have h1 := ((hasDerivAt_pow 2 u).sub (hasDerivAt_id u)).const_mul (Real.sqrt 3)
        exact h1.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ij]
      simp
    · have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3 - 6 * t ^ 2 + 3 * t)
            (bHat 1 u * bHat 1 u) u := fun u _ ↦ by
        dsimp [bHat]
        have h1 := (((hasDerivAt_pow 3 u).const_mul 4).sub
          ((hasDerivAt_pow 2 u).const_mul 6)).add ((hasDerivAt_id u).const_mul 3)
        refine h1.congr_deriv ?_
        have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        calc 4 * (3 * u ^ (3 - 1)) - 6 * (2 * u ^ (2 - 1)) + 3 * 1
            = 3 * (2 * u - 1) * (2 * u - 1) := by ring
          _ = (Real.sqrt 3 * Real.sqrt 3) * (2 * u - 1) * (2 * u - 1) := by rw [hsq3]
          _ = Real.sqrt 3 * (2 * u - 1) * (Real.sqrt 3 * (2 * u - 1)) := by ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ij]
      simp; norm_num
  refine ⟨bHat, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    dsimp [bHat] at h0
    have hne0 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have : (1 : ℝ) = -Real.sqrt 3 := by linarith
    linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  · intro i j
    rw [setIntegral_affineScaledBasis_mul volume (homothetyAffineEquiv x₀ hh.ne') hKHat_meas,
      horth_ref i j]
  · intro ρ M_ρ hM_ρ hρ_bound x hx
    have hstab := abs_orthonormalProjFun_affineScaledBasis_le (ι := Fin 2) volume
      (homothetyAffineEquiv x₀ hh.ne') hKHat_meas hKHat_fin hKHat_pos
      (bHat := bHat)
      (fun i ↦ ((hb_cont i).pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      (fun i ↦ (hb_cont i).continuousOn.integrableOn_compact isCompact_Icc)
      (fun i ↦ by simpa [sq] using horth_ref i i)
      (B := Real.sqrt 3)
      (fun i u hu ↦ by
        fin_cases i
        · dsimp [bHat]
          rw [abs_one, Real.one_le_sqrt]
          norm_num
        · dsimp [bHat]
          rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
          have hu2 : |2 * u - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
          exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hu2)
      hM_ρ hρ_bound hx
    simpa [hKHat_real] using hstab

/-- **Sharpness witness for `h⁻¹` polynomial inverse scaling**: on `[0, h]` (`h > 0`), the
degree-`1` polynomial `p(x) = 2 * h⁻¹ * x - 1` lies in `Module.polyFunSubmodule ℝ 1`, satisfies
`supNormOn (Icc 0 h) p = 1`, and has derivative norm `‖fderiv ℝ p x‖ = 2 * h⁻¹` at every point,
so no uniform `h`-independent bound `‖fderiv ℝ p x‖ ≤ C * supNormOn (Icc 0 h) p` can hold across
all `h > 0`. -/
theorem exists_polyFunSubmodule_inverse_sharpness_witness :
    (∀ h > 0, ∃ p ∈ Module.polyFunSubmodule ℝ 1,
      supNormOn (Set.Icc (0 : ℝ) h) p = 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) h, ‖fderiv ℝ p x‖ = 2 * h⁻¹) ∧
    ¬ ∃ C : ℝ, ∀ h > 0, ∀ p ∈ Module.polyFunSubmodule ℝ 1,
      ∀ x ∈ Set.Icc (0 : ℝ) h, ‖fderiv ℝ p x‖ ≤ C * supNormOn (Set.Icc (0 : ℝ) h) p := by
  have hpos : ∀ h > 0, ∃ p ∈ Module.polyFunSubmodule ℝ 1,
      supNormOn (Set.Icc (0 : ℝ) h) p = 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) h, ‖fderiv ℝ p x‖ = 2 * h⁻¹ := by
    intro h hh
    let p : ℝ → ℝ := fun x ↦ (2 * h⁻¹) * x - 1
    have hp_mem : p ∈ Module.polyFunSubmodule ℝ 1 := by
      rw [Polynomial.mem_polyFunSubmodule_real_iff]
      refine ⟨Polynomial.C (2 * h⁻¹) * Polynomial.X - Polynomial.C 1, ?_, fun x ↦ by simp [p]⟩
      rw [Polynomial.mem_degreeLE]
      exact Polynomial.degree_sub_le _ _ |>.trans <| max_le
        ((Polynomial.degree_mul_le _ _).trans <| add_le_add (Polynomial.degree_C_le)
          (Polynomial.degree_X_le) |>.trans (by norm_num))
        ((Polynomial.degree_C_le).trans (by norm_num))
    have hsup : supNormOn (Set.Icc (0 : ℝ) h) p = 1 := by
      have hne : (Set.Icc (0 : ℝ) h).Nonempty := ⟨0, Set.left_mem_Icc.mpr hh.le⟩
      have hbound : ∀ x ∈ Set.Icc (0 : ℝ) h, |p x| ≤ 1 := by
        intro x hx
        rw [abs_le]
        have h1 : 0 ≤ (2 * h⁻¹) * x := mul_nonneg (by positivity) hx.1
        have h2 : (2 * h⁻¹) * x ≤ 2 := by
          have := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ 2 * h⁻¹ by positivity)
          have hcancel : 2 * h⁻¹ * h = 2 := by field_simp [hh.ne']
          linarith
        exact ⟨by linarith, by linarith⟩
      apply le_antisymm
      · exact supNormOn_le_of_forall hne hbound
      · have hbdd : BddAbove ((fun x ↦ |p x|) '' Set.Icc (0 : ℝ) h) :=
          ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact hbound x hx⟩
        have h0 := abs_apply_le_supNormOn hbdd (Set.left_mem_Icc.mpr hh.le)
        simpa [p] using h0
    have hfderiv : ∀ x ∈ Set.Icc (0 : ℝ) h, ‖fderiv ℝ p x‖ = 2 * h⁻¹ := by
      intro x _
      have hd : HasDerivAt p (2 * h⁻¹) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ (2 * h⁻¹) * y) ((2 * h⁻¹) * 1) x :=
          (hasDerivAt_id x).const_mul (2 * h⁻¹)
        simpa [p, mul_one] using h1.sub_const (1 : ℝ)
      have hfd : fderiv ℝ p x = (2 * h⁻¹) • ContinuousLinearMap.id ℝ ℝ := by
        apply ContinuousLinearMap.ext
        intro v
        have hv := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v) hd.hasFDerivAt.fderiv
        simpa [smul_eq_mul, mul_comm] using hv
      rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        ContinuousLinearMap.norm_id, mul_one]
    exact ⟨p, hp_mem, hsup, hfderiv⟩
  refine ⟨hpos, ?_⟩
  rintro ⟨C, hC⟩
  let h : ℝ := (max C 0 + 1)⁻¹
  have hh : 0 < h := inv_pos.mpr (by linarith [le_max_right C 0])
  obtain ⟨p, hp_mem, hsup, hfd⟩ := hpos h hh
  have hle := hC h hh p hp_mem 0 (Set.left_mem_Icc.mpr hh.le)
  rw [hfd 0 (Set.left_mem_Icc.mpr hh.le), hsup, mul_one] at hle
  have hinv : h⁻¹ = max C 0 + 1 := inv_inv _
  rw [hinv] at hle
  linarith [le_max_left C 0, le_max_right C 0]

end Witnesses

end FiniteElement

end
