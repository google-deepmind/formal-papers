module

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import Mathlib.Probability.Moments.CovarianceBilin

import Mathlib.Algebra.Order.Star.Real
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hilbert-Space and Matrix Cramér–Rao Loewner Inequalities and Witnesses

This module proves the bilinear, Hilbert-space, and finite-dimensional matrix Cramér–Rao Loewner
inequalities built on `PaperLib.InformationTheory.FisherInformation.Multivariate.Basic`, along
with exact $L^2(\mu)$ projection-defect identities, equality characterizations, and domain-authentic
two-parameter witnesses on `Fin 2 → ℝ` and `Bool × Bool`:

- Bilinear Cauchy–Schwarz Cramér–Rao inequalities (`sq_inner_le_fisherBilin_mul_integral`,
  `sq_inner_le_fisherBilin_mul_covarianceBilin`) for general normed parameter spaces and Hilbert
  codomains.
- Exact $L^2(\mu)$ projection-defect identities
  (`integral_sub_inner_fisherOperator_inv_eq_norm_sq`,
  `integral_sub_inner_fisherOperator_inv_eq_integral_sq`), Hilbert-space Loewner-order Cramér–Rao
  bounds (`inner_fisherOperator_inv_le_integral`, `inner_fisherOperator_inv_le_covarianceBilin`,
  `inner_fisherOperator_inv_self_le_integral`, `inner_fisherOperator_inv_self_le_covarianceBilin`),
  and exact almost-everywhere attainment characterizations.
- The finite-dimensional matrix Cramér–Rao Loewner inequality
  `dotProduct_mulVec_fisherMatrix_inv_le_integral`.
- Domain-authentic `[Nontrivial]` two-parameter witnesses on `Fin 2 → ℝ` and `Bool × Bool`
  separating strictly positive-definite Fisher matrices from rank-one positive-semidefinite
  Fisher matrices and realizing Cramér–Rao equality.

## Main declarations

- `InformationTheory.sq_inner_le_fisherBilin_mul_integral`,
  `InformationTheory.sq_inner_le_fisherBilin_mul_covarianceBilin`: bilinear Cauchy–Schwarz
  Cramér–Rao bounds.
- `InformationTheory.integral_sub_inner_fisherOperator_inv_eq_norm_sq`,
  `InformationTheory.inner_fisherOperator_inv_le_integral`,
  `InformationTheory.inner_fisherOperator_inv_eq_integral_iff`,
  `InformationTheory.inner_fisherOperator_inv_self_le_integral`,
  `InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral`: Hilbert-space and matrix
  Cramér–Rao bounds and equality characterizations.
- `InformationTheory.exists_hasLinearScoreOpAt_posDef_fin2`,
  `InformationTheory.exists_not_hasLinearScoreOpAt_fin2`,
  `InformationTheory.exists_posSemidef_not_posDef_fisherMatrix_fin2`,
  `InformationTheory.exists_cramerRao_equality_fin2`: two-parameter witnesses on `Fin 2 → ℝ` and
  `Bool × Bool`.

## References

* Orikumhi Igbafe, Jeongwan Kang, Henk Wymeersch, Sunwoo Kim, *Location-aware Beam Alignment for
  mmWave Communications*, arXiv:1907.02197 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace Matrix

namespace InformationTheory

/-! ### Hilbert-Space and Matrix Cramér–Rao Loewner Inequalities -/

section CramerRaoHelpers

private lemma inner_centeredL2_eq_integral {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T : Ω → F} (w : F) (g : Lp ℝ 2 μ)
    (hw : MemLp (fun x ↦ ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ) 2 μ) :
    ⟪hw.toLp (fun x ↦ ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ), g⟫_ℝ =
      ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hw.coeFn_toLp] with x hx; rw [hx]; simp [mul_comm]

private lemma covarianceBilin_map_self_eq_integral {Ω F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {T : Ω → F} (hT : MemLp T 2 μ) (w : F) :
    ProbabilityTheory.covarianceBilin (μ.map T) w w =
      ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ := by
  have hT_meas : AEMeasurable T μ := hT.aestronglyMeasurable.aemeasurable
  have : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  have hmap : MemLp id 2 (μ.map T) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hT_meas).mpr hT
  rw [ProbabilityTheory.covarianceBilin_apply hmap w w]
  have hm : ∫ z, z ∂(μ.map T) = ∫ y, T y ∂μ := integral_map hT_meas aestronglyMeasurable_id
  change ∫ z, ⟪w, z - ∫ u, u ∂(μ.map T)⟫_ℝ * ⟪w, z - ∫ u, u ∂(μ.map T)⟫_ℝ ∂(μ.map T) = _
  rw [hm]
  have hf_meas : AEStronglyMeasurable (fun z : F ↦ ⟪w, z - ∫ y, T y ∂μ⟫_ℝ ^ 2) (μ.map T) :=
    (((innerSL ℝ w).continuous.comp
      (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable
  simp_rw [← sq]
  exact integral_map hT_meas hf_meas

end CramerRaoHelpers

section BilinearCramerRao

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Bilinear Cauchy–Schwarz Cramér–Rao inequality: if `T : Ω → F` lies in `L²(μ; F)` under a
finite measure `μ` and `D : E →L[ℝ] F` satisfies
`⟪D v, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * (S v) x ∂μ`, then
`⟪D v, w⟫_ℝ ^ 2 ≤ fisherBilin S v v * ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ`. -/
theorem sq_inner_le_fisherBilin_mul_integral {S : E →L[ℝ] Lp ℝ 2 μ} {T : Ω → F}
    (hT : MemLp T 2 μ) {D : E →L[ℝ] F}
    (hcov : ∀ (v : E) (w : F), ⟪D v, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * (S v) x ∂μ)
    (v : E) (w : F) :
    ⟪D v, w⟫_ℝ ^ 2 ≤ fisherBilin S v v * ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ := by
  have hw : MemLp (fun x ↦ ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ) 2 μ :=
    (MemLp.sub hT (memLp_const (∫ y, T y ∂μ))).const_inner w
  set h_w : Lp ℝ 2 μ := hw.toLp (fun x ↦ ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ)
  have h_eq : ⟪D v, w⟫_ℝ = ⟪h_w, S v⟫_ℝ := by
    rw [hcov v w, inner_centeredL2_eq_integral w (S v) hw]
  have hnorm_w : ‖h_w‖ ^ 2 = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hw.norm_toLp_sq
  rw [h_eq, fisherBilin_self_eq_norm_sq, ← hnorm_w,
    mul_comm (‖S v‖ ^ 2), ← mul_pow, ← sq_abs ⟪h_w, S v⟫_ℝ]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm h_w (S v)) 2

/-- Bilinear Cramér–Rao inequality expressed via `ProbabilityTheory.covarianceBilin (μ.map T)`
on a second-countable complete real Hilbert space `F`. -/
theorem sq_inner_le_fisherBilin_mul_covarianceBilin
    [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {S : E →L[ℝ] Lp ℝ 2 μ} {T : Ω → F} (hT : MemLp T 2 μ) {D : E →L[ℝ] F}
    (hcov : ∀ (v : E) (w : F), ⟪D v, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * (S v) x ∂μ)
    (v : E) (w : F) :
    ⟪D v, w⟫_ℝ ^ 2 ≤ fisherBilin S v v * ProbabilityTheory.covarianceBilin (μ.map T) w w := by
  rw [covarianceBilin_map_self_eq_integral hT w]
  exact sq_inner_le_fisherBilin_mul_integral hT hcov v w

end BilinearCramerRao

section InverseOperatorCramerRao

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Exact $L^2(\mu)$ projection defect identity for the Hilbert-space Cramér–Rao bound: when
`fisherOperator S ∘L J_inv = ContinuousLinearMap.id ℝ E`, for every `w : F` the variance excess
`∫ x, ⟪w, T x - m⟫_ℝ ^ 2 ∂μ - ⟪D (J_inv (D.adjoint w)), w⟫_ℝ` equals the squared $L^2(\mu)$ norm
of the residual between `x ↦ ⟪w, T x - m⟫_ℝ` and `S (J_inv (D.adjoint w))`. -/
theorem integral_sub_inner_fisherOperator_inv_eq_norm_sq {S : E →L[ℝ] Lp ℝ 2 μ} {T : Ω → F}
    (hT : MemLp T 2 μ) {D : E →L[ℝ] F}
    (hcov : ∀ (v : E) (w : F), ⟪D v, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * (S v) x ∂μ)
    {J_inv : E →L[ℝ] E} (hJ : fisherOperator S ∘L J_inv = ContinuousLinearMap.id ℝ E)
    (w : F) :
    ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ - ⟪D (J_inv (D.adjoint w)), w⟫_ℝ =
      ‖(MemLp.sub hT (memLp_const (∫ y, T y ∂μ)) |>.const_inner w).toLp
          (fun x ↦ ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ) - S (J_inv (D.adjoint w))‖ ^ 2 := by
  have hw : MemLp (fun x ↦ ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ) 2 μ :=
    (MemLp.sub hT (memLp_const (∫ y, T y ∂μ))).const_inner w
  set h_w : Lp ℝ 2 μ := hw.toLp (fun x ↦ ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ)
  set v_w : E := J_inv (D.adjoint w)
  have hJ_apply : fisherOperator S v_w = D.adjoint w :=
    DFunLike.congr_fun hJ (D.adjoint w)
  have hS_norm : ‖S v_w‖ ^ 2 = ⟪D v_w, w⟫_ℝ := by
    rw [← inner_fisherOperator_self, hJ_apply, D.adjoint_inner_left, real_inner_comm]
  have hcross : ⟪h_w, S v_w⟫_ℝ = ⟪D v_w, w⟫_ℝ := by
    rw [inner_centeredL2_eq_integral w (S v_w) hw, ← hcov v_w w]
  have hexpand : ‖h_w - S v_w‖ ^ 2 = ‖h_w‖ ^ 2 - 2 * ⟪h_w, S v_w⟫_ℝ + ‖S v_w‖ ^ 2 := by
    simpa [sq] using norm_sub_sq_real h_w (S v_w)
  have hnorm_w : ‖h_w‖ ^ 2 = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hw.norm_toLp_sq
  rw [← hnorm_w, hexpand, hcross, hS_norm]; ring

/-- Integral form of the exact Cramér–Rao projection defect identity. -/
theorem integral_sub_inner_fisherOperator_inv_eq_integral_sq {S : E →L[ℝ] Lp ℝ 2 μ}
    {T : Ω → F} (hT : MemLp T 2 μ) {D : E →L[ℝ] F}
    (hcov : ∀ (v : E) (w : F), ⟪D v, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * (S v) x ∂μ)
    {J_inv : E →L[ℝ] E} (hJ : fisherOperator S ∘L J_inv = ContinuousLinearMap.id ℝ E)
    (w : F) :
    ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ - ⟪D (J_inv (D.adjoint w)), w⟫_ℝ =
      ∫ x, (⟪w, T x - ∫ y, T y ∂μ⟫_ℝ - (S (J_inv (D.adjoint w))) x) ^ 2 ∂μ := by
  rw [integral_sub_inner_fisherOperator_inv_eq_norm_sq hT hcov hJ w]
  have hw : MemLp (fun x ↦ ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ) 2 μ :=
    (MemLp.sub hT (memLp_const (∫ y, T y ∂μ))).const_inner w
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hw.toLp _) (S (J_inv (D.adjoint w))), hw.coeFn_toLp] with x hsub hx
  rw [RCLike.inner_apply, conj_trivial, ← sq, hsub, Pi.sub_apply, hx]

/-- Hilbert-space Loewner-order Cramér–Rao inequality: when
`fisherOperator S ∘L J_inv = ContinuousLinearMap.id ℝ E`, for every `w : F` one has
`⟪D (J_inv (D.adjoint w)), w⟫_ℝ ≤ ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ`. -/
theorem inner_fisherOperator_inv_le_integral {S : E →L[ℝ] Lp ℝ 2 μ} {T : Ω → F}
    (hT : MemLp T 2 μ) {D : E →L[ℝ] F}
    (hcov : ∀ (v : E) (w : F), ⟪D v, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * (S v) x ∂μ)
    {J_inv : E →L[ℝ] E} (hJ : fisherOperator S ∘L J_inv = ContinuousLinearMap.id ℝ E)
    (w : F) :
    ⟪D (J_inv (D.adjoint w)), w⟫_ℝ ≤ ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ := by
  have hdef := integral_sub_inner_fisherOperator_inv_eq_norm_sq hT hcov hJ w
  linarith [sq_nonneg
    ‖(MemLp.sub hT (memLp_const (∫ y, T y ∂μ)) |>.const_inner w).toLp
        (fun x ↦ ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ) - S (J_inv (D.adjoint w))‖]

/-- Equality characterization in the Hilbert-space Cramér–Rao inequality at `w : F`: equality
holds if and only if `(fun x ↦ ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ) =ᵐ[μ] S (J_inv (D.adjoint w))`. -/
theorem inner_fisherOperator_inv_eq_integral_iff {S : E →L[ℝ] Lp ℝ 2 μ} {T : Ω → F}
    (hT : MemLp T 2 μ) {D : E →L[ℝ] F}
    (hcov : ∀ (v : E) (w : F), ⟪D v, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * (S v) x ∂μ)
    {J_inv : E →L[ℝ] E} (hJ : fisherOperator S ∘L J_inv = ContinuousLinearMap.id ℝ E)
    (w : F) :
    ⟪D (J_inv (D.adjoint w)), w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ ↔
      (fun x ↦ ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ) =ᵐ[μ] S (J_inv (D.adjoint w)) := by
  have hw : MemLp (fun x ↦ ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ) 2 μ :=
    (MemLp.sub hT (memLp_const (∫ y, T y ∂μ))).const_inner w
  have hdef := integral_sub_inner_fisherOperator_inv_eq_norm_sq hT hcov hJ w
  have hzero : ⟪D (J_inv (D.adjoint w)), w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ ↔
      ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ - ⟪D (J_inv (D.adjoint w)), w⟫_ℝ = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hzero, hdef, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, Lp.ext_iff]
  exact ⟨fun hae ↦ hw.coeFn_toLp.symm.trans hae, fun hae ↦ hw.coeFn_toLp.trans hae⟩

/-- Hilbert-space Loewner-order Cramér–Rao inequality formulated with
`ProbabilityTheory.covarianceBilin (μ.map T) w w`. -/
theorem inner_fisherOperator_inv_le_covarianceBilin
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {S : E →L[ℝ] Lp ℝ 2 μ} {T : Ω → F} (hT : MemLp T 2 μ) {D : E →L[ℝ] F}
    (hcov : ∀ (v : E) (w : F), ⟪D v, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * (S v) x ∂μ)
    {J_inv : E →L[ℝ] E} (hJ : fisherOperator S ∘L J_inv = ContinuousLinearMap.id ℝ E)
    (w : F) :
    ⟪D (J_inv (D.adjoint w)), w⟫_ℝ ≤ ProbabilityTheory.covarianceBilin (μ.map T) w w := by
  rw [covarianceBilin_map_self_eq_integral hT w]
  exact inner_fisherOperator_inv_le_integral hT hcov hJ w

/-- Equality characterization for `inner_fisherOperator_inv_le_covarianceBilin` at `w : F`. -/
theorem inner_fisherOperator_inv_eq_covarianceBilin_iff
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {S : E →L[ℝ] Lp ℝ 2 μ} {T : Ω → F} (hT : MemLp T 2 μ) {D : E →L[ℝ] F}
    (hcov : ∀ (v : E) (w : F), ⟪D v, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * (S v) x ∂μ)
    {J_inv : E →L[ℝ] E} (hJ : fisherOperator S ∘L J_inv = ContinuousLinearMap.id ℝ E)
    (w : F) :
    ⟪D (J_inv (D.adjoint w)), w⟫_ℝ = ProbabilityTheory.covarianceBilin (μ.map T) w w ↔
      (fun x ↦ ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ) =ᵐ[μ] S (J_inv (D.adjoint w)) := by
  rw [covarianceBilin_map_self_eq_integral hT w]
  exact inner_fisherOperator_inv_eq_integral_iff hT hcov hJ w

/-- Unbiased Hilbert-space Cramér–Rao specialization (`F = E`, `D = ContinuousLinearMap.id ℝ E`):
`⟪J_inv w, w⟫_ℝ ≤ ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ` for every `w : E`. -/
theorem inner_fisherOperator_inv_self_le_integral {S : E →L[ℝ] Lp ℝ 2 μ} {T : Ω → E}
    (hT : MemLp T 2 μ)
    (hcov : ∀ v w : E, ⟪v, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * (S v) x ∂μ)
    {J_inv : E →L[ℝ] E} (hJ : fisherOperator S ∘L J_inv = ContinuousLinearMap.id ℝ E)
    (w : E) :
    ⟪J_inv w, w⟫_ℝ ≤ ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ := by
  simpa [ContinuousLinearMap.adjoint_id] using
    inner_fisherOperator_inv_le_integral hT (D := ContinuousLinearMap.id ℝ E) hcov hJ w

/-- Equality characterization in the unbiased Hilbert-space Cramér–Rao bound at `w : E`. -/
theorem inner_fisherOperator_inv_self_eq_integral_iff {S : E →L[ℝ] Lp ℝ 2 μ} {T : Ω → E}
    (hT : MemLp T 2 μ)
    (hcov : ∀ v w : E, ⟪v, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * (S v) x ∂μ)
    {J_inv : E →L[ℝ] E} (hJ : fisherOperator S ∘L J_inv = ContinuousLinearMap.id ℝ E)
    (w : E) :
    ⟪J_inv w, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ ↔
      (fun x ↦ ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ) =ᵐ[μ] S (J_inv w) := by
  simpa [ContinuousLinearMap.adjoint_id] using
    inner_fisherOperator_inv_eq_integral_iff hT (D := ContinuousLinearMap.id ℝ E) hcov hJ w

/-- Unbiased Hilbert-space Cramér–Rao inequality formulated with
`ProbabilityTheory.covarianceBilin (μ.map T) w w`. -/
theorem inner_fisherOperator_inv_self_le_covarianceBilin
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {S : E →L[ℝ] Lp ℝ 2 μ} {T : Ω → E} (hT : MemLp T 2 μ)
    (hcov : ∀ v w : E, ⟪v, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * (S v) x ∂μ)
    {J_inv : E →L[ℝ] E} (hJ : fisherOperator S ∘L J_inv = ContinuousLinearMap.id ℝ E)
    (w : E) :
    ⟪J_inv w, w⟫_ℝ ≤ ProbabilityTheory.covarianceBilin (μ.map T) w w := by
  rw [covarianceBilin_map_self_eq_integral hT w]
  exact inner_fisherOperator_inv_self_le_integral hT hcov hJ w

end InverseOperatorCramerRao

section MatrixCramerRao

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Finite-dimensional matrix Cramér–Rao Loewner inequality: when `(fisherMatrix S).PosDef` holds,
`T : Ω → (κ → ℝ)` has square-integrable coordinates, and `J : Matrix κ ι ℝ` satisfies
`w ⬝ᵥ (J *ᵥ v) = ∫ x, (w ⬝ᵥ (T x - m)) * (S v) x ∂μ` around `m a = ∫ y, T y a ∂μ`, one has
`w ⬝ᵥ ((J * (fisherMatrix S)⁻¹ * Jᵀ) *ᵥ w) ≤ ∫ x, (w ⬝ᵥ (T x - m)) ^ 2 ∂μ` for all `w : κ → ℝ`. -/
theorem dotProduct_mulVec_fisherMatrix_inv_le_integral {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ}
    (hS : (fisherMatrix S).PosDef) {T : Ω → (κ → ℝ)} (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 μ)
    {J : Matrix κ ι ℝ}
    (hcov : ∀ (v : ι → ℝ) (w : κ → ℝ),
      w ⬝ᵥ (J *ᵥ v) = ∫ x, (w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)) * (S v) x ∂μ)
    (w : κ → ℝ) :
    w ⬝ᵥ ((J * (fisherMatrix S)⁻¹ * Jᵀ) *ᵥ w) ≤
      ∫ x, (w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)) ^ 2 ∂μ := by
  set m : κ → ℝ := fun a ↦ ∫ y, T y a ∂μ
  set v : ι → ℝ := (fisherMatrix S)⁻¹ *ᵥ (Jᵀ *ᵥ w)
  have h_sum_lp : ∀ s : Finset κ, MemLp (fun x ↦ ∑ a ∈ s, w a * (T x a - m a)) 2 μ := by
    intro s; classical
    refine Finset.induction_on s (by simp) fun a s ha hs ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact (((hT a).sub (memLp_const (m a))).const_mul (w a)).add hs
  have h_proj_lp : MemLp (fun x ↦ w ⬝ᵥ (T x - m)) 2 μ := h_sum_lp Finset.univ
  set h_w : Lp ℝ 2 μ := h_proj_lp.toLp (fun x ↦ w ⬝ᵥ (T x - m))
  have hI_unit : IsUnit (fisherMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det (fisherMatrix S)).mp hS.isUnit
  have hIv : fisherMatrix S *ᵥ v = Jᵀ *ᵥ w := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (fisherMatrix S) hI_unit, Matrix.one_mulVec]
  have hquad_eq : w ⬝ᵥ ((J * (fisherMatrix S)⁻¹ * Jᵀ) *ᵥ w) = v ⬝ᵥ (Jᵀ *ᵥ w) := by
    calc w ⬝ᵥ ((J * (fisherMatrix S)⁻¹ * Jᵀ) *ᵥ w)
        = w ⬝ᵥ (J *ᵥ v) := by dsimp [v]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (w ᵥ* J) ⬝ᵥ v := Matrix.dotProduct_mulVec w J v
      _ = (Jᵀ *ᵥ w) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (Jᵀ *ᵥ w) := dotProduct_comm _ _
  have hnorm_Sv : ‖S v‖ ^ 2 = v ⬝ᵥ (Jᵀ *ᵥ w) := by
    rw [← dotProduct_mulVec_fisherMatrix_self, hIv]
  have hinner_eq : ⟪h_w, S v⟫_ℝ = v ⬝ᵥ (Jᵀ *ᵥ w) := by
    have hint : ⟪h_w, S v⟫_ℝ = ∫ x, (w ⬝ᵥ (T x - m)) * (S v) x ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h_proj_lp.coeFn_toLp] with x hx; rw [hx]; simp [mul_comm]
    rw [hint, ← hcov v w, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
  have hnorm_hw : ‖h_w‖ ^ 2 = ∫ x, (w ⬝ᵥ (T x - m)) ^ 2 ∂μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using h_proj_lp.norm_toLp_sq
  have hsub_nonneg : 0 ≤ ‖h_w - S v‖ ^ 2 := sq_nonneg _
  have hexpand : ‖h_w - S v‖ ^ 2 = ‖h_w‖ ^ 2 - 2 * ⟪h_w, S v⟫_ℝ + ‖S v‖ ^ 2 := by
    simpa [sq] using norm_sub_sq_real h_w (S v)
  rw [hexpand, hnorm_hw, hinner_eq, hnorm_Sv] at hsub_nonneg
  linarith [hquad_eq]

end MatrixCramerRao

/-! ### Nontrivial Two-Parameter Witnesses on `Fin 2 → ℝ` and `Bool × Bool` -/

section Witnesses

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def prodTilt (u : ℝ) : ℝ := u / (2 * (1 + u ^ 2))

private lemma prodTilt_zero : prodTilt 0 = 0 := by simp [prodTilt]

private lemma factor_bounds (u : ℝ) (b : Bool) :
    1 / 2 ≤ 1 + 2 * prodTilt u * boolSign b ∧ 1 + 2 * prodTilt u * boolSign b ≤ 3 / 2 := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  have heq : 2 * prodTilt u = u / (1 + u ^ 2) := by rw [prodTilt]; field_simp
  have habs : |2 * prodTilt u| ≤ 1 / 2 := by
    rw [heq, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    nlinarith [sq_nonneg (1 - |u|), sq_abs u]
  rw [abs_le] at habs
  cases b <;> simp only [boolSign, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

private noncomputable def unifBoolProd : Measure (Bool × Bool) :=
  (4⁻¹ : ℝ≥0∞) • Measure.count

private lemma isProbabilityMeasure_unifBoolProd : IsProbabilityMeasure unifBoolProd := by
  refine ⟨?_⟩
  rw [unifBoolProd, smul_apply, Measure.count_univ, smul_eq_mul]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_bool, Nat.reduceMul,
    Nat.cast_ofNat, ENat.toENNReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma integral_unifBoolProd (f : Bool × Bool → ℝ) :
    ∫ x, f x ∂unifBoolProd = 4⁻¹ * ∑ x : Bool × Bool, f x := by
  have : IsProbabilityMeasure unifBoolProd := isProbabilityMeasure_unifBoolProd
  rw [integral_fintype Integrable.of_finite]
  have hsing : ∀ x : Bool × Bool, unifBoolProd.real {x} • f x = 4⁻¹ * f x := fun x ↦ by
    simp [unifBoolProd, Measure.real, smul_apply]
  simp_rw [hsing, ← Finset.mul_sum]

private noncomputable def prodDensity (θ : Fin 2 → ℝ) (x : Bool × Bool) : ℝ :=
  (1 + 2 * prodTilt (θ 0) * boolSign x.1) * (1 + 2 * prodTilt (θ 1) * boolSign x.2)

private lemma prodDensity_zero (x : Bool × Bool) : prodDensity 0 x = 1 := by
  simp [prodDensity, prodTilt_zero]

private lemma prodDensity_nonneg (θ : Fin 2 → ℝ) (x : Bool × Bool) : 0 ≤ prodDensity θ x :=
  mul_nonneg (by linarith [(factor_bounds (θ 0) x.1).1])
    (by linarith [(factor_bounds (θ 1) x.2).1])

private noncomputable def prodModel (θ : Fin 2 → ℝ) : Measure (Bool × Bool) :=
  unifBoolProd.withDensity fun x ↦ ENNReal.ofReal (prodDensity θ x)

private lemma prodModel_zero_eq : prodModel 0 = unifBoolProd := by
  have h1 : (fun x : Bool × Bool ↦ ENNReal.ofReal (prodDensity 0 x)) = 1 := by
    ext x; simp [prodDensity_zero]
  rw [prodModel, h1, withDensity_one]

private lemma isProbabilityMeasure_prodModel (θ : Fin 2 → ℝ) :
    IsProbabilityMeasure (prodModel θ) := by
  have : IsProbabilityMeasure unifBoolProd := isProbabilityMeasure_unifBoolProd
  have hsum : ∑ x : Bool × Bool, prodDensity θ x = 4 := by
    rw [Fintype.sum_prod_type]
    simp only [prodDensity, Fintype.sum_bool, boolSign, ↓reduceIte, Bool.false_eq_true]
    ring
  refine ⟨?_⟩
  rw [prodModel, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ (prodDensity_nonneg θ)),
    integral_unifBoolProd, hsum]
  norm_num

private noncomputable def prodScoreOp (μ : Measure (Bool × Bool)) [IsFiniteMeasure μ] :
    (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight
      ((MemLp.of_discrete (p := 2)).toLp (fun x : Bool × Bool ↦ boolSign x.1)) +
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight
      ((MemLp.of_discrete (p := 2)).toLp (fun x : Bool × Bool ↦ boolSign x.2))

private lemma ae_eq_prodScoreOp (μ : Measure (Bool × Bool)) [IsFiniteMeasure μ]
    (v : Fin 2 → ℝ) :
    ∀ᵐ x ∂μ, (prodScoreOp μ v) x = v 0 * boolSign x.1 + v 1 * boolSign x.2 := by
  set g1 : Lp ℝ 2 μ := (MemLp.of_discrete (p := 2)).toLp (fun x : Bool × Bool ↦ boolSign x.1)
  set g2 : Lp ℝ 2 μ := (MemLp.of_discrete (p := 2)).toLp (fun x : Bool × Bool ↦ boolSign x.2)
  have h1 : ∀ᵐ x ∂μ, g1 x = boolSign x.1 :=
    (MemLp.of_discrete (p := 2) (μ := μ) (f := fun x : Bool × Bool ↦ boolSign x.1)).coeFn_toLp
  have h2 : ∀ᵐ x ∂μ, g2 x = boolSign x.2 :=
    (MemLp.of_discrete (p := 2) (μ := μ) (f := fun x : Bool × Bool ↦ boolSign x.2)).coeFn_toLp
  filter_upwards [Lp.coeFn_add (v 0 • g1) (v 1 • g2), Lp.coeFn_smul (v 0) g1,
    Lp.coeFn_smul (v 1) g2, h1, h2] with x hxadd hx1 hx2 hf1 hf2
  change ((v 0 • g1) + (v 1 • g2)) x = _
  rw [hxadd, Pi.add_apply, hx1, hx2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hf1, hf2]

private lemma fisherMatrix_prodScoreOp (μ : Measure (Bool × Bool)) [IsFiniteMeasure μ]
    (hμ : μ = unifBoolProd) :
    fisherMatrix (prodScoreOp μ) = 1 := by
  ext i j
  let ei : Fin 2 → ℝ := Pi.single i 1
  let ej : Fin 2 → ℝ := Pi.single j 1
  rw [fisherMatrix_apply, L2.inner_def]
  have hcongr : ∫ x, ⟪(prodScoreOp μ ei) x, (prodScoreOp μ ej) x⟫_ℝ ∂μ =
      ∫ x, (ei 0 * boolSign x.1 + ei 1 * boolSign x.2) *
        (ej 0 * boolSign x.1 + ej 1 * boolSign x.2) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_prodScoreOp μ ei, ae_eq_prodScoreOp μ ej] with x hxi hxj
    rw [hxi, hxj, RCLike.inner_apply, conj_trivial, mul_comm]
  change ∫ x, ⟪(prodScoreOp μ ei) x, (prodScoreOp μ ej) x⟫_ℝ ∂μ = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  rw [hcongr, hμ, integral_unifBoolProd, Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j <;> norm_num [ei, ej, boolSign, Fintype.sum_bool, Matrix.one_apply]

private lemma hasLinearScoreOpAt_prodModel {θ : Fin 2 → ℝ} [IsProbabilityMeasure (prodModel θ)]
    (hθ : θ = 0) :
    HasLinearScoreOpAt prodModel θ (prodScoreOp (prodModel θ)) := by
  have : IsProbabilityMeasure unifBoolProd := isProbabilityMeasure_unifBoolProd
  rw [hasLinearScoreOpAt_iff]
  intro v
  rw [hasDirectionalScoreAt_iff]
  refine ⟨inferInstance, Eventually.of_forall fun t ↦ isProbabilityMeasure_prodModel (θ + t • v),
    ?_⟩
  let s : (Bool × Bool) → ℝ := fun x ↦ v 0 * boolSign x.1 + v 1 * boolSign x.2
  let f_v : (Bool × Bool) → ℝ := prodScoreOp (prodModel θ) v
  have hscore_ae : ∀ᵐ x ∂unifBoolProd, f_v x = s x := by
    have h0 : (prodModel θ) {x | ¬ f_v x = s x} = 0 :=
      ae_iff.mp (ae_eq_prodScoreOp (prodModel θ) v)
    have hm : prodModel θ = unifBoolProd := by rw [hθ, prodModel_zero_eq]
    exact ae_iff.mpr
      ((congrArg (fun ν : Measure (Bool × Bool) ↦ ν {x | ¬ f_v x = s x}) hm.symm).trans h0)
  have hrem : ∀ t : ℝ,
      t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (prodModel θ) (prodModel (θ + t • v)) t
          (prodScoreOp (prodModel θ) v) =
        4⁻¹ * ∑ x : Bool × Bool, (t⁻¹ * (√(prodDensity (t • v) x) - 1 - (t / 2) * s x)) ^ 2 := by
    intro t
    have : IsProbabilityMeasure (prodModel (θ + t • v)) :=
      isProbabilityMeasure_prodModel (θ + t • v)
    have hac0 : prodModel θ ≪ unifBoolProd := by rw [hθ, prodModel_zero_eq]
    have hact : prodModel (θ + t • v) ≪ unifBoolProd := withDensity_absolutelyContinuous _ _
    rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac hac0 hact t (prodScoreOp (prodModel θ) v),
      ← integral_const_mul]
    have hzero_rn : (prodModel θ).rnDeriv unifBoolProd =ᵐ[unifBoolProd] 1 := by
      rw [hθ, prodModel_zero_eq]; exact Measure.rnDeriv_self unifBoolProd
    have ht_rn : (prodModel (θ + t • v)).rnDeriv unifBoolProd =ᵐ[unifBoolProd]
        fun x ↦ ENNReal.ofReal (prodDensity (θ + t • v) x) :=
      Measure.rnDeriv_withDensity unifBoolProd Measurable.of_discrete
    have hint_eq :
        ∫ x, t⁻¹ ^ 2 *
            (√(((prodModel (θ + t • v)).rnDeriv unifBoolProd x).toReal) -
              √(((prodModel θ).rnDeriv unifBoolProd x).toReal) -
              (t / 2) * f_v x *
                √(((prodModel θ).rnDeriv unifBoolProd x).toReal)) ^ 2 ∂unifBoolProd =
          ∫ x, (t⁻¹ * (√(prodDensity (t • v) x) - 1 - (t / 2) * s x)) ^ 2 ∂unifBoolProd := by
      refine integral_congr_ae ?_
      filter_upwards [hzero_rn, ht_rn, hscore_ae] with x hx0 hxt hxv
      have hx0' : (prodModel θ).rnDeriv unifBoolProd x = 1 := hx0
      rw [hx0', hxt, ENNReal.toReal_one, Real.sqrt_one, mul_one,
        ENNReal.toReal_ofReal (prodDensity_nonneg (θ + t • v) x), hθ, zero_add, hxv]
      ring
    change ∫ x, t⁻¹ ^ 2 *
        (√(((prodModel (θ + t • v)).rnDeriv unifBoolProd x).toReal) -
          √(((prodModel θ).rnDeriv unifBoolProd x).toReal) -
          (t / 2) * f_v x *
            √(((prodModel θ).rnDeriv unifBoolProd x).toReal)) ^ 2 ∂unifBoolProd = _
    rw [hint_eq, integral_unifBoolProd]
  have hpt : ∀ x : Bool × Bool,
      Tendsto (fun t : ℝ ↦ (t⁻¹ * (√(prodDensity (t • v) x) - 1 - (t / 2) * s x)) ^ 2)
        (𝓝[≠] 0) (𝓝 0) := fun x ↦ by
    let num : ℝ → ℝ := fun t ↦
      (v 0 * boolSign x.1) / (1 + (t * v 0) ^ 2) +
        (v 1 * boolSign x.2) / (1 + (t * v 1) ^ 2) +
        t * ((v 0 * boolSign x.1) * (v 1 * boolSign x.2)) /
          ((1 + (t * v 0) ^ 2) * (1 + (t * v 1) ^ 2))
    let q : ℝ → ℝ := fun t ↦ num t / (√(prodDensity (t • v) x) + 1) - (1 / 2) * s x
    have hq_cont : Continuous q := by
      have htilt_cont : Continuous prodTilt := by
        change Continuous (fun u : ℝ ↦ u / (2 * (1 + u ^ 2)))
        fun_prop (disch := intro u; positivity)
      have hdens_cont : Continuous (fun t : ℝ ↦ prodDensity (t • v) x) := by
        dsimp [prodDensity]
        exact ((continuous_const.add ((continuous_const.mul
          (htilt_cont.comp (continuous_id.mul continuous_const))).mul continuous_const)).mul
          (continuous_const.add ((continuous_const.mul
            (htilt_cont.comp (continuous_id.mul continuous_const))).mul continuous_const)))
      have hnum_cont : Continuous num := by dsimp [num]; fun_prop (disch := intro t; positivity)
      dsimp [q]
      exact (hnum_cont.div ((Real.continuous_sqrt.comp hdens_cont).add continuous_const)
        fun t ↦ by change √(prodDensity (t • v) x) + 1 ≠ 0; positivity).sub continuous_const
    have hq0 : q 0 = 0 := by
      have hd0 : prodDensity ((0 : ℝ) • v) x = 1 := by simpa using prodDensity_zero x
      dsimp [q, num, s]; rw [hd0, Real.sqrt_one]; norm_num; ring
    have h1 : Tendsto q (𝓝[≠] 0) (𝓝 (q 0)) := (hq_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [hq0] at h1
    refine (by simpa using h1.pow 2 : Tendsto (fun t ↦ q t ^ 2) (𝓝[≠] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have hpos : 0 ≤ prodDensity (t • v) x := prodDensity_nonneg (t • v) x
    have hden_pos : 0 < √(prodDensity (t • v) x) + 1 := by positivity
    have hrat : √(prodDensity (t • v) x) - 1 = (t * num t) / (√(prodDensity (t • v) x) + 1) := by
      rw [eq_div_iff hden_pos.ne']
      calc (√(prodDensity (t • v) x) - 1) * (√(prodDensity (t • v) x) + 1)
          = √(prodDensity (t • v) x) ^ 2 - 1 := by ring
        _ = prodDensity (t • v) x - 1 := by rw [Real.sq_sqrt hpos]
        _ = t * num t := by
            dsimp [prodDensity, prodTilt, num]
            have d0 : 0 < 1 + (t * v 0) ^ 2 := by positivity
            have d1 : 0 < 1 + (t * v 1) ^ 2 := by positivity
            field_simp [d0.ne', d1.ne']; ring
    congr 1; dsimp [q]; rw [hrat]; field_simp [ht0, hden_pos.ne']
  simp_rw [hrem, Fintype.sum_prod_type, Fintype.sum_bool]
  have hsum4 := ((hpt (true, true)).add (hpt (true, false))).add
    ((hpt (false, true)).add (hpt (false, false)))
  simpa using hsum4.const_mul 4⁻¹

/-- Positive non-vacuity witness on `Fin 2 → ℝ` and `Bool × Bool`: there exist a two-parameter
probability model `P : (Fin 2 → ℝ) → Measure (Bool × Bool)` and a continuous linear score
operator `S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (P 0)` satisfying `HasLinearScoreOpAt P 0 S` with
`fisherMatrix S = 1` and `(fisherMatrix S).PosDef`. -/
theorem exists_hasLinearScoreOpAt_posDef_fin2 :
    ∃ (P : (Fin 2 → ℝ) → Measure (Bool × Bool)) (S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (P 0)),
      HasLinearScoreOpAt P 0 S ∧ fisherMatrix S = 1 ∧ (fisherMatrix S).PosDef := by
  have : IsProbabilityMeasure (prodModel 0) := isProbabilityMeasure_prodModel 0
  have hmat := fisherMatrix_prodScoreOp (prodModel 0) prodModel_zero_eq
  exact ⟨prodModel, prodScoreOp (prodModel 0), hasLinearScoreOpAt_prodModel rfl, hmat,
    hmat.symm ▸ Matrix.PosDef.one⟩

/-- Negative non-tautology witness for `HasLinearScoreOpAt` on `Fin 2 → ℝ` and `Bool × Bool`:
there exist a probability model `P : (Fin 2 → ℝ) → Measure (Bool × Bool)` admitting a valid linear
score operator `S` at `0` together with a nonzero operator `L : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (P 0)`
satisfying `¬ HasLinearScoreOpAt P 0 L`. -/
theorem exists_not_hasLinearScoreOpAt_fin2 :
    ∃ (P : (Fin 2 → ℝ) → Measure (Bool × Bool))
      (S L : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (P 0)),
      HasLinearScoreOpAt P 0 S ∧ L ≠ 0 ∧ ¬ HasLinearScoreOpAt P 0 L := by
  have : IsProbabilityMeasure (prodModel 0) := isProbabilityMeasure_prodModel 0
  let u1 : Lp ℝ 2 (prodModel 0) :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (prodModel 0) Set.univ) (1 : ℝ)
  let L : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (prodModel 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight u1
  have hu1_int : ∫ x, u1 x ∂(prodModel 0) = 1 := by
    have h1 := L2.inner_indicatorConstLp_one (𝕜 := ℝ)
      MeasurableSet.univ (measure_ne_top (prodModel 0) Set.univ) u1
    have h2 := L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (μ := prodModel 0)
      MeasurableSet.univ MeasurableSet.univ
    rw [setIntegral_univ] at h1
    rw [Set.univ_inter, probReal_univ] at h2
    exact h1.symm.trans h2
  refine ⟨prodModel, prodScoreOp (prodModel 0), L, hasLinearScoreOpAt_prodModel rfl, ?_, ?_⟩
  · intro hL0
    have heval : L (Pi.single 0 1) = 0 := by rw [hL0]; simp
    have hL1 : L (Pi.single 0 1) = u1 := by simp [L]
    rw [hL1] at heval
    have hint0 : ∫ x, u1 x ∂(prodModel 0) = 0 := by
      rw [heval, integral_congr_ae (Lp.coeFn_zero ℝ 2 (prodModel 0))]; simp
    linarith
  · intro hscore
    have hz := hscore.integral_eq_zero (Pi.single 0 1)
    have hL1 : L (Pi.single 0 1) = u1 := by simp [L]
    rw [hL1, hu1_int] at hz; norm_num at hz

/-- Rank-one separation witness on `Fin 2 → ℝ` and `Bool × Bool`: there exist a two-parameter
probability model `P : (Fin 2 → ℝ) → Measure (Bool × Bool)` and a nonzero continuous linear score
operator `S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (P 0)` satisfying `HasLinearScoreOpAt P 0 S` whose Fisher
information matrix is positive semidefinite yet NOT strictly positive definite. -/
theorem exists_posSemidef_not_posDef_fisherMatrix_fin2 :
    ∃ (P : (Fin 2 → ℝ) → Measure (Bool × Bool)) (S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (P 0)),
      HasLinearScoreOpAt P 0 S ∧ S ≠ 0 ∧ (fisherMatrix S).PosSemidef ∧
        ¬ (fisherMatrix S).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (Matrix.mulVecLin M).toContinuousLinearMap
  have hA0 : A 0 = 0 := map_zero A
  have : IsProbabilityMeasure (prodModel (A 0)) := isProbabilityMeasure_prodModel (A 0)
  let P' : (Fin 2 → ℝ) → Measure (Bool × Bool) := prodModel ∘ A
  let S0 : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (prodModel (A 0)) := prodScoreOp (prodModel (A 0))
  let S' : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (prodModel (A 0)) := S0.comp A
  have hscore' : HasLinearScoreOpAt P' 0 S' :=
    (hasLinearScoreOpAt_prodModel hA0).comp_continuousLinearMap
  have hmat : fisherMatrix S' = M := by
    have h0 : fisherMatrix S0 = 1 :=
      fisherMatrix_prodScoreOp (prodModel (A 0)) (by rw [hA0, prodModel_zero_eq])
    have hcomp := fisherMatrix_comp_mulVecLin S0 M
    change fisherMatrix S' = Mᵀ * fisherMatrix S0 * M at hcomp
    rw [hcomp, h0, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]
  refine ⟨P', S', hscore', ?_, posSemidef_fisherMatrix S', ?_⟩
  · intro hS0
    have hM0 : M 0 0 = 0 := by rw [← hmat, hS0, fisherMatrix_zero, Matrix.zero_apply]
    simp [M] at hM0
  · intro hpos
    have hd : 0 < (fisherMatrix S') 1 1 := hpos.diag_pos (i := 1)
    rw [hmat] at hd; simp [M] at hd

/-- Active efficiency witness for the Hilbert-space Cramér–Rao theorem on
`EuclideanSpace ℝ (Fin 2)` over `Bool × Bool`: there exist a probability measure `μ`, an
injective continuous linear score operator `S` with
`fisherOperator S = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))`, and a centered
square-integrable observable `T : Bool × Bool → EuclideanSpace ℝ (Fin 2)` satisfying the exact
unbiased cross-covariance identity and achieving Cramér–Rao equality in every direction `w`. -/
theorem exists_cramerRao_equality_fin2 :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (S : EuclideanSpace ℝ (Fin 2) →L[ℝ] Lp ℝ 2 μ)
      (T : Bool × Bool → EuclideanSpace ℝ (Fin 2)),
      MemLp T 2 μ ∧
      fisherOperator S = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ v w : EuclideanSpace ℝ (Fin 2),
        ⟪v, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * (S v) x ∂μ) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2),
        ⟪w, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ ^ 2 ∂μ) := by
  have hprob : IsProbabilityMeasure unifBoolProd := isProbabilityMeasure_unifBoolProd
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let S : EuclideanSpace ℝ (Fin 2) →L[ℝ] Lp ℝ 2 unifBoolProd :=
    (prodScoreOp unifBoolProd).comp e.toContinuousLinearMap
  let T : Bool × Bool → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then boolSign x.1 else boolSign x.2
  have hT_lp : MemLp T 2 unifBoolProd := MemLp.of_discrete
  have hT_mean : ∫ y, T y ∂unifBoolProd = 0 := by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [inner_zero_right, ← integral_inner Integrable.of_finite, integral_unifBoolProd,
      Fintype.sum_prod_type]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      T, Fintype.sum_bool, boolSign, ↓reduceIte, Bool.false_eq_true, Fin.isValue, one_ne_zero]
    ring
  have hfisher_id : fisherOperator S = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [inner_fisherOperator_left, ContinuousLinearMap.id_apply, fisherBilin_comp,
      ← dotProduct_mulVec_fisherMatrix, fisherMatrix_prodScoreOp unifBoolProd rfl,
      Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  have hTeq : ∀ w : EuclideanSpace ℝ (Fin 2),
      (fun x : Bool × Bool ↦ ⟪w, T x - ∫ y, T y ∂unifBoolProd⟫_ℝ) =ᵐ[unifBoolProd] S w := by
    intro w
    filter_upwards [ae_eq_prodScoreOp unifBoolProd (e w)] with x hx
    change ⟪w, T x - ∫ y, T y ∂unifBoolProd⟫_ℝ = (prodScoreOp unifBoolProd (e w)) x
    rw [hT_mean, sub_zero, hx, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two]
    simp [T, e, mul_comm]
  have hcov : ∀ v w : EuclideanSpace ℝ (Fin 2),
      ⟪v, w⟫_ℝ = ∫ x, ⟪w, T x - ∫ y, T y ∂unifBoolProd⟫_ℝ * (S v) x ∂unifBoolProd := by
    intro v w
    have hint : ∫ x, ⟪w, T x - ∫ y, T y ∂unifBoolProd⟫_ℝ * (S v) x ∂unifBoolProd =
        fisherBilin S w v := by
      rw [fisherBilin_apply_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hTeq w] with x hx; rw [hx]
    rw [hint, ← inner_fisherOperator_left, hfisher_id, ContinuousLinearMap.id_apply,
      real_inner_comm]
  refine ⟨unifBoolProd, hprob, S, T, hT_lp, hfisher_id, hcov, fun w ↦ ?_⟩
  have hJ : fisherOperator S ∘L ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [hfisher_id]; rfl
  exact (inner_fisherOperator_inv_self_eq_integral_iff hT_lp hcov hJ w).mpr (hTeq w)

end Witnesses

end InformationTheory
