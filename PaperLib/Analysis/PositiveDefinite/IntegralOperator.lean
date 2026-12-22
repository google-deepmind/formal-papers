module

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Scalar RKHS `L²`-Inclusion, Integral Operators, and Hilbert–Schmidt Compactness

This module develops the scalar reproducing kernel Hilbert space (RKHS) `L²`-inclusion operator
`I_k : H →L[ℝ] Lp ℝ 2 μ`, its Hilbert-space adjoint `I_k† : Lp ℝ 2 μ →L[ℝ] H`, and the associated
self-adjoint, positive, Hilbert–Schmidt, compact integral operators
`L_H = I_k† ∘ I_k : H →L[ℝ] H` and `L_{L2} = I_k ∘ I_k† : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` on a
probability space `(Z, μ)`, building directly on Mathlib's `RKHS ℝ H Z ℝ` interface,
`PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge`, `TauCeti`'s real continuous functional
calculus (`CFC.sqrt`), and `TauCeti`'s Hilbert–Schmidt column representation
(`HilbertBasis.columnOperator`).

For a uniformly bounded scalar kernel `k(z, z) ≤ κ ^ 2` (`0 ≤ κ`), the inclusion `I_k` has
operator norm at most `κ`, the operators `L_H` and `L_{L2}` share the same operator norm
`‖L_H‖ = ‖L_{L2}‖ ≤ κ ^ 2`, and the positive square root satisfies the isometric identity
`‖CFC.sqrt L_H f‖ = ‖I_k f‖`. When `z ↦ rankOneKer H z` is Bochner integrable, `L_H` coincides
with the population covariance operator `RKHS.covOp H μ`. Representing each rank-one kernel
operator `rankOneKer H z` by its `ℓ²(ι, H)` column family `rankOneKerCols b z` relative to any
Hilbert basis `b` of `H` gives Bochner integrability in `ℓ²(ι, H)`, exact reconstruction
`b.columnOperator (∫ z, rankOneKerCols b z ∂μ) = L_H`, Hilbert–Schmidt norm bounds and compactness
of `I_k`, `L_H`, `L_{L2}`, and `RKHS.empiricalCovOp H z`, and the empirical-to-population operator
perturbation bound in terms of the `ℓ²(ι, H)` sample average.

## Main declarations

* `RKHS.scalarKerVec`, `RKHS.scalarKernel`, `RKHS.rankOneKer`,
  `RKHS.isScalarIdKernel_scalarKernel`, `RKHS.empiricalCovOp_eq_average_rankOneKer`:
  scalar RKHS kernel vectors, scalar reproducing kernel, rank-one kernel operators, and
  identification with `RKHS.empiricalCovOp`.
* `RKHS.aestronglyMeasurable_coe_of_aemeasurable_scalarKerVec`, `RKHS.inclusionL2`,
  `RKHS.integralOpH`, `RKHS.integralOpL2`, `RKHS.inclusionL2_adjoint_apply`,
  `RKHS.opNorm_integralOpH_eq_opNorm_integralOpL2`, `RKHS.norm_cfcSqrt_integralOpH_apply`,
  `RKHS.integralOpH_eq_covOp`:
  `L²`-inclusion, integral operators, kernel integral formula for `I_k†`, operator-norm identity
  and bounds, square-root norm identity, and equality with `RKHS.covOp`.
* `RKHS.rankOneCols`, `RKHS.continuous_rankOneCols`, `RKHS.rankOneKerCols`,
  `RKHS.columnOperator_rankOneKerCols`, `RKHS.hilbertSchmidtNorm_rankOneKer`,
  `RKHS.aestronglyMeasurable_rankOneKerCols`, `RKHS.aemeasurable_rankOneKerCols`,
  `RKHS.integrable_rankOneKerCols`, `RKHS.integrable_rankOneKer`,
  `RKHS.columnOperator_integral_rankOneKerCols`, `RKHS.hilbertSchmidtNorm_integralOpH_le`,
  `RKHS.hilbertSchmidtNorm_inclusionL2_le`, `RKHS.isCompactOperator_integralOpH`,
  `RKHS.isCompactOperator_inclusionL2`, `RKHS.isCompactOperator_integralOpL2`,
  `RKHS.isCompactOperator_empiricalCovOp`, `RKHS.opNorm_empiricalCovOp_le`,
  `RKHS.nonneg_empiricalCovOp`, `RKHS.opNorm_empiricalCovOp_sub_integralOpH_le`,
  `RKHS.exists_countable_hilbertBasis_real`, `RKHS.exists_separable_hilbertBasis_column_repr`:
  Hilbert–Schmidt `ℓ²(ι, H)` column representation, Bochner integrability, compactness, and
  empirical-vs-population norm domination.
* `RKHS.exists_nontrivial_integralOp_finTwo`:
  concrete nontrivial witness on `Fin 2` via `RKHS.OfKernel` with uniform probability measure.

## References

* Gilles Germain, *The general regularisation scheme applied to conditional density estimation*,
  arXiv:2605.09717 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace lp NNReal

namespace RKHS

/-! ### Scalar RKHS convenience API -/

section ScalarAPI

variable {Z : Type*}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Z ℝ]

/-- The reproducing kernel vector `k_z = kerFun H z 1 ∈ H` in a real scalar RKHS `H` on `Z`. -/
def scalarKerVec (z : Z) : H :=
  kerFun H z (1 : ℝ)

/-- Unfolding formula for `RKHS.scalarKerVec`. -/
theorem scalarKerVec_def (z : Z) : scalarKerVec H z = kerFun H z (1 : ℝ) := by rfl

/-- The real-valued reproducing kernel `k(z, z') = kernel H z z' 1` of a scalar RKHS `H` on `Z`. -/
def scalarKernel (z z' : Z) : ℝ :=
  kernel H z z' (1 : ℝ)

/-- Unfolding formula for `RKHS.scalarKernel`. -/
theorem scalarKernel_def (z z' : Z) : scalarKernel H z z' = kernel H z z' (1 : ℝ) := by rfl

/-- In a scalar RKHS, the kernel feature operator acts by scalar multiplication with
`scalarKerVec H z`. -/
theorem kerFun_apply_eq_smul_scalarKerVec (z : Z) (r : ℝ) :
    kerFun H z r = r • scalarKerVec H z := by
  rw [scalarKerVec_def, ← map_smul, smul_eq_mul, mul_one]

/-- Every real scalar RKHS has a separable kernel in the sense of `RKHS.IsScalarIdKernel` with
scalar kernel `scalarKernel H`. -/
theorem isScalarIdKernel_scalarKernel : IsScalarIdKernel H (scalarKernel H) := by
  rw [isScalarIdKernel_iff]
  intro x y
  ext
  simp [scalarKernel_def]

variable {H} in
/-- Right reproducing identity for a scalar RKHS: `⟪f, scalarKerVec H z⟫_ℝ = f z`. -/
@[simp, grind =]
theorem inner_scalarKerVec_right (f : H) (z : Z) : ⟪f, scalarKerVec H z⟫_ℝ = f z := by
  rw [scalarKerVec_def, inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]

variable {H} in
/-- Left reproducing identity for a scalar RKHS: `⟪scalarKerVec H z, f⟫_ℝ = f z`. -/
@[simp, grind =]
theorem inner_scalarKerVec_left (z : Z) (f : H) : ⟪scalarKerVec H z, f⟫_ℝ = f z := by
  rw [real_inner_comm, inner_scalarKerVec_right]

/-- Pointwise evaluation of a scalar kernel vector: `scalarKerVec H z z' = scalarKernel H z' z`. -/
@[simp, grind =]
theorem scalarKerVec_apply (z z' : Z) : scalarKerVec H z z' = scalarKernel H z' z := by
  rw [scalarKerVec_def, kerFun_apply, scalarKernel_def]

/-- Inner product of two scalar kernel vectors:
`⟪scalarKerVec H y, scalarKerVec H x⟫_ℝ = scalarKernel H x y`. -/
theorem inner_scalarKerVec_scalarKerVec (y x : Z) :
    ⟪scalarKerVec H y, scalarKerVec H x⟫_ℝ = scalarKernel H x y := by
  rw [inner_scalarKerVec_right, scalarKerVec_apply]

/-- Symmetry of the scalar reproducing kernel: `scalarKernel H z z' = scalarKernel H z' z`. -/
theorem scalarKernel_symm (z z' : Z) : scalarKernel H z z' = scalarKernel H z' z := by
  rw [← inner_scalarKerVec_scalarKerVec, real_inner_comm, inner_scalarKerVec_scalarKerVec]

/-- Nonnegativity of the scalar reproducing kernel on the diagonal: `0 ≤ scalarKernel H z z`. -/
theorem scalarKernel_diag_nonneg (z : Z) : 0 ≤ scalarKernel H z z := by
  rw [← inner_scalarKerVec_scalarKerVec]
  exact real_inner_self_nonneg

/-- Squared norm of a scalar kernel vector: `‖scalarKerVec H z‖ ^ 2 = scalarKernel H z z`. -/
theorem norm_scalarKerVec_sq (z : Z) : ‖scalarKerVec H z‖ ^ 2 = scalarKernel H z z := by
  rw [← real_inner_self_eq_norm_sq, inner_scalarKerVec_scalarKerVec]

/-- Norm of a scalar kernel vector: `‖scalarKerVec H z‖ = √(scalarKernel H z z)`. -/
theorem norm_scalarKerVec (z : Z) : ‖scalarKerVec H z‖ = Real.sqrt (scalarKernel H z z) := by
  rw [← norm_scalarKerVec_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Operator norm of `kerFun H z` equals the Hilbert-space norm of `scalarKerVec H z`. -/
theorem norm_kerFun_eq_norm_scalarKerVec (z : Z) : ‖kerFun H z‖ = ‖scalarKerVec H z‖ := by
  rw [(isScalarIdKernel_scalarKernel H).norm_kerFun z, norm_scalarKerVec]

variable {H} in
/-- Uniform norm bound on scalar kernel vectors from `scalarKernel H z z ≤ κ ^ 2` (`0 ≤ κ`). -/
theorem norm_scalarKerVec_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2) (z : Z) :
    ‖scalarKerVec H z‖ ≤ κ := by
  rw [norm_scalarKerVec]
  exact (Real.sqrt_le_sqrt (hbound z)).trans_eq (Real.sqrt_sq hκ)

variable {H} in
/-- Uniform operator-norm bound on `kerFun H z` from `scalarKernel H z z ≤ κ ^ 2` (`0 ≤ κ`). -/
theorem norm_kerFun_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2) (z : Z) :
    ‖kerFun H z‖ ≤ κ := by
  rw [norm_kerFun_eq_norm_scalarKerVec]
  exact norm_scalarKerVec_le hκ hbound z

variable {H} in
/-- Uniform off-diagonal bound `|scalarKernel H z z'| ≤ κ ^ 2` from `scalarKernel H x x ≤ κ ^ 2`
(`0 ≤ κ`). -/
theorem abs_scalarKernel_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2) (z z' : Z) :
    |scalarKernel H z z'| ≤ κ ^ 2 := by
  rw [← inner_scalarKerVec_scalarKerVec]
  calc |⟪scalarKerVec H z', scalarKerVec H z⟫_ℝ|
      ≤ ‖scalarKerVec H z'‖ * ‖scalarKerVec H z‖ := abs_real_inner_le_norm _ _
    _ ≤ κ * κ := mul_le_mul (norm_scalarKerVec_le hκ hbound z')
        (norm_scalarKerVec_le hκ hbound z) (norm_nonneg _) hκ
    _ = κ ^ 2 := (sq κ).symm

variable {H} in
/-- Pointwise evaluation bound `|f z| ≤ κ * ‖f‖` from `scalarKernel H x x ≤ κ ^ 2` (`0 ≤ κ`). -/
theorem abs_apply_le_of_scalarKernel_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2) (f : H) (z : Z) :
    |f z| ≤ κ * ‖f‖ := by
  rw [← inner_scalarKerVec_left z f]
  calc |⟪scalarKerVec H z, f⟫_ℝ|
      ≤ ‖scalarKerVec H z‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ ≤ κ * ‖f‖ := mul_le_mul_of_nonneg_right (norm_scalarKerVec_le hκ hbound z) (norm_nonneg f)

/-- Rank-one reproducing-kernel covariance operator at `z : Z`:
`rankOneKer H z = (kerFun H z).comp (eval H z) : H →L[ℝ] H`. -/
def rankOneKer (z : Z) : H →L[ℝ] H :=
  (kerFun H z).comp (eval H z)

/-- Unfolding formula for `RKHS.rankOneKer`. -/
theorem rankOneKer_def (z : Z) : rankOneKer H z = (kerFun H z).comp (eval H z) := by rfl

variable {H} in
/-- Action of `RKHS.rankOneKer`: `rankOneKer H z f = f z • scalarKerVec H z`. -/
@[simp, grind =]
theorem rankOneKer_apply (z : Z) (f : H) :
    rankOneKer H z f = f z • scalarKerVec H z := by
  rw [rankOneKer_def, comp_apply, eval_apply, kerFun_apply_eq_smul_scalarKerVec]

private lemma rankOneKer_eq_rankOne (z : Z) :
    rankOneKer H z = rankOne ℝ (scalarKerVec H z) (scalarKerVec H z) := by
  ext f
  rw [rankOneKer_apply, rankOne_apply, inner_scalarKerVec_left]

/-- Exact operator norm of the rank-one kernel operator: `‖rankOneKer H z‖ = scalarKernel H z z`. -/
theorem opNorm_rankOneKer (z : Z) : ‖rankOneKer H z‖ = scalarKernel H z z := by
  rw [rankOneKer_eq_rankOne, norm_rankOne, ← sq, norm_scalarKerVec_sq]

variable {H} in
/-- Uniform operator-norm bound `‖rankOneKer H z‖ ≤ κ ^ 2` from `scalarKernel H x x ≤ κ ^ 2`. -/
theorem opNorm_rankOneKer_le {κ : ℝ}
    (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2) (z : Z) :
    ‖rankOneKer H z‖ ≤ κ ^ 2 := by
  rw [opNorm_rankOneKer]
  exact hbound z

/-- Positivity of `rankOneKer H z`. -/
theorem isPositive_rankOneKer (z : Z) : (rankOneKer H z).IsPositive := by
  rw [rankOneKer_def, kerFun_eq_adjoint_eval]
  exact isPositive_adjoint_comp_self (eval H z)

/-- Self-adjointness of `rankOneKer H z`. -/
theorem isSelfAdjoint_rankOneKer (z : Z) : IsSelfAdjoint (rankOneKer H z) :=
  (isPositive_rankOneKer H z).isSelfAdjoint

/-- Nonnegativity of `rankOneKer H z` in the Loewner star order on `H →L[ℝ] H`. -/
theorem nonneg_rankOneKer (z : Z) : 0 ≤ rankOneKer H z :=
  nonneg_iff_isPositive.mpr (isPositive_rankOneKer H z)

/-- Every rank-one kernel operator `rankOneKer H z` is compact. -/
theorem isCompactOperator_rankOneKer (z : Z) : IsCompactOperator (rankOneKer H z) := by
  rw [rankOneKer_def]
  exact (isCompactOperator_of_locallyCompactSpace_rng (kerFun H z)).comp_clm (eval H z)

/-- The empirical covariance operator on a scalar RKHS is the empirical average of the rank-one
kernel operators `rankOneKer H (z i)`. -/
theorem empiricalCovOp_eq_average_rankOneKer {n : ℕ} (z : Fin n → Z) :
    empiricalCovOp H z = (n : ℝ)⁻¹ • ∑ i : Fin n, rankOneKer H (z i) := by
  simp only [empiricalCovOp_def, rankOneKer_def]

end ScalarAPI

/-! ### `L²`-inclusion and integral operators -/

section InclusionAndIntegralOp

variable {Z : Type*} [MeasurableSpace Z]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Z ℝ]

/-- If `H` is equipped with its Borel σ-algebra and the feature map `scalarKerVec H : Z → H` is
`AEMeasurable`, then every function `f : H` is `AEStronglyMeasurable` with respect to `μ`. -/
theorem aestronglyMeasurable_coe_of_aemeasurable_scalarKerVec [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Z} (hker : AEMeasurable (scalarKerVec H) μ) (f : H) :
    AEStronglyMeasurable (fun z : Z ↦ f z) μ := by
  have hcomp : (fun z : Z ↦ f z) = (fun v : H ↦ ⟪v, f⟫_ℝ) ∘ scalarKerVec H :=
    funext fun z ↦ (inner_scalarKerVec_left z f).symm
  rw [hcomp]
  have hcont : Continuous (fun v : H ↦ ⟪v, f⟫_ℝ) :=
    continuous_inner.comp (continuous_id.prodMk continuous_const)
  exact (hcont.measurable.comp_aemeasurable hker).aestronglyMeasurable

private lemma memLp_coe_of_scalarKernel_le {μ : Measure Z} [IsProbabilityMeasure μ] {κ : ℝ}
    (hκ : 0 ≤ κ) (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Z ↦ f z) μ) (f : H) :
    MemLp (fun z : Z ↦ f z) 2 μ :=
  MemLp.of_bound (hmeas f) (κ * ‖f‖) (Filter.Eventually.of_forall fun z ↦ by
    simpa [Real.norm_eq_abs] using abs_apply_le_of_scalarKernel_le hκ hbound f z)

private lemma norm_toLp_coe_le {μ : Measure Z} [IsProbabilityMeasure μ] {κ : ℝ}
    (hκ : 0 ≤ κ) (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Z ↦ f z) μ) (f : H) :
    ‖(memLp_coe_of_scalarKernel_le hκ hbound hmeas f).toLp (fun z : Z ↦ f z)‖ ≤ κ * ‖f‖ := by
  have hmem := memLp_coe_of_scalarKernel_le hκ hbound hmeas f
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hκ (norm_nonneg f))).mp ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : ∫ z, ⟪hmem.toLp (fun x ↦ f x) z, hmem.toLp (fun x ↦ f x) z⟫_ℝ ∂μ =
      ∫ z, (f z) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with z hz
    rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hae]
  calc ∫ z, (f z) ^ 2 ∂μ
      ≤ ∫ _z : Z, (κ * ‖f‖) ^ 2 ∂μ := by
        refine integral_mono hmem.integrable_sq (integrable_const _) fun z ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_of_scalarKernel_le hκ hbound f z) 2
    _ = (κ * ‖f‖) ^ 2 := by simp

variable (H) in
/-- The continuous `L²`-inclusion operator `I_k : H →L[ℝ] Lp ℝ 2 μ` sending each `f : H` to its
equivalence class in `Lp ℝ 2 μ`, under a uniform diagonal kernel bound `scalarKernel H z z ≤ κ ^ 2`
(`0 ≤ κ`) on a probability space `(Z, μ)`. -/
def inclusionL2 (μ : Measure Z) [IsProbabilityMeasure μ] {κ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Z ↦ f z) μ) :
    H →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_coe_of_scalarKernel_le hκ hbound hmeas f).toLp (fun z ↦ f z)
      map_add' := fun f g ↦ by
        have hcoe : (fun z : Z ↦ (f + g) z) = (fun z ↦ f z) + (fun z ↦ g z) := by
          ext z; simp
        simp only [hcoe]
        exact MemLp.toLp_add (memLp_coe_of_scalarKernel_le hκ hbound hmeas f)
          (memLp_coe_of_scalarKernel_le hκ hbound hmeas g)
      map_smul' := fun c f ↦ by
        have hcoe : (fun z : Z ↦ (c • f) z) = c • (fun z ↦ f z) := by
          ext z; simp
        simp only [RingHom.id_apply, hcoe]
        exact MemLp.toLp_const_smul c (memLp_coe_of_scalarKernel_le hκ hbound hmeas f) }
    κ (norm_toLp_coe_le hκ hbound hmeas)

variable (H) in
/-- The RKHS integral operator `L_H = I_k† ∘ I_k : H →L[ℝ] H`. -/
def integralOpH (μ : Measure Z) [IsProbabilityMeasure μ] {κ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Z ↦ f z) μ) :
    H →L[ℝ] H :=
  (inclusionL2 H μ hκ hbound hmeas).adjoint.comp (inclusionL2 H μ hκ hbound hmeas)

variable (H) in
/-- The `L²` integral operator `L_{L2} = I_k ∘ I_k† : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ`. -/
def integralOpL2 (μ : Measure Z) [IsProbabilityMeasure μ] {κ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Z ↦ f z) μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (inclusionL2 H μ hκ hbound hmeas).comp (inclusionL2 H μ hκ hbound hmeas).adjoint

section Properties

variable {μ : Measure Z} [IsProbabilityMeasure μ] {κ : ℝ} (hκ : 0 ≤ κ)
  (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
  (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Z ↦ f z) μ)

/-- Almost-everywhere representative of `inclusionL2`: for every `f : H`, the underlying function
of `inclusionL2 H μ hκ hbound hmeas f` agrees `μ`-almost everywhere with `f`. -/
theorem inclusionL2_coeFn (f : H) : (inclusionL2 H μ hκ hbound hmeas f : Z → ℝ) =ᵐ[μ] f :=
  (memLp_coe_of_scalarKernel_le hκ hbound hmeas f).coeFn_toLp

/-- Squared `L²`-norm of `inclusionL2 H μ hκ hbound hmeas f`:
`‖inclusionL2 H μ hκ hbound hmeas f‖ ^ 2 = ∫ z, (f z) ^ 2 ∂μ`. -/
theorem norm_inclusionL2_apply_sq (f : H) :
    ‖inclusionL2 H μ hκ hbound hmeas f‖ ^ 2 = ∫ z, (f z) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [inclusionL2_coeFn hκ hbound hmeas f] with z hz
  rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Inner product in `Lp ℝ 2 μ` of two embedded RKHS functions:
`⟪I_k f, I_k g⟫_ℝ = ∫ z, f z * g z ∂μ`. -/
theorem inner_inclusionL2 (f g : H) :
    ⟪inclusionL2 H μ hκ hbound hmeas f, inclusionL2 H μ hκ hbound hmeas g⟫_ℝ =
      ∫ z, f z * g z ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [inclusionL2_coeFn hκ hbound hmeas f,
    inclusionL2_coeFn hκ hbound hmeas g] with z hfz hgz
  rw [hfz, hgz, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Operator-norm bound for the `L²`-inclusion: `‖inclusionL2 H μ hκ hbound hmeas‖ ≤ κ`. -/
theorem opNorm_inclusionL2_le : ‖inclusionL2 H μ hκ hbound hmeas‖ ≤ κ :=
  LinearMap.mkContinuous_norm_le _ hκ _

/-- Pointwise integral formula for the adjoint `I_k† : Lp ℝ 2 μ →L[ℝ] H`:
`(I_k† g) z = ∫ z', scalarKernel H z z' * g z' ∂μ`. -/
theorem inclusionL2_adjoint_apply (g : Lp ℝ 2 μ) (z : Z) :
    ((inclusionL2 H μ hκ hbound hmeas).adjoint g) z =
      ∫ z', scalarKernel H z z' * g z' ∂μ := by
  rw [← inner_scalarKerVec_left z, adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [inclusionL2_coeFn hκ hbound hmeas (scalarKerVec H z)] with z' hz'
  rw [hz', scalarKerVec_apply, scalarKernel_symm H z' z, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Unfolding formula for `RKHS.integralOpH`. -/
theorem integralOpH_def :
    integralOpH H μ hκ hbound hmeas =
      (inclusionL2 H μ hκ hbound hmeas).adjoint.comp (inclusionL2 H μ hκ hbound hmeas) := by rfl

/-- Unfolding formula for `RKHS.integralOpL2`. -/
theorem integralOpL2_def :
    integralOpL2 H μ hκ hbound hmeas =
      (inclusionL2 H μ hκ hbound hmeas).comp (inclusionL2 H μ hκ hbound hmeas).adjoint := by rfl

/-- Bilinear form identity `⟪L_H f, g⟫_ℝ = ⟪I_k f, I_k g⟫_ℝ`. -/
theorem inner_integralOpH_eq_inner_inclusionL2 (f g : H) :
    ⟪integralOpH H μ hκ hbound hmeas f, g⟫_ℝ =
      ⟪inclusionL2 H μ hκ hbound hmeas f, inclusionL2 H μ hκ hbound hmeas g⟫_ℝ := by
  rw [integralOpH_def, comp_apply, adjoint_inner_left]

/-- Integral formula for the bilinear form of `L_H`: `⟪L_H f, g⟫_ℝ = ∫ z, f z * g z ∂μ`. -/
theorem inner_integralOpH (f g : H) :
    ⟪integralOpH H μ hκ hbound hmeas f, g⟫_ℝ = ∫ z, f z * g z ∂μ := by
  rw [inner_integralOpH_eq_inner_inclusionL2, inner_inclusionL2]

/-- Positivity of `integralOpH H μ hκ hbound hmeas`. -/
theorem isPositive_integralOpH : (integralOpH H μ hκ hbound hmeas).IsPositive := by
  rw [integralOpH_def]
  exact isPositive_adjoint_comp_self _

/-- Self-adjointness of `integralOpH H μ hκ hbound hmeas`. -/
theorem isSelfAdjoint_integralOpH : IsSelfAdjoint (integralOpH H μ hκ hbound hmeas) :=
  (isPositive_integralOpH hκ hbound hmeas).isSelfAdjoint

/-- Nonnegativity of `integralOpH H μ hκ hbound hmeas` in the Loewner star order. -/
theorem nonneg_integralOpH : 0 ≤ integralOpH H μ hκ hbound hmeas :=
  nonneg_iff_isPositive.mpr (isPositive_integralOpH hκ hbound hmeas)

/-- Positivity of `integralOpL2 H μ hκ hbound hmeas`. -/
theorem isPositive_integralOpL2 : (integralOpL2 H μ hκ hbound hmeas).IsPositive := by
  rw [integralOpL2_def]
  simpa only [adjoint_adjoint] using
    isPositive_adjoint_comp_self (inclusionL2 H μ hκ hbound hmeas).adjoint

/-- Self-adjointness of `integralOpL2 H μ hκ hbound hmeas`. -/
theorem isSelfAdjoint_integralOpL2 : IsSelfAdjoint (integralOpL2 H μ hκ hbound hmeas) :=
  (isPositive_integralOpL2 hκ hbound hmeas).isSelfAdjoint

/-- Nonnegativity of `integralOpL2 H μ hκ hbound hmeas` in the Loewner star order. -/
theorem nonneg_integralOpL2 : 0 ≤ integralOpL2 H μ hκ hbound hmeas :=
  nonneg_iff_isPositive.mpr (isPositive_integralOpL2 hκ hbound hmeas)

/-- Exact operator-norm equality between `L_H = I_k† ∘ I_k` and `L_{L2} = I_k ∘ I_k†`: both equal
`‖I_k‖ ^ 2`. -/
theorem opNorm_integralOpH_eq_opNorm_integralOpL2 :
    ‖integralOpH H μ hκ hbound hmeas‖ = ‖integralOpL2 H μ hκ hbound hmeas‖ := by
  set I := inclusionL2 H μ hκ hbound hmeas
  rw [integralOpH_def, integralOpL2_def, norm_adjoint_comp_self]
  have hL2 : ‖I.comp I.adjoint‖ = ‖I.adjoint‖ * ‖I.adjoint‖ := by
    simpa only [adjoint_adjoint] using norm_adjoint_comp_self I.adjoint
  rw [hL2, LinearIsometryEquiv.norm_map adjoint I]

/-- Operator-norm bound `‖integralOpH H μ hκ hbound hmeas‖ ≤ κ ^ 2`. -/
theorem opNorm_integralOpH_le : ‖integralOpH H μ hκ hbound hmeas‖ ≤ κ ^ 2 := by
  rw [integralOpH_def, norm_adjoint_comp_self, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_inclusionL2_le hκ hbound hmeas) 2

/-- Operator-norm bound `‖integralOpL2 H μ hκ hbound hmeas‖ ≤ κ ^ 2`. -/
theorem opNorm_integralOpL2_le : ‖integralOpL2 H μ hκ hbound hmeas‖ ≤ κ ^ 2 := by
  rw [← opNorm_integralOpH_eq_opNorm_integralOpL2]
  exact opNorm_integralOpH_le hκ hbound hmeas

/-- Square-root norm identity: for every `f : H`, `‖CFC.sqrt L_H f‖ = ‖I_k f‖`. -/
theorem norm_cfcSqrt_integralOpH_apply (f : H) :
    ‖CFC.sqrt (integralOpH H μ hκ hbound hmeas) f‖ =
      ‖inclusionL2 H μ hκ hbound hmeas f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner (nonneg_integralOpH hκ hbound hmeas),
    inner_integralOpH_eq_inner_inclusionL2]

/-- Whenever `z ↦ rankOneKer H z` is Bochner integrable, `integralOpH H μ hκ hbound hmeas`
coincides with the population covariance operator `RKHS.covOp H μ`. -/
theorem integralOpH_eq_covOp (hint : Integrable (fun z : Z ↦ rankOneKer H z) μ) :
    integralOpH H μ hκ hbound hmeas = covOp H μ := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  have hint' : Integrable (fun z : Z ↦ (kerFun H z).comp (eval H z)) μ := by
    simpa only [rankOneKer_def] using hint
  rw [inner_integralOpH, inner_covOp_eq_integral H hint' f g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

end Properties

end InclusionAndIntegralOp

/-! ### Hilbert–Schmidt column representation and compactness -/

section ColumnRepresentation

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasSum_outerCols_norm_sq (b : HilbertBasis ι ℝ H) (u v : H) :
    HasSum (fun i : ι ↦ ‖⟪b i, u⟫_ℝ • v‖ ^ 2) ((‖u‖ * ‖v‖) ^ 2) := by
  have hrepr := lp.hasSum_norm (p := 2) (by norm_num) (b.repr u)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply,
    LinearIsometryEquiv.norm_map] at hrepr
  have hmul := hrepr.mul_right (‖v‖ ^ 2)
  rw [mul_pow]
  refine hmul.congr_fun fun i ↦ ?_
  rw [norm_smul, mul_pow]

private lemma memℓp_outerCols (b : HilbertBasis ι ℝ H) (u v : H) :
    Memℓp (fun i : ι ↦ ⟪b i, u⟫_ℝ • v) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact (hasSum_outerCols_norm_sq b u v).summable

private def outerCols (b : HilbertBasis ι ℝ H) (u v : H) : ℓ²(ι, H) :=
  ⟨fun i ↦ ⟪b i, u⟫_ℝ • v, memℓp_outerCols b u v⟩

private lemma norm_outerCols (b : HilbertBasis ι ℝ H) (u v : H) :
    ‖outerCols b u v‖ = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mp ?_
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (outerCols b u v)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  exact h1.unique (hasSum_outerCols_norm_sq b u v)

/-- The `ℓ²(ι, H)` column family `i ↦ ⟪b i, v⟫_ℝ • v` representing the rank-one self-adjoint
operator `rankOne ℝ v v` relative to a Hilbert basis `b : HilbertBasis ι ℝ H`. -/
def rankOneCols (b : HilbertBasis ι ℝ H) (v : H) : ℓ²(ι, H) :=
  outerCols b v v

/-- Coordinate evaluation of `RKHS.rankOneCols`: `rankOneCols b v i = ⟪b i, v⟫_ℝ • v`. -/
@[simp, grind =]
theorem rankOneCols_apply (b : HilbertBasis ι ℝ H) (v : H) (i : ι) :
    rankOneCols b v i = ⟪b i, v⟫_ℝ • v := by rfl

/-- Exact `ℓ²`-norm of `rankOneCols b v`: `‖rankOneCols b v‖ = ‖v‖ ^ 2`. -/
theorem norm_rankOneCols (b : HilbertBasis ι ℝ H) (v : H) :
    ‖rankOneCols b v‖ = ‖v‖ ^ 2 := by
  rw [rankOneCols, norm_outerCols, sq]

/-- Local Lipschitz bound for `rankOneCols b`:
`‖rankOneCols b v - rankOneCols b w‖ ≤ (‖v‖ + ‖w‖) * ‖v - w‖`. -/
theorem norm_rankOneCols_sub_le (b : HilbertBasis ι ℝ H) (v w : H) :
    ‖rankOneCols b v - rankOneCols b w‖ ≤ (‖v‖ + ‖w‖) * ‖v - w‖ := by
  have hsplit : rankOneCols b v - rankOneCols b w =
      outerCols b (v - w) v + outerCols b w (v - w) := by
    refine lp.ext (funext fun i ↦ ?_)
    change ⟪b i, v⟫_ℝ • v - ⟪b i, w⟫_ℝ • w =
      ⟪b i, v - w⟫_ℝ • v + ⟪b i, w⟫_ℝ • (v - w)
    rw [inner_sub_right, sub_smul, smul_sub]
    abel
  rw [hsplit]
  calc ‖outerCols b (v - w) v + outerCols b w (v - w)‖
      ≤ ‖outerCols b (v - w) v‖ + ‖outerCols b w (v - w)‖ := norm_add_le _ _
    _ = ‖v - w‖ * ‖v‖ + ‖w‖ * ‖v - w‖ := by rw [norm_outerCols, norm_outerCols]
    _ = (‖v‖ + ‖w‖) * ‖v - w‖ := by ring

/-- Continuity of the rank-one column map `v ↦ rankOneCols b v : H → ℓ²(ι, H)`. -/
theorem continuous_rankOneCols (b : HilbertBasis ι ℝ H) : Continuous (rankOneCols b) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨min 1 (ε / (2 * ‖v‖ + 2)), lt_min zero_lt_one (div_pos hε (by positivity)),
    fun w hw ↦ ?_⟩
  have h1 : ‖w - v‖ < 1 := (dist_eq_norm w v ▸ hw).trans_le (min_le_left _ _)
  have h2 : ‖w - v‖ < ε / (2 * ‖v‖ + 2) := (dist_eq_norm w v ▸ hw).trans_le (min_le_right _ _)
  have hw_le : ‖w‖ ≤ ‖v‖ + 1 := by
    have h := norm_sub_norm_le w v
    linarith
  have hsum : ‖w‖ + ‖v‖ ≤ 2 * ‖v‖ + 1 := by linarith
  have hdenom : 0 < 2 * ‖v‖ + 2 := by positivity
  rw [dist_eq_norm]
  calc ‖rankOneCols b w - rankOneCols b v‖
      ≤ (‖w‖ + ‖v‖) * ‖w - v‖ := norm_rankOneCols_sub_le b w v
    _ ≤ (2 * ‖v‖ + 2) * ‖w - v‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (2 * ‖v‖ + 2) * (ε / (2 * ‖v‖ + 2)) := mul_lt_mul_of_pos_left h2 hdenom
    _ = ε := mul_div_cancel₀ ε hdenom.ne'

/-- Every separable real Hilbert space admits a Hilbert basis indexed by a countable type. -/
theorem exists_countable_hilbertBasis_real (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E] :
    ∃ (ι : Type) (_ : Countable ι), Nonempty (HilbertBasis ι ℝ E) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ E
  have hcnt : Countable w := b.orthonormal.countable_of_separableSpace
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat w
  let e : w ≃ Set.range f := Equiv.ofInjective f hf
  refine ⟨Set.range f, inferInstance, ⟨HilbertBasis.mk (b.orthonormal.comp _ e.symm.injective) ?_⟩⟩
  rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
  exact b.dense_span.ge

end ColumnRepresentation

section KernelColumnsAndCompactness

variable {Z ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Z ℝ]

/-- The `ℓ²(ι, H)` column family representing `rankOneKer H z` relative to a Hilbert basis
`b : HilbertBasis ι ℝ H`. -/
def rankOneKerCols (b : HilbertBasis ι ℝ H) (z : Z) : ℓ²(ι, H) :=
  rankOneCols b (scalarKerVec H z)

/-- Unfolding formula for `RKHS.rankOneKerCols`. -/
theorem rankOneKerCols_def (b : HilbertBasis ι ℝ H) (z : Z) :
    rankOneKerCols b z = rankOneCols b (scalarKerVec H z) := by rfl

/-- Coordinate evaluation of `RKHS.rankOneKerCols`:
`rankOneKerCols b z i = b i z • scalarKerVec H z`. -/
@[simp, grind =]
theorem rankOneKerCols_apply (b : HilbertBasis ι ℝ H) (z : Z) (i : ι) :
    rankOneKerCols b z i = b i z • scalarKerVec H z := by
  rw [rankOneKerCols_def, rankOneCols_apply, inner_scalarKerVec_right]

/-- Exact `ℓ²`-norm of `rankOneKerCols b z`: `‖rankOneKerCols b z‖ = scalarKernel H z z`. -/
theorem norm_rankOneKerCols (b : HilbertBasis ι ℝ H) (z : Z) :
    ‖rankOneKerCols b z‖ = scalarKernel H z z := by
  rw [rankOneKerCols_def, norm_rankOneCols, norm_scalarKerVec_sq]

/-- Uniform `ℓ²`-norm bound `‖rankOneKerCols b z‖ ≤ κ ^ 2` from `scalarKernel H x x ≤ κ ^ 2`. -/
theorem norm_rankOneKerCols_le (b : HilbertBasis ι ℝ H) {κ : ℝ}
    (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2) (z : Z) :
    ‖rankOneKerCols b z‖ ≤ κ ^ 2 := by
  rw [norm_rankOneKerCols]
  exact hbound z

/-- The column operator attached to `rankOneKerCols b z` recovers `rankOneKer H z`. -/
theorem columnOperator_rankOneKerCols (b : HilbertBasis ι ℝ H) (z : Z) :
    b.columnOperator (rankOneKerCols b z) = rankOneKer H z := by
  rw [b.columnOperator_eq_iff]
  intro i
  rw [rankOneKerCols_apply, rankOneKer_apply]

variable (H) in
/-- Exact Hilbert–Schmidt norm of the rank-one kernel operator:
`(rankOneKer H z).hilbertSchmidtNorm = scalarKernel H z z`. -/
theorem hilbertSchmidtNorm_rankOneKer (z : Z) :
    (rankOneKer H z).hilbertSchmidtNorm = scalarKernel H z z := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  rw [← columnOperator_rankOneKerCols b z, b.hilbertSchmidtNorm_columnOperator,
    norm_rankOneKerCols]

variable (H) in
/-- Every empirical covariance operator `RKHS.empiricalCovOp H z` on a scalar RKHS is compact. -/
theorem isCompactOperator_empiricalCovOp {n : ℕ} (z : Fin n → Z) :
    IsCompactOperator (empiricalCovOp H z) := by
  rw [empiricalCovOp_eq_average_rankOneKer]
  exact (compactOperator (RingHom.id ℝ) H H).smul_mem (n : ℝ)⁻¹
    ((compactOperator (RingHom.id ℝ) H H).sum_mem fun i _ ↦ isCompactOperator_rankOneKer H (z i))

/-- Operator-norm bound for the empirical covariance operator: `‖empiricalCovOp H z‖ ≤ κ ^ 2`. -/
theorem opNorm_empiricalCovOp_le {n : ℕ} (z : Fin n → Z) {κ : ℝ}
    (hbound : ∀ x : Z, scalarKernel H x x ≤ κ ^ 2) :
    ‖empiricalCovOp H z‖ ≤ κ ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    simp only [empiricalCovOp_eq_average_rankOneKer, Nat.cast_zero, inv_zero, zero_smul, norm_zero]
    exact sq_nonneg κ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [empiricalCovOp_eq_average_rankOneKer, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg hn_pos.le]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, rankOneKer H (z i)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖rankOneKer H (z i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, κ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ opNorm_rankOneKer_le hbound (z i))
          (inv_nonneg.mpr hn_pos.le)
    _ = κ ^ 2 := by simp [← mul_assoc, inv_mul_cancel₀ hn_pos.ne']

variable (H) in
/-- Nonnegativity of the empirical covariance operator in the Loewner star order. -/
theorem nonneg_empiricalCovOp {n : ℕ} (z : Fin n → Z) :
    0 ≤ empiricalCovOp H z :=
  nonneg_iff_isPositive.mpr (isPositive_empiricalCovOp H z)

section Measurable

variable [MeasurableSpace Z]

/-- Strong measurability of `rankOneKerCols b` when `scalarKerVec H` is `AEMeasurable` into a
second-countable Borel RKHS `H`. -/
theorem aestronglyMeasurable_rankOneKerCols [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {μ : Measure Z}
    (b : HilbertBasis ι ℝ H) (hker : AEMeasurable (scalarKerVec H) μ) :
    AEStronglyMeasurable (rankOneKerCols b) μ :=
  (continuous_rankOneCols b).comp_aestronglyMeasurable hker.aestronglyMeasurable

/-- Borel `AEMeasurable` property of `rankOneKerCols b` when `ℓ²(ι, H)` is equipped with its
Borel σ-algebra. -/
theorem aemeasurable_rankOneKerCols [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace ℓ²(ι, H)] [BorelSpace ℓ²(ι, H)] {μ : Measure Z}
    (b : HilbertBasis ι ℝ H) (hker : AEMeasurable (scalarKerVec H) μ) :
    AEMeasurable (rankOneKerCols b) μ :=
  (continuous_rankOneCols b).measurable.comp_aemeasurable hker

/-- Bochner integrability of `rankOneKerCols b` in `ℓ²(ι, H)` under a uniform diagonal kernel
bound `scalarKernel H z z ≤ κ ^ 2` on a finite measure space `(Z, μ)`. -/
theorem integrable_rankOneKerCols [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {μ : Measure Z} [IsFiniteMeasure μ]
    (b : HilbertBasis ι ℝ H) {κ : ℝ} (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hker : AEMeasurable (scalarKerVec H) μ) :
    Integrable (rankOneKerCols b) μ :=
  memLp_one_iff_integrable.mp <|
    MemLp.of_bound (aestronglyMeasurable_rankOneKerCols b hker) (κ ^ 2)
      (Filter.Eventually.of_forall fun z ↦ norm_rankOneKerCols_le b hbound z)

/-- Bochner integrability of `rankOneKer H : Z → (H →L[ℝ] H)` under a uniform diagonal kernel
bound `scalarKernel H z z ≤ κ ^ 2` on a finite measure space `(Z, μ)`. -/
theorem integrable_rankOneKer [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {μ : Measure Z} [IsFiniteMeasure μ]
    {κ : ℝ} (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hker : AEMeasurable (scalarKerVec H) μ) :
    Integrable (rankOneKer H) μ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  have heq : rankOneKer H = fun z ↦ b.columnOperator (rankOneKerCols b z) :=
    funext fun z ↦ (columnOperator_rankOneKerCols b z).symm
  rw [heq]
  exact b.columnOperator.integrable_comp (integrable_rankOneKerCols b hbound hker)

/-- The column operator applied to the Bochner integral `∫ z, rankOneKerCols b z ∂μ` in `ℓ²(ι, H)`
equals the RKHS integral operator `integralOpH H μ hκ hbound hmeas`. -/
theorem columnOperator_integral_rankOneKerCols [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {μ : Measure Z} [IsProbabilityMeasure μ]
    (b : HilbertBasis ι ℝ H) {κ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hker : AEMeasurable (scalarKerVec H) μ)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Z ↦ f z) μ) :
    b.columnOperator (∫ z, rankOneKerCols b z ∂μ) = integralOpH H μ hκ hbound hmeas := by
  have hcomm := b.columnOperator.integral_comp_comm (integrable_rankOneKerCols b hbound hker)
  rw [← hcomm]
  have hcongr : ∫ z, b.columnOperator (rankOneKerCols b z) ∂μ = covOp H μ := by
    rw [covOp_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [columnOperator_rankOneKerCols, rankOneKer_def]
  rw [hcongr, integralOpH_eq_covOp hκ hbound hmeas (integrable_rankOneKer hbound hker)]

/-- Hilbert–Schmidt norm bound for `integralOpH`:
`(integralOpH H μ hκ hbound hmeas).hilbertSchmidtNorm ≤ κ ^ 2`. -/
theorem hilbertSchmidtNorm_integralOpH_le [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {μ : Measure Z} [IsProbabilityMeasure μ]
    {κ : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hker : AEMeasurable (scalarKerVec H) μ)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Z ↦ f z) μ) :
    (integralOpH H μ hκ hbound hmeas).hilbertSchmidtNorm ≤ κ ^ 2 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  rw [← columnOperator_integral_rankOneKerCols b hκ hbound hker hmeas,
    b.hilbertSchmidtNorm_columnOperator]
  calc ‖∫ z, rankOneKerCols b z ∂μ‖
      ≤ ∫ z, ‖rankOneKerCols b z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _z : Z, κ ^ 2 ∂μ :=
        integral_mono (integrable_rankOneKerCols b hbound hker).norm (integrable_const _)
          (fun z ↦ norm_rankOneKerCols_le b hbound z)
    _ = κ ^ 2 := by simp

/-- Compactness of the RKHS integral operator `integralOpH H μ hκ hbound hmeas`. -/
theorem isCompactOperator_integralOpH [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {μ : Measure Z} [IsProbabilityMeasure μ]
    {κ : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hker : AEMeasurable (scalarKerVec H) μ)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Z ↦ f z) μ) :
    IsCompactOperator (integralOpH H μ hκ hbound hmeas) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  rw [← columnOperator_integral_rankOneKerCols b hκ hbound hker hmeas]
  exact b.isCompactOperator_columnOperator _

private lemma hilbertSchmidtEnergy_inclusionL2_le
    {μ : Measure Z} [IsProbabilityMeasure μ] {κ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Z ↦ f z) μ)
    {τ : Type*} [Countable τ] (b : HilbertBasis τ ℝ H) :
    (inclusionL2 H μ hκ hbound hmeas).hilbertSchmidtEnergy b ≤ ENNReal.ofReal (κ ^ 2) := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hterm (i : τ) :
      ‖inclusionL2 H μ hκ hbound hmeas (b i)‖ₑ ^ 2 = ∫⁻ z, ‖b i z‖ₑ ^ 2 ∂μ := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      norm_inclusionL2_apply_sq hκ hbound hmeas (b i),
      ofReal_integral_eq_lintegral_ofReal
        (memLp_coe_of_scalarKernel_le hκ hbound hmeas (b i)).integrable_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  rw [← lintegral_tsum fun i ↦ ((hmeas (b i)).eNorm.pow_const 2)]
  calc ∫⁻ z, ∑' i : τ, ‖b i z‖ₑ ^ 2 ∂μ
      = ∫⁻ z, ‖scalarKerVec H z‖ₑ ^ 2 ∂μ := by
        refine lintegral_congr fun z ↦ ?_
        have hparseval := b.tsum_eNorm_inner_sq (scalarKerVec H z)
        simpa only [inner_scalarKerVec_right] using hparseval
    _ ≤ ∫⁻ _z : Z, ENNReal.ofReal (κ ^ 2) ∂μ := by
        refine lintegral_mono fun z ↦ ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_scalarKerVec_sq]
        exact ENNReal.ofReal_le_ofReal (hbound z)
    _ = ENNReal.ofReal (κ ^ 2) := by simp

/-- Hilbert–Schmidt norm bound for the `L²`-inclusion:
`(inclusionL2 H μ hκ hbound hmeas).hilbertSchmidtNorm ≤ κ`. -/
theorem hilbertSchmidtNorm_inclusionL2_le [SecondCountableTopology H]
    {μ : Measure Z} [IsProbabilityMeasure μ] {κ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Z ↦ f z) μ) :
    (inclusionL2 H μ hκ hbound hmeas).hilbertSchmidtNorm ≤ κ := by
  obtain ⟨τ, _, ⟨b⟩⟩ := exists_countable_hilbertBasis_real H
  have hE := hilbertSchmidtEnergy_inclusionL2_le hκ hbound hmeas b
  rw [(inclusionL2 H μ hκ hbound hmeas).hilbertSchmidtNorm_eq_sqrt b]
  have htoReal : ((inclusionL2 H μ hκ hbound hmeas).hilbertSchmidtEnergy b).toReal ≤ κ ^ 2 := by
    calc ((inclusionL2 H μ hκ hbound hmeas).hilbertSchmidtEnergy b).toReal
        ≤ (ENNReal.ofReal (κ ^ 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
      _ = κ ^ 2 := ENNReal.toReal_ofReal (sq_nonneg κ)
  exact (Real.sqrt_le_sqrt htoReal).trans_eq (Real.sqrt_sq hκ)

/-- Compactness of the `L²`-inclusion operator `inclusionL2 H μ hκ hbound hmeas` on any
second-countable scalar RKHS. -/
theorem isCompactOperator_inclusionL2 [SecondCountableTopology H]
    {μ : Measure Z} [IsProbabilityMeasure μ] {κ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Z ↦ f z) μ) :
    IsCompactOperator (inclusionL2 H μ hκ hbound hmeas) := by
  obtain ⟨τ, _, ⟨b⟩⟩ := exists_countable_hilbertBasis_real H
  have hfin : (inclusionL2 H μ hκ hbound hmeas).hilbertSchmidtEnergy b ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hilbertSchmidtEnergy_inclusionL2_le hκ hbound hmeas b)
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top hfin

/-- Compactness of the `L²` integral operator `integralOpL2 H μ hκ hbound hmeas` on any
second-countable scalar RKHS. -/
theorem isCompactOperator_integralOpL2 [SecondCountableTopology H]
    {μ : Measure Z} [IsProbabilityMeasure μ] {κ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Z ↦ f z) μ) :
    IsCompactOperator (integralOpL2 H μ hκ hbound hmeas) := by
  rw [integralOpL2_def]
  exact (isCompactOperator_inclusionL2 hκ hbound hmeas).comp_clm _

/-- Operator-norm domination of the empirical-to-population covariance error by the `ℓ²(ι, H)`
column-average error:
`‖empiricalCovOp H z - integralOpH ...‖ ≤ ‖n⁻¹ • ∑ i, rankOneKerCols b (z i) - ∫ rankOneKerCols b‖`.
-/
theorem opNorm_empiricalCovOp_sub_integralOpH_le [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {μ : Measure Z} [IsProbabilityMeasure μ]
    (b : HilbertBasis ι ℝ H) {κ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ x : Z, scalarKernel H x x ≤ κ ^ 2)
    (hker : AEMeasurable (scalarKerVec H) μ)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun x : Z ↦ f x) μ)
    {n : ℕ} (z : Fin n → Z) :
    ‖empiricalCovOp H z - integralOpH H μ hκ hbound hmeas‖ ≤
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, rankOneKerCols b (z i) - ∫ x, rankOneKerCols b x ∂μ‖ := by
  have hemp : empiricalCovOp H z =
      b.columnOperator ((n : ℝ)⁻¹ • ∑ i : Fin n, rankOneKerCols b (z i)) := by
    rw [empiricalCovOp_eq_average_rankOneKer, map_smul, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (columnOperator_rankOneKerCols b (z i)).symm
  rw [hemp, ← columnOperator_integral_rankOneKerCols b hκ hbound hker hmeas, ← map_sub]
  exact b.norm_columnOperator_apply_le _

/-- Separable Hilbert–Schmidt column representation packaging: for any second-countable Borel
scalar RKHS `H` with `AEMeasurable` feature map and bounded diagonal kernel, there exists a
countable Hilbert basis `b : HilbertBasis ι ℝ H` such that `ℓ²(ι, H)` is separable (hence
second-countable), carries a Borel measurable structure for which `rankOneKerCols b` is
`AEMeasurable` and Bochner integrable, and reconstructs `integralOpH`. -/
theorem exists_separable_hilbertBasis_column_repr [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {μ : Measure Z} [IsProbabilityMeasure μ]
    {κ : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : Z, scalarKernel H z z ≤ κ ^ 2)
    (hker : AEMeasurable (scalarKerVec H) μ)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Z ↦ f z) μ) :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℝ H)
      (_ : MeasurableSpace ℓ²(ι, H)) (_ : BorelSpace ℓ²(ι, H)),
      TopologicalSpace.SeparableSpace ℓ²(ι, H) ∧
      AEMeasurable (rankOneKerCols b) μ ∧
      Integrable (rankOneKerCols b) μ ∧
      b.columnOperator (∫ z, rankOneKerCols b z ∂μ) = integralOpH H μ hκ hbound hmeas := by
  obtain ⟨ι, hcnt, ⟨b⟩⟩ := exists_countable_hilbertBasis_real H
  have hsep : TopologicalSpace.SeparableSpace ℓ²(ι, H) := lp.separableSpace ENNReal.ofNat_ne_top
  let _ : MeasurableSpace ℓ²(ι, H) := borel ℓ²(ι, H)
  have hborel : BorelSpace ℓ²(ι, H) := ⟨rfl⟩
  exact ⟨ι, hcnt, b, borel ℓ²(ι, H), hborel, hsep,
    aemeasurable_rankOneKerCols b hker,
    integrable_rankOneKerCols b hbound hker,
    columnOperator_integral_rankOneKerCols b hκ hbound hker hmeas⟩

end Measurable

end KernelColumnsAndCompactness

/-! ### Concrete nontrivial witness on `Fin 2` -/

section Witness

private def witnessKernelMat : Matrix (Fin 2) (Fin 2) (ℝ →L[ℝ] ℝ) :=
  outerKernel ℝ (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) +
    outerKernel ℝ (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0) +
    outerKernel ℝ (fun _ : Fin 2 ↦ (1 : ℝ))

private lemma posSemidef_witnessKernelMat : witnessKernelMat.PosSemidef :=
  ((posSemidef_outerKernel ℝ (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)).add
    (posSemidef_outerKernel ℝ (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0))).add
    (posSemidef_outerKernel ℝ (fun _ : Fin 2 ↦ (1 : ℝ)))

private lemma witnessKernelMat_apply_one (i j : Fin 2) :
    witnessKernelMat i j (1 : ℝ) = if i = j then 2 else 1 := by
  fin_cases i <;> fin_cases j <;>
    simp [witnessKernelMat, Matrix.add_apply, outerKernel_apply] <;>
    norm_num

/-- Concrete nontrivial witness on `Fin 2` with the uniform probability measure
`μ = 2⁻¹ • Measure.count` and strictly positive definite kernel `k(i, j) = if i = j then 2 else 1`:
the RKHS `H = OfKernel K` carries a bounded `L²`-inclusion `I_k`, compact self-adjoint integral
operators `L_H` and `L_{L2}` with `‖L_H‖ = ‖L_{L2}‖`, square-root norm identity
`‖CFC.sqrt L_H f‖ = ‖I_k f‖`, and nontrivial norm `‖I_k (scalarKerVec H 0)‖ ^ 2 = 5 / 2`. -/
theorem exists_nontrivial_integralOp_finTwo :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Fin 2) ℝ) (_ : MeasurableSpace H) (_ : BorelSpace H)
      (_ : SecondCountableTopology H) (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ)
      (hκ : (0 : ℝ) ≤ Real.sqrt 2)
      (hbound : ∀ z : Fin 2, scalarKernel H z z ≤ (Real.sqrt 2) ^ 2)
      (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Fin 2 ↦ f z) μ),
      IsCompactOperator (integralOpH H μ hκ hbound hmeas) ∧
      IsCompactOperator (integralOpL2 H μ hκ hbound hmeas) ∧
      ‖integralOpH H μ hκ hbound hmeas‖ = ‖integralOpL2 H μ hκ hbound hmeas‖ ∧
      (∀ f : H, ‖CFC.sqrt (integralOpH H μ hκ hbound hmeas) f‖ =
        ‖inclusionL2 H μ hκ hbound hmeas f‖) ∧
      ‖inclusionL2 H μ hκ hbound hmeas (scalarKerVec H 0)‖ ^ 2 = 5 / 2 ∧
      integralOpH H μ hκ hbound hmeas ≠ 0 := by
  let : Fact witnessKernelMat.PosSemidef := ⟨posSemidef_witnessKernelMat⟩
  let H := OfKernel witnessKernelMat
  have hker_eq (i j : Fin 2) : scalarKernel H i j = if i = j then 2 else 1 := by
    rw [scalarKernel_def, OfKernel.kernel_ofKernel]
    exact witnessKernelMat_apply_one i j
  have hfin : FiniteDimensional ℝ H := by
    let S : Submodule ℝ H := Submodule.span ℝ (Set.range (scalarKerVec H))
    have hSfin : FiniteDimensional ℝ S :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hSclosed : IsClosed (S : Set H) := S.isClosed_of_finiteDimensional
    have hle : Submodule.span ℝ {kerFun H x v | (x : Fin 2) (v : ℝ)} ≤ S := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, v, rfl⟩
      rw [kerFun_apply_eq_smul_scalarKerVec]
      exact S.smul_mem v (Submodule.subset_span ⟨x, rfl⟩)
    have htop : S = ⊤ := by
      have hd := kerFun_dense (𝕜 := ℝ) (X := Fin 2) (V := ℝ) H
      have hcl : S.topologicalClosure = S :=
        SetLike.coe_injective hSclosed.closure_eq
      exact top_le_iff.mp (hd ▸ hcl ▸ Submodule.topologicalClosure_mono hle)
    exact (LinearEquiv.ofTop S htop).finiteDimensional
  have hsec : SecondCountableTopology H := inferInstance
  let _ : MeasurableSpace H := borel H
  have hborel : BorelSpace H := ⟨rfl⟩
  let μ : Measure (Fin 2) := ((2 : ℝ≥0∞)⁻¹) • Measure.count
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Measure.count_apply_finite _ (Set.toFinite _), ENNReal.inv_mul_cancel]
  have hκ : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hbound : ∀ z : Fin 2, scalarKernel H z z ≤ (Real.sqrt 2) ^ 2 := fun z ↦ by
    simp [hker_eq z z]
  have hker_meas : AEMeasurable (scalarKerVec H) μ :=
    (measurable_of_countable (scalarKerVec H)).aemeasurable
  have hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Fin 2 ↦ f z) μ :=
    aestronglyMeasurable_coe_of_aemeasurable_scalarKerVec hker_meas
  have hnorm_sq : ‖inclusionL2 H μ hκ hbound hmeas (scalarKerVec H 0)‖ ^ 2 = 5 / 2 := by
    rw [norm_inclusionL2_apply_sq hκ hbound hmeas (scalarKerVec H 0),
      integral_fintype Integrable.of_finite]
    simp only [Fin.sum_univ_two, scalarKerVec_apply, hker_eq, μ, smul_apply, smul_eq_mul,
      Measure.real_def]
    norm_num [Measure.count_singleton']
  have hne : integralOpH H μ hκ hbound hmeas ≠ 0 := by
    intro h0
    have hinner := inner_integralOpH_eq_inner_inclusionL2 hκ hbound hmeas
      (scalarKerVec H 0) (scalarKerVec H 0)
    rw [h0, zero_apply, inner_zero_left, real_inner_self_eq_norm_sq, hnorm_sq] at hinner
    norm_num at hinner
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, borel H, hborel, hsec,
    μ, hprob, hκ, hbound, hmeas,
    isCompactOperator_integralOpH hκ hbound hker_meas hmeas,
    isCompactOperator_integralOpL2 hκ hbound hmeas,
    opNorm_integralOpH_eq_opNorm_integralOpL2 hκ hbound hmeas,
    norm_cfcSqrt_integralOpH_apply hκ hbound hmeas,
    hnorm_sq, hne⟩

end Witness

end RKHS
