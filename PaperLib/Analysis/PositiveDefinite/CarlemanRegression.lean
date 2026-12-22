module

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Extended Carleman Operators, RKHS Covariance Operators, and Tikhonov Perturbation

This module develops four reusable pillars of reproducing kernel Hilbert space (RKHS) and
Hilbert-space operator regression theory:

1. **Extended Carleman operators and inducing functions** (`RKHS.IsExtendedCarleman`,
   `RKHS.IsExtendedCarleman.inducingFun`): linear operators `A : H →ₗ[ℝ] M` into a function space
   `[FunLike M X ℝ]` with continuous point evaluations `h ↦ A h x`, their Fréchet–Riesz inducing
   functions `λ_A(x) ∈ H`, identification `λ_A(x) = A† (kerFun M x 1)` for bounded operators into
   a scalar RKHS `M`, and Bochner-integral interchange `∫ ω, λ_A(X ω) ∂P = A† (∫ ω, k(X ω) ∂P)`.
2. **Uncentered and centered RKHS covariance & cross-covariance operators** (`RKHS.featureMean`,
   `RKHS.uncenteredCovOp`, `RKHS.uncenteredCrossCovOp`, `RKHS.centeredCovOp`,
   `RKHS.centeredCrossCovOp`): Bochner-integral rank-one covariance operators on a real scalar
   RKHS `M`, integrability criteria from diagonal kernel moments, bilinear-form and positivity
   identities, centering equivalence on probability spaces, and the rank-one mean-subtraction
   identity `C_XX = T_XX - μ ⊗ μ`.
3. **Unbounded self-adjoint Moore–Penrose range inverse**
   (`ContinuousLinearMap.selfAdjointRangeInv`, `ContinuousLinearMap.selfAdjointRangeInvFun`):
   canonical minimum-norm range inverse `T⁺ : LinearMap.range T → H` landing in
   `(LinearMap.range T).topologicalClosure` for arbitrary (possibly non-closed-range) bounded
   self-adjoint operators on a real Hilbert space, together with its linearity, uniqueness, and
   injective specialization.
4. **Tikhonov resolvent perturbation & spectral source-condition bias bound**: the exact second
   resolvent identity for `ContinuousLinearMap.posAddSmulEquiv`, the uniform contraction bound
   `‖(A + ε I)⁻¹ A‖ ≤ 1`, the scalar spectral bias bound `ε λ^β / (λ + ε) ≤ ε^β`, the Hilbert-basis
   source-condition bias bound `‖(A + ε I)⁻¹ (A R) - R‖ ≤ ε^β ‖w‖`, and the master perturbation
   inequality `‖(B + ε I)⁻¹ y - R‖ ≤ ε⁻¹ ‖y - A R‖ + ε⁻¹ ‖B - A‖ ‖R‖ + ε^β ‖w‖`.

Concrete positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` confirm non-vacuity and
non-tautology across all four components.

## Main declarations

* `RKHS.IsExtendedCarleman`, `RKHS.isExtendedCarleman_def`, `RKHS.isExtendedCarleman_iff`,
  `RKHS.IsExtendedCarleman.inducingFun`, `RKHS.IsExtendedCarleman.inducingFun_def`,
  `RKHS.IsExtendedCarleman.inner_inducingFun_left`,
  `RKHS.IsExtendedCarleman.inner_inducingFun_right`,
  `RKHS.IsExtendedCarleman.inducingFun_unique`, `RKHS.isExtendedCarleman_of_continuousLinearMap`,
  `RKHS.inducingFun_clm_eq_adjoint_kerFun`, `RKHS.integral_inducingFun_clm`.
* `RKHS.norm_sq_kerFun_one`, `RKHS.norm_kerFun_one`, `RKHS.inner_kerFun_one_real`,
  `RKHS.norm_rankOne_kerFun_self`, `RKHS.norm_rankOne_kerFun_left`,
  `RKHS.featureMean`, `RKHS.featureMean_def`, `RKHS.uncenteredCovOp`, `RKHS.uncenteredCovOp_def`,
  `RKHS.uncenteredCrossCovOp`, `RKHS.uncenteredCrossCovOp_def`, `RKHS.centeredCovOp`,
  `RKHS.centeredCovOp_def`, `RKHS.centeredCrossCovOp`, `RKHS.centeredCrossCovOp_def`,
  `RKHS.integrable_kerFun_one_of_integrable_kernel_diag`,
  `RKHS.integrable_rankOne_kerFun_self`, `RKHS.integrable_rankOne_kerFun_cross`,
  `RKHS.integrable_rankOne_kerFun_centered_self`,
  `RKHS.integrable_rankOne_kerFun_centered_cross`,
  `RKHS.inner_uncenteredCovOp`, `RKHS.inner_uncenteredCrossCovOp`,
  `RKHS.isPositive_uncenteredCovOp`, `RKHS.isSelfAdjoint_uncenteredCovOp`,
  `RKHS.inner_centeredCovOp`, `RKHS.inner_centeredCrossCovOp`,
  `RKHS.isPositive_centeredCovOp`, `RKHS.isSelfAdjoint_centeredCovOp`,
  `RKHS.centeredCrossCovOp_eq_uncentered_right`, `RKHS.centeredCrossCovOp_real_apply_one`,
  `RKHS.centeredCovOp_eq_uncenteredCovOp_sub_rankOne`.
* `ContinuousLinearMap.ker_eq_orthogonal_range_of_isSelfAdjoint`,
  `ContinuousLinearMap.existsUnique_mem_topologicalClosure_range_apply_eq`,
  `ContinuousLinearMap.selfAdjointRangeInv`, `ContinuousLinearMap.selfAdjointRangeInv_def`,
  `ContinuousLinearMap.selfAdjointRangeInvFun`, `ContinuousLinearMap.selfAdjointRangeInvFun_def`,
  `ContinuousLinearMap.selfAdjointRangeInv_mem_closure`,
  `ContinuousLinearMap.apply_selfAdjointRangeInv`,
  `ContinuousLinearMap.eq_selfAdjointRangeInv_of_mem_closure_of_apply_eq`,
  `ContinuousLinearMap.selfAdjointRangeInv_add`, `ContinuousLinearMap.selfAdjointRangeInv_smul`,
  `ContinuousLinearMap.selfAdjointRangeInv_zero`,
  `ContinuousLinearMap.selfAdjointRangeInv_eq_of_ker_eq_bot`.
* `ContinuousLinearMap.posAddSmulEquiv_symm_sub_posAddSmulEquiv_symm`,
  `ContinuousLinearMap.opNorm_posAddSmulEquiv_symm_comp_self_le_one`,
  `ContinuousLinearMap.tikhonov_bias_scalar_le`,
  `ContinuousLinearMap.norm_tikhonov_bias_le_of_hilbertBasis`,
  `ContinuousLinearMap.norm_posAddSmulEquiv_symm_sub_le`.
* Witnesses: `RKHS.exists_isExtendedCarleman_witness_finTwo`,
  `RKHS.exists_not_isExtendedCarleman_witness`,
  `ContinuousLinearMap.selfAdjointRangeInv_fstProjFinTwo_witness`,
  `ContinuousLinearMap.tikhonov_bias_fstProjFinTwo_witness`.

## References

* Satarupa Bhattacharjee, Bing Li, Lingzhou Xue, *Nonlinear global Fréchet regression for random
  objects via weak conditional expectation*, arXiv:2310.07817 (2023) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped InnerProductSpace

/-! ### 1. Extended Carleman Operators and Inducing Functions -/

namespace RKHS

section ExtendedCarleman

variable {X H M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [AddCommMonoid M] [Module ℝ M] [FunLike M X ℝ]

/-- A real linear operator `A : H →ₗ[ℝ] M` into a function space `M` on `X → ℝ` is an
**extended Carleman operator** if every pointwise evaluation functional `h ↦ A h x` is
continuous on `H`. -/
def IsExtendedCarleman (A : H →ₗ[ℝ] M) : Prop :=
  ∀ x : X, Continuous (fun h : H ↦ A h x)

/-- Definitional unfolding lemma for `RKHS.IsExtendedCarleman`. -/
theorem isExtendedCarleman_def (A : H →ₗ[ℝ] M) :
    IsExtendedCarleman A = ∀ x : X, Continuous (fun h : H ↦ A h x) := by rfl

/-- Characterization of `RKHS.IsExtendedCarleman`. -/
@[simp, grind =]
theorem isExtendedCarleman_iff (A : H →ₗ[ℝ] M) :
    IsExtendedCarleman A ↔ ∀ x : X, Continuous (fun h : H ↦ A h x) :=
  Iff.rfl

end ExtendedCarleman

section ExtendedCarlemanInducing

variable {X H M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [AddCommMonoid M] [Module ℝ M] [FunLike M X ℝ] [IsAddApply M] [IsSMulApply ℝ M]

/-- The **inducing function** `λ_A : X → H` of an extended Carleman operator `A : H →ₗ[ℝ] M` on
a real Hilbert space `H`: at each `x : X`, `hA.inducingFun x` is the Fréchet–Riesz representative
of the continuous linear evaluation functional `h ↦ A h x`. -/
def IsExtendedCarleman.inducingFun {A : H →ₗ[ℝ] M} (hA : IsExtendedCarleman A) (x : X) : H :=
  (InnerProductSpace.toDual ℝ H).symm
    { toLinearMap :=
        { toFun := fun h ↦ A h x
          map_add' := fun h₁ h₂ ↦ by rw [map_add, IsAddApply.add_apply]
          map_smul' := fun c h ↦ by rw [map_smul, IsSMulApply.smul_apply]; rfl }
      cont := (isExtendedCarleman_iff A).mp hA x }

/-- Definitional formula for `RKHS.IsExtendedCarleman.inducingFun`. -/
theorem IsExtendedCarleman.inducingFun_def {A : H →ₗ[ℝ] M} (hA : IsExtendedCarleman A) (x : X) :
    hA.inducingFun x =
      (InnerProductSpace.toDual ℝ H).symm
        { toLinearMap :=
            { toFun := fun h ↦ A h x
              map_add' := fun h₁ h₂ ↦ by rw [map_add, IsAddApply.add_apply]
              map_smul' := fun c h ↦ by rw [map_smul, IsSMulApply.smul_apply]; rfl }
          cont := (isExtendedCarleman_iff A).mp hA x } := by rfl

/-- Reproducing identity (left slot): `⟪hA.inducingFun x, h⟫_ℝ = A h x`. -/
@[simp, grind =]
theorem IsExtendedCarleman.inner_inducingFun_left {A : H →ₗ[ℝ] M} (hA : IsExtendedCarleman A)
    (x : X) (h : H) :
    ⟪hA.inducingFun x, h⟫_ℝ = A h x := by
  rw [inducingFun_def, InnerProductSpace.toDual_symm_apply]
  rfl

/-- Reproducing identity (right slot): `⟪h, hA.inducingFun x⟫_ℝ = A h x`. -/
@[simp, grind =]
theorem IsExtendedCarleman.inner_inducingFun_right {A : H →ₗ[ℝ] M} (hA : IsExtendedCarleman A)
    (x : X) (h : H) :
    ⟪h, hA.inducingFun x⟫_ℝ = A h x := by
  rw [real_inner_comm, hA.inner_inducingFun_left]

/-- Uniqueness of the Riesz inducing vector `hA.inducingFun x`. -/
theorem IsExtendedCarleman.inducingFun_unique {A : H →ₗ[ℝ] M} (hA : IsExtendedCarleman A)
    {x : X} {v : H} (hv : ∀ h : H, ⟪v, h⟫_ℝ = A h x) :
    v = hA.inducingFun x :=
  ext_inner_right ℝ fun h ↦ by rw [hv h, hA.inner_inducingFun_left]

end ExtendedCarlemanInducing

section ExtendedCarlemanRKHS

variable {X H M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [RKHS ℝ M X ℝ]

/-- Pointwise addition on any real scalar RKHS `M`. -/
scoped instance instIsAddApplyRKHS : IsAddApply M where
  add_apply f g x := by rw [RKHS.coe_add, Pi.add_apply]

/-- Pointwise real scalar multiplication on any real scalar RKHS `M`. -/
scoped instance instIsSMulApplyRKHS : IsSMulApply ℝ M where
  smul_apply f c x := by rw [RKHS.coe_smul, Pi.smul_apply]

/-- Every continuous linear operator `A : H →L[ℝ] M` into a real scalar RKHS `M` is an extended
Carleman operator. -/
theorem isExtendedCarleman_of_continuousLinearMap (A : H →L[ℝ] M) :
    IsExtendedCarleman A.toLinearMap := by
  rw [isExtendedCarleman_iff]
  intro x
  have hfun : (fun h : H ↦ A.toLinearMap h x) = fun h : H ↦ (RKHS.eval M x).comp A h := by
    ext h; simp
  rw [hfun]
  exact ((RKHS.eval M x).comp A).continuous

variable [CompleteSpace H] [CompleteSpace M]

/-- For a bounded linear operator `A : H →L[ℝ] M` into a complete real scalar RKHS `M`, the
inducing function at `x` equals `A.adjoint (RKHS.kerFun M x 1)`. -/
@[simp, grind =]
theorem inducingFun_clm_eq_adjoint_kerFun (A : H →L[ℝ] M) (x : X) :
    (isExtendedCarleman_of_continuousLinearMap A).inducingFun x =
      A.adjoint (RKHS.kerFun M x 1) := by
  symm
  refine (isExtendedCarleman_of_continuousLinearMap A).inducingFun_unique fun h ↦ ?_
  rw [adjoint_inner_left, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  rfl

/-- Bochner-integral commutation for the inducing function of a bounded linear operator
`A : H →L[ℝ] M` into a complete real scalar RKHS `M`: if `ω ↦ kerFun M (X_rv ω) 1` is Bochner
integrable with respect to `P`, then
`∫ ω, λ_A(X_rv ω) ∂P = A.adjoint (∫ ω, kerFun M (X_rv ω) 1 ∂P)`. -/
theorem integral_inducingFun_clm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : H →L[ℝ] M) {X_rv : Ω → X}
    (hint : Integrable (fun ω ↦ RKHS.kerFun M (X_rv ω) 1) P) :
    ∫ ω, (isExtendedCarleman_of_continuousLinearMap A).inducingFun (X_rv ω) ∂P =
      A.adjoint (∫ ω, RKHS.kerFun M (X_rv ω) 1 ∂P) := by
  simp_rw [inducingFun_clm_eq_adjoint_kerFun]
  exact A.adjoint.integral_comp_comm hint

end ExtendedCarlemanRKHS

/-! ### 2. Uncentered and Centered RKHS Covariance & Cross-Covariance Operators -/

section ScalarRKHSLemmas

variable {Ω_X : Type*} (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

/-- Reproducing identity for a real scalar RKHS `M`: `⟪f, kerFun M x 1⟫_ℝ = f x`. -/
theorem inner_kerFun_one_real (f : M) (x : Ω_X) : ⟪f, kerFun M x 1⟫_ℝ = f x := by
  rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]

/-- Squared norm of the scalar kernel feature vector `kerFun M x 1` equals the kernel diagonal
`kernel M x x 1`. -/
theorem norm_sq_kerFun_one (x : Ω_X) : ‖kerFun M x 1‖ ^ 2 = kernel M x x 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_kerFun_one_real, kerFun_apply]

/-- Nonnegativity of the diagonal scalar reproducing kernel value `kernel M x x 1`. -/
theorem kernel_diag_one_nonneg (x : Ω_X) : 0 ≤ kernel M x x 1 := by
  rw [← norm_sq_kerFun_one M x]
  exact sq_nonneg _

/-- Norm of the scalar kernel feature vector `kerFun M x 1` equals `√(kernel M x x 1)`. -/
theorem norm_kerFun_one (x : Ω_X) : ‖kerFun M x 1‖ = Real.sqrt (kernel M x x 1) := by
  rw [← norm_sq_kerFun_one M x, Real.sqrt_sq (norm_nonneg _)]

/-- Operator norm of the rank-one self-outer product of `kerFun M x 1` equals `kernel M x x 1`. -/
theorem norm_rankOne_kerFun_self (x : Ω_X) :
    ‖InnerProductSpace.rankOne ℝ (kerFun M x 1) (kerFun M x 1)‖ = kernel M x x 1 := by
  rw [InnerProductSpace.norm_rankOne, ← sq, norm_sq_kerFun_one]

/-- Operator norm of the rank-one cross-outer product `kerFun M x 1 ⊗ u` equals
`√(kernel M x x 1) * ‖u‖`. -/
theorem norm_rankOne_kerFun_left {H_U : Type*} [NormedAddCommGroup H_U]
    [InnerProductSpace ℝ H_U] (x : Ω_X) (u : H_U) :
    ‖InnerProductSpace.rankOne ℝ (kerFun M x 1) u‖ = Real.sqrt (kernel M x x 1) * ‖u‖ := by
  rw [InnerProductSpace.norm_rankOne, norm_kerFun_one]

end ScalarRKHSLemmas

section CovarianceOps

variable {Ω Ω_X H_U : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

/-- Kernel mean embedding (feature mean) `μ_X = ∫ ω, kerFun M (X ω) 1 ∂P : M`. -/
def featureMean (X : Ω → Ω_X) (P : Measure Ω) : M :=
  ∫ ω, kerFun M (X ω) 1 ∂P

/-- Definitional formula for `RKHS.featureMean`. -/
theorem featureMean_def (X : Ω → Ω_X) (P : Measure Ω) :
    featureMean M X P = ∫ ω, kerFun M (X ω) 1 ∂P := by rfl

/-- Uncentered RKHS covariance operator
`T_XX = ∫ ω, rankOne ℝ (kerFun M (X ω) 1) (kerFun M (X ω) 1) ∂P : M →L[ℝ] M`. -/
def uncenteredCovOp (X : Ω → Ω_X) (P : Measure Ω) : M →L[ℝ] M :=
  ∫ ω, InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) (kerFun M (X ω) 1) ∂P

/-- Definitional formula for `RKHS.uncenteredCovOp`. -/
theorem uncenteredCovOp_def (X : Ω → Ω_X) (P : Measure Ω) :
    uncenteredCovOp M X P =
      ∫ ω, InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) (kerFun M (X ω) 1) ∂P := by rfl

/-- Uncentered RKHS cross-covariance operator
`T_XU = ∫ ω, rankOne ℝ (kerFun M (X ω) 1) (U ω) ∂P : H_U →L[ℝ] M`. -/
def uncenteredCrossCovOp (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω) : H_U →L[ℝ] M :=
  ∫ ω, InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) (U ω) ∂P

/-- Definitional formula for `RKHS.uncenteredCrossCovOp`. -/
theorem uncenteredCrossCovOp_def (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω) :
    uncenteredCrossCovOp M X U P =
      ∫ ω, InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) (U ω) ∂P := by rfl

/-- Centered RKHS covariance operator
`C_XX = ∫ ω, rankOne ℝ (k(X ω) - μ_X) (k(X ω) - μ_X) ∂P : M →L[ℝ] M`. -/
def centeredCovOp (X : Ω → Ω_X) (P : Measure Ω) : M →L[ℝ] M :=
  ∫ ω, InnerProductSpace.rankOne ℝ
    (kerFun M (X ω) 1 - featureMean M X P) (kerFun M (X ω) 1 - featureMean M X P) ∂P

/-- Definitional formula for `RKHS.centeredCovOp`. -/
theorem centeredCovOp_def (X : Ω → Ω_X) (P : Measure Ω) :
    centeredCovOp M X P =
      ∫ ω, InnerProductSpace.rankOne ℝ
        (kerFun M (X ω) 1 - featureMean M X P) (kerFun M (X ω) 1 - featureMean M X P) ∂P := by rfl

/-- Centered RKHS cross-covariance operator
`C_XU = ∫ ω, rankOne ℝ (k(X ω) - μ_X) (U ω - E[U]) ∂P : H_U →L[ℝ] M`. -/
def centeredCrossCovOp (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω) : H_U →L[ℝ] M :=
  ∫ ω, InnerProductSpace.rankOne ℝ
    (kerFun M (X ω) 1 - featureMean M X P) (U ω - ∫ ω', U ω' ∂P) ∂P

/-- Definitional formula for `RKHS.centeredCrossCovOp`. -/
theorem centeredCrossCovOp_def (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω) :
    centeredCrossCovOp M X U P =
      ∫ ω, InnerProductSpace.rankOne ℝ
        (kerFun M (X ω) 1 - featureMean M X P) (U ω - ∫ ω', U ω' ∂P) ∂P := by rfl

private lemma aestronglyMeasurable_rankOne {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : Measure Ω}
    {f : Ω → E} {g : Ω → F} (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) :
    AEStronglyMeasurable (fun ω ↦ InnerProductSpace.rankOne ℝ (f ω) (g ω)) P :=
  (InnerProductSpace.rankOne ℝ (E := E) (F := F)).aestronglyMeasurable_comp₂ hf hg

/-- On a finite measure space, `AEStronglyMeasurable` of `ω ↦ kerFun M (X ω) 1` together with
integrability of the diagonal kernel `ω ↦ kernel M (X ω) (X ω) 1` implies Bochner integrability
of `ω ↦ kerFun M (X ω) 1`. -/
theorem integrable_kerFun_one_of_integrable_kernel_diag {X : Ω → Ω_X} {P : Measure Ω}
    [IsFiniteMeasure P]
    (hmeas : AEStronglyMeasurable (fun ω ↦ kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ kernel M (X ω) (X ω) 1) P) :
    Integrable (fun ω ↦ kerFun M (X ω) 1) P := by
  refine (hdiag.add (integrable_const (1 : ℝ))).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  have hsq : ‖kerFun M (X ω) 1‖ ^ 2 = kernel M (X ω) (X ω) 1 := norm_sq_kerFun_one M (X ω)
  nlinarith [sq_nonneg (‖kerFun M (X ω) 1‖ - 1)]

/-- Integrability criterion for the uncentered covariance integrand
`ω ↦ rankOne ℝ (kerFun M (X ω) 1) (kerFun M (X ω) 1)`. -/
theorem integrable_rankOne_kerFun_self {X : Ω → Ω_X} {P : Measure Ω}
    (hmeas : AEStronglyMeasurable (fun ω ↦ kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ kernel M (X ω) (X ω) 1) P) :
    Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) (kerFun M (X ω) 1)) P := by
  refine hdiag.mono' (aestronglyMeasurable_rankOne hmeas hmeas)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_rankOne_kerFun_self]

/-- Integrability criterion for the uncentered cross-covariance integrand
`ω ↦ rankOne ℝ (kerFun M (X ω) 1) (U ω)`. -/
theorem integrable_rankOne_kerFun_cross {X : Ω → Ω_X} {U : Ω → H_U} {P : Measure Ω}
    (hmeasX : AEStronglyMeasurable (fun ω ↦ kerFun M (X ω) 1) P)
    (hmeasU : AEStronglyMeasurable U P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (kernel M (X ω) (X ω) 1) * ‖U ω‖) P) :
    Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) (U ω)) P := by
  refine hcross.mono' (aestronglyMeasurable_rankOne hmeasX hmeasU)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_rankOne_kerFun_left]

/-- Integrability criterion for the centered covariance integrand on a finite measure space. -/
theorem integrable_rankOne_kerFun_centered_self {X : Ω → Ω_X} {P : Measure Ω} [IsFiniteMeasure P]
    (hmeas : AEStronglyMeasurable (fun ω ↦ kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ kernel M (X ω) (X ω) 1) P) :
    Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
      (kerFun M (X ω) 1 - featureMean M X P) (kerFun M (X ω) 1 - featureMean M X P)) P := by
  have hsub_meas : AEStronglyMeasurable (fun ω ↦ kerFun M (X ω) 1 - featureMean M X P) P :=
    hmeas.sub aestronglyMeasurable_const
  have hdom : Integrable (fun ω ↦ 2 * kernel M (X ω) (X ω) 1 + 2 * ‖featureMean M X P‖ ^ 2) P :=
    (hdiag.const_mul 2).add (integrable_const _)
  refine hdom.mono' (aestronglyMeasurable_rankOne hsub_meas hsub_meas)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [InnerProductSpace.norm_rankOne, ← sq]
  have htri : ‖kerFun M (X ω) 1 - featureMean M X P‖ ≤
      ‖kerFun M (X ω) 1‖ + ‖featureMean M X P‖ := norm_sub_le _ _
  have hsq : ‖kerFun M (X ω) 1 - featureMean M X P‖ ^ 2 ≤
      2 * ‖kerFun M (X ω) 1‖ ^ 2 + 2 * ‖featureMean M X P‖ ^ 2 := by
    nlinarith [sq_nonneg (‖kerFun M (X ω) 1‖ - ‖featureMean M X P‖),
      norm_nonneg (kerFun M (X ω) 1 - featureMean M X P)]
  rwa [norm_sq_kerFun_one M (X ω)] at hsq

/-- Integrability criterion for the centered cross-covariance integrand on a finite measure
space. -/
theorem integrable_rankOne_kerFun_centered_cross {X : Ω → Ω_X} {U : Ω → H_U} {P : Measure Ω}
    [IsFiniteMeasure P]
    (hmeasX : AEStronglyMeasurable (fun ω ↦ kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ kernel M (X ω) (X ω) 1) P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (kernel M (X ω) (X ω) 1) * ‖U ω‖) P)
    (hU : Integrable U P) :
    Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
      (kerFun M (X ω) 1 - featureMean M X P) (U ω - ∫ ω', U ω' ∂P)) P := by
  have hsubX : AEStronglyMeasurable (fun ω ↦ kerFun M (X ω) 1 - featureMean M X P) P :=
    hmeasX.sub aestronglyMeasurable_const
  have hsubU : AEStronglyMeasurable (fun ω ↦ U ω - ∫ ω', U ω' ∂P) P :=
    hU.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hker_int : Integrable (fun ω ↦ kerFun M (X ω) 1) P :=
    integrable_kerFun_one_of_integrable_kernel_diag M hmeasX hdiag
  set mX := featureMean M X P
  set mU := ∫ ω', U ω' ∂P
  have hdom : Integrable (fun ω ↦
      Real.sqrt (kernel M (X ω) (X ω) 1) * ‖U ω‖ + ‖kerFun M (X ω) 1‖ * ‖mU‖ +
        ‖mX‖ * ‖U ω‖ + ‖mX‖ * ‖mU‖) P :=
    ((hcross.add (hker_int.norm.mul_const ‖mU‖)).add (hU.norm.const_mul ‖mX‖)).add
      (integrable_const _)
  refine hdom.mono' (aestronglyMeasurable_rankOne hsubX hsubU)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [InnerProductSpace.norm_rankOne]
  have h1 : ‖kerFun M (X ω) 1 - mX‖ ≤ ‖kerFun M (X ω) 1‖ + ‖mX‖ := norm_sub_le _ _
  have h2 : ‖U ω - mU‖ ≤ ‖U ω‖ + ‖mU‖ := norm_sub_le _ _
  calc ‖kerFun M (X ω) 1 - mX‖ * ‖U ω - mU‖
      ≤ (‖kerFun M (X ω) 1‖ + ‖mX‖) * (‖U ω‖ + ‖mU‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = Real.sqrt (kernel M (X ω) (X ω) 1) * ‖U ω‖ + ‖kerFun M (X ω) 1‖ * ‖mU‖ +
          ‖mX‖ * ‖U ω‖ + ‖mX‖ * ‖mU‖ := by
        rw [norm_kerFun_one M (X ω)]; ring

private lemma inner_integral_rankOne {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : Measure Ω} {a : Ω → E} {b : Ω → F}
    (hint : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ (a ω) (b ω)) P) (f : E) (u : F) :
    ⟪f, (∫ ω, InnerProductSpace.rankOne ℝ (a ω) (b ω) ∂P) u⟫_ℝ =
      ∫ ω, ⟪f, a ω⟫_ℝ * ⟪b ω, u⟫_ℝ ∂P := by
  rw [ContinuousLinearMap.integral_apply hint u]
  have hcomp : ∫ ω, ⟪f, InnerProductSpace.rankOne ℝ (a ω) (b ω) u⟫_ℝ ∂P =
      ⟪f, ∫ ω, InnerProductSpace.rankOne ℝ (a ω) (b ω) u ∂P⟫_ℝ :=
    (innerSL ℝ f).integral_comp_comm ((ContinuousLinearMap.apply ℝ E u).integrable_comp hint)
  rw [← hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [InnerProductSpace.rankOne_apply, real_inner_smul_right, mul_comm]

/-- Bilinear form of the uncentered covariance operator:
`⟪f, uncenteredCovOp M X P g⟫_ℝ = ∫ ω, f (X ω) * g (X ω) ∂P`. -/
theorem inner_uncenteredCovOp {X : Ω → Ω_X} {P : Measure Ω}
    (hint : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) (kerFun M (X ω) 1))
      P) (f g : M) :
    ⟪f, uncenteredCovOp M X P g⟫_ℝ = ∫ ω, f (X ω) * g (X ω) ∂P := by
  rw [uncenteredCovOp_def, inner_integral_rankOne hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [inner_kerFun_one_real, real_inner_comm, inner_kerFun_one_real]

/-- Bilinear form of the uncentered cross-covariance operator:
`⟪f, uncenteredCrossCovOp M X U P u⟫_ℝ = ∫ ω, f (X ω) * ⟪U ω, u⟫_ℝ ∂P`. -/
theorem inner_uncenteredCrossCovOp {X : Ω → Ω_X} {U : Ω → H_U} {P : Measure Ω}
    (hint : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) (U ω)) P)
    (f : M) (u : H_U) :
    ⟪f, uncenteredCrossCovOp M X U P u⟫_ℝ = ∫ ω, f (X ω) * ⟪U ω, u⟫_ℝ ∂P := by
  rw [uncenteredCrossCovOp_def, inner_integral_rankOne hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [inner_kerFun_one_real]

/-- The uncentered covariance operator `uncenteredCovOp M X P` is positive. -/
theorem isPositive_uncenteredCovOp {X : Ω → Ω_X} {P : Measure Ω}
    (hint : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) (kerFun M (X ω) 1))
      P) :
    (uncenteredCovOp M X P).IsPositive := by
  rw [isPositive_iff']
  refine ⟨?_, fun f ↦ ?_⟩
  · rw [isSelfAdjoint_iff_isSymmetric]
    intro f g
    change ⟪uncenteredCovOp M X P f, g⟫_ℝ = ⟪f, uncenteredCovOp M X P g⟫_ℝ
    rw [real_inner_comm g (uncenteredCovOp M X P f), inner_uncenteredCovOp M hint g f,
      inner_uncenteredCovOp M hint f g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  · rw [RCLike.nonneg_iff]
    refine ⟨?_, rfl⟩
    simp only [RCLike.re_to_real]
    rw [real_inner_comm, inner_uncenteredCovOp M hint]
    exact integral_nonneg fun ω ↦ mul_self_nonneg (f (X ω))

/-- The uncentered covariance operator `uncenteredCovOp M X P` is self-adjoint. -/
theorem isSelfAdjoint_uncenteredCovOp {X : Ω → Ω_X} {P : Measure Ω}
    (hint : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) (kerFun M (X ω) 1))
      P) :
    IsSelfAdjoint (uncenteredCovOp M X P) :=
  (isPositive_uncenteredCovOp M hint).isSelfAdjoint

/-- Inner-product evaluation against the feature mean:
`⟪f, featureMean M X P⟫_ℝ = ∫ ω, f (X ω) ∂P`. -/
theorem inner_featureMean {X : Ω → Ω_X} {P : Measure Ω}
    (hint : Integrable (fun ω ↦ kerFun M (X ω) 1) P) (f : M) :
    ⟪f, featureMean M X P⟫_ℝ = ∫ ω, f (X ω) ∂P := by
  rw [featureMean_def]
  have hcomp : ∫ ω, ⟪f, kerFun M (X ω) 1⟫_ℝ ∂P = ⟪f, ∫ ω, kerFun M (X ω) 1 ∂P⟫_ℝ :=
    (innerSL ℝ f).integral_comp_comm hint
  rw [← hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact inner_kerFun_one_real M f (X ω)

/-- Bilinear form of the centered covariance operator:
`⟪f, centeredCovOp M X P g⟫_ℝ = ∫ ω, (f (X ω) - E[f(X)]) * (g (X ω) - E[g(X)]) ∂P`. -/
theorem inner_centeredCovOp {X : Ω → Ω_X} {P : Measure Ω}
    (hker : Integrable (fun ω ↦ kerFun M (X ω) 1) P)
    (hint : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
      (kerFun M (X ω) 1 - featureMean M X P) (kerFun M (X ω) 1 - featureMean M X P)) P)
    (f g : M) :
    ⟪f, centeredCovOp M X P g⟫_ℝ =
      ∫ ω, (f (X ω) - ∫ ω', f (X ω') ∂P) * (g (X ω) - ∫ ω', g (X ω') ∂P) ∂P := by
  rw [centeredCovOp_def, inner_integral_rankOne hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [inner_sub_right, inner_kerFun_one_real, inner_featureMean M hker f,
    real_inner_comm g (kerFun M (X ω) 1 - featureMean M X P),
    inner_sub_right, inner_kerFun_one_real, inner_featureMean M hker g]

/-- Bilinear form of the centered cross-covariance operator:
`⟪f, centeredCrossCovOp M X U P u⟫_ℝ = ∫ ω, (f (X ω) - E[f(X)]) * (⟪U ω, u⟫_ℝ - E[⟪U, u⟫_ℝ]) ∂P`. -/
theorem inner_centeredCrossCovOp [CompleteSpace H_U] {X : Ω → Ω_X} {U : Ω → H_U} {P : Measure Ω}
    (hker : Integrable (fun ω ↦ kerFun M (X ω) 1) P) (hU : Integrable U P)
    (hint : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
      (kerFun M (X ω) 1 - featureMean M X P) (U ω - ∫ ω', U ω' ∂P)) P)
    (f : M) (u : H_U) :
    ⟪f, centeredCrossCovOp M X U P u⟫_ℝ =
      ∫ ω, (f (X ω) - ∫ ω', f (X ω') ∂P) * (⟪U ω, u⟫_ℝ - ∫ ω', ⟪U ω', u⟫_ℝ ∂P) ∂P := by
  rw [centeredCrossCovOp_def, inner_integral_rankOne hint]
  have hUm : ⟪∫ ω', U ω' ∂P, u⟫_ℝ = ∫ ω', ⟪U ω', u⟫_ℝ ∂P := by
    have hcomp : ∫ ω', ⟪u, U ω'⟫_ℝ ∂P = ⟪u, ∫ ω', U ω' ∂P⟫_ℝ :=
      (innerSL ℝ u).integral_comp_comm hU
    rw [real_inner_comm, ← hcomp]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _)
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [inner_sub_right, inner_kerFun_one_real, inner_featureMean M hker f, inner_sub_left, hUm]

/-- The centered covariance operator `centeredCovOp M X P` is positive. -/
theorem isPositive_centeredCovOp {X : Ω → Ω_X} {P : Measure Ω}
    (hint : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
      (kerFun M (X ω) 1 - featureMean M X P) (kerFun M (X ω) 1 - featureMean M X P)) P) :
    (centeredCovOp M X P).IsPositive := by
  rw [isPositive_iff']
  refine ⟨?_, fun f ↦ ?_⟩
  · rw [isSelfAdjoint_iff_isSymmetric]
    intro f g
    change ⟪centeredCovOp M X P f, g⟫_ℝ = ⟪f, centeredCovOp M X P g⟫_ℝ
    rw [real_inner_comm g (centeredCovOp M X P f), centeredCovOp_def,
      inner_integral_rankOne hint g f, inner_integral_rankOne hint f g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [real_inner_comm _ f, real_inner_comm _ g, mul_comm]
  · rw [RCLike.nonneg_iff]
    refine ⟨?_, rfl⟩
    simp only [RCLike.re_to_real]
    rw [real_inner_comm, centeredCovOp_def, inner_integral_rankOne hint]
    exact integral_nonneg fun ω ↦ by
      dsimp only
      rw [real_inner_comm _ f]
      exact mul_self_nonneg _

/-- The centered covariance operator `centeredCovOp M X P` is self-adjoint. -/
theorem isSelfAdjoint_centeredCovOp {X : Ω → Ω_X} {P : Measure Ω}
    (hint : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
      (kerFun M (X ω) 1 - featureMean M X P) (kerFun M (X ω) 1 - featureMean M X P)) P) :
    IsSelfAdjoint (centeredCovOp M X P) :=
  (isPositive_centeredCovOp M hint).isSelfAdjoint

/-- On a probability space, centering the right slot of `centeredCrossCovOp` is redundant:
`centeredCrossCovOp M X U P = ∫ ω, rankOne ℝ (kerFun M (X ω) 1 - featureMean M X P) (U ω) ∂P`. -/
theorem centeredCrossCovOp_eq_uncentered_right {X : Ω → Ω_X} {U : Ω → H_U} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hker : Integrable (fun ω ↦ kerFun M (X ω) 1) P)
    (hcross : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
      (kerFun M (X ω) 1 - featureMean M X P) (U ω)) P) :
    centeredCrossCovOp M X U P =
      ∫ ω, InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1 - featureMean M X P) (U ω) ∂P := by
  set mX := featureMean M X P
  set mU := ∫ ω', U ω' ∂P
  have hsub_int : Integrable (fun ω ↦ kerFun M (X ω) 1 - mX) P :=
    hker.sub (integrable_const mX)
  have hright_int : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1 - mX) mU) P :=
    ((InnerProductSpace.rankOne ℝ (E := M) (F := H_U)).flip mU).integrable_comp hsub_int
  have hsplit : (fun ω ↦ InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1 - mX) (U ω - mU)) =
      fun ω ↦ InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1 - mX) (U ω) -
        InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1 - mX) mU := by
    funext ω
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp only [InnerProductSpace.rankOne_apply, sub_apply, inner_sub_left, sub_smul]
  have hzero_mean : ∫ ω, (kerFun M (X ω) 1 - mX) ∂P = 0 := by
    rw [integral_sub hker (integrable_const mX), integral_const, probReal_univ, one_smul]
    exact sub_self mX
  have hzero_term : ∫ ω, InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1 - mX) mU ∂P = 0 := by
    have hc :=
      ((InnerProductSpace.rankOne ℝ (E := M) (F := H_U)).flip mU).integral_comp_comm hsub_int
    simpa [hzero_mean] using hc
  rw [centeredCrossCovOp_def, hsplit, integral_sub hcross hright_int, hzero_term, sub_zero]

/-- For a real-valued random variable `U : Ω → ℝ` on a probability space, applying the centered
cross-covariance operator to `1 : ℝ` yields
`∫ ω, U ω • (kerFun M (X ω) 1 - featureMean M X P) ∂P`. -/
theorem centeredCrossCovOp_real_apply_one {X : Ω → Ω_X} {U : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hker : Integrable (fun ω ↦ kerFun M (X ω) 1) P)
    (hcross : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
      (kerFun M (X ω) 1 - featureMean M X P) (U ω)) P) :
    centeredCrossCovOp M X U P 1 =
      ∫ ω, U ω • (kerFun M (X ω) 1 - featureMean M X P) ∂P := by
  rw [centeredCrossCovOp_eq_uncentered_right M hker hcross,
    ContinuousLinearMap.integral_apply hcross 1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [InnerProductSpace.rankOne_apply, RCLike.inner_apply, conj_trivial, one_mul]

/-- Rank-one mean-subtraction identity for the centered RKHS covariance operator on a probability
space: `centeredCovOp M X P = uncenteredCovOp M X P - rankOne ℝ μ μ` for
`μ = featureMean M X P`. -/
theorem centeredCovOp_eq_uncenteredCovOp_sub_rankOne {X : Ω → Ω_X} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hker : Integrable (fun ω ↦ kerFun M (X ω) 1) P)
    (hcov : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
      (kerFun M (X ω) 1) (kerFun M (X ω) 1)) P) :
    centeredCovOp M X P =
      uncenteredCovOp M X P -
        InnerProductSpace.rankOne ℝ (featureMean M X P) (featureMean M X P) := by
  set mX := featureMean M X P
  have h1 : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) mX) P :=
    ((InnerProductSpace.rankOne ℝ (E := M) (F := M)).flip mX).integrable_comp hker
  have h2 : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ mX (kerFun M (X ω) 1)) P :=
    (InnerProductSpace.rankOne ℝ mX).integrable_comp hker
  have h3 : Integrable (fun _ : Ω ↦ InnerProductSpace.rankOne ℝ mX mX) P := integrable_const _
  have hsplit : (fun ω ↦ InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1 - mX)
        (kerFun M (X ω) 1 - mX)) =
      fun ω ↦ InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) (kerFun M (X ω) 1) -
        InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) mX -
        InnerProductSpace.rankOne ℝ mX (kerFun M (X ω) 1) +
        InnerProductSpace.rankOne ℝ mX mX := by
    funext ω
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp only [InnerProductSpace.rankOne_apply, add_apply, sub_apply, inner_sub_left, smul_sub,
      sub_smul]
    abel
  have hint1 : ∫ ω, InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) mX ∂P =
      InnerProductSpace.rankOne ℝ mX mX := by
    simpa [mX, featureMean_def] using
      ((InnerProductSpace.rankOne ℝ (E := M) (F := M)).flip mX).integral_comp_comm hker
  have hint2 : ∫ ω, InnerProductSpace.rankOne ℝ mX (kerFun M (X ω) 1) ∂P =
      InnerProductSpace.rankOne ℝ mX mX := by
    simpa [mX, featureMean_def] using
      (InnerProductSpace.rankOne ℝ mX).integral_comp_comm hker
  have hint3 : ∫ _ : Ω, InnerProductSpace.rankOne ℝ mX mX ∂P =
      InnerProductSpace.rankOne ℝ mX mX := by
    rw [integral_const, probReal_univ, one_smul]
  have h12 : Integrable (fun ω ↦
      InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) (kerFun M (X ω) 1) -
        InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) mX) P := hcov.sub h1
  have h123 : Integrable (fun ω ↦
      InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) (kerFun M (X ω) 1) -
        InnerProductSpace.rankOne ℝ (kerFun M (X ω) 1) mX -
        InnerProductSpace.rankOne ℝ mX (kerFun M (X ω) 1)) P := h12.sub h2
  rw [centeredCovOp_def, hsplit, integral_add h123 h3, integral_sub h12 h2, integral_sub hcov h1,
    hint1, hint2, hint3, uncenteredCovOp_def]
  abel

end CovarianceOps

end RKHS

/-! ### 3. Unbounded Self-Adjoint Moore–Penrose Range Inverse -/

namespace ContinuousLinearMap

section SelfAdjointRangeInv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a bounded self-adjoint operator `T : H →L[ℝ] H` on a real Hilbert space,
`LinearMap.ker T = (LinearMap.range T)ᗮ`. -/
theorem ker_eq_orthogonal_range_of_isSelfAdjoint {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) :
    LinearMap.ker (T : H →ₗ[ℝ] H) = (LinearMap.range (T : H →ₗ[ℝ] H))ᗮ := by
  rw [T.orthogonal_range, hT.adjoint_eq]

/-- Every `y ∈ LinearMap.range T` of a bounded self-adjoint operator `T : H →L[ℝ] H` admits a
unique preimage `x ∈ (LinearMap.range T).topologicalClosure` solving `T x = y`. -/
theorem existsUnique_mem_topologicalClosure_range_apply_eq {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    {y : H} (hy : y ∈ LinearMap.range (T : H →ₗ[ℝ] H)) :
    ∃! x : H, x ∈ (LinearMap.range (T : H →ₗ[ℝ] H)).topologicalClosure ∧ T x = y := by
  obtain ⟨u, rfl⟩ := hy
  set K : Submodule ℝ H := (LinearMap.range (T : H →ₗ[ℝ] H)).topologicalClosure
  have : CompleteSpace K :=
    (LinearMap.range (T : H →ₗ[ℝ] H)).isClosed_topologicalClosure.completeSpace_coe
  have hKorth : Kᗮ = LinearMap.ker (T : H →ₗ[ℝ] H) := by
    rw [show K = (LinearMap.range (T : H →ₗ[ℝ] H)).topologicalClosure from rfl,
      Submodule.orthogonal_closure, ker_eq_orthogonal_range_of_isSelfAdjoint hT]
  have hprojT : T (K.starProjection u) = T u := by
    have hsub : u - K.starProjection u ∈ LinearMap.ker (T : H →ₗ[ℝ] H) := by
      rw [← hKorth]
      exact Submodule.sub_starProjection_mem_orthogonal u
    rw [LinearMap.mem_ker, coe_coe, map_sub, sub_eq_zero] at hsub
    exact hsub.symm
  refine ⟨K.starProjection u, ⟨K.starProjection_apply_mem u, hprojT⟩, ?_⟩
  rintro x ⟨hxK, hxT⟩
  have hdiff_K : x - K.starProjection u ∈ K := K.sub_mem hxK (K.starProjection_apply_mem u)
  have hdiff_ker : x - K.starProjection u ∈ Kᗮ := by
    rw [hKorth, LinearMap.mem_ker, coe_coe, map_sub]
    change T x - T (K.starProjection u) = 0
    rw [hxT, hprojT, coe_coe, sub_self]
  have hmem_bot : x - K.starProjection u ∈ (⊥ : Submodule ℝ H) := by
    rw [← K.inf_orthogonal_eq_bot]
    exact ⟨hdiff_K, hdiff_ker⟩
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hmem_bot)

/-- The canonical unbounded **Moore–Penrose range inverse** `T⁺ : LinearMap.range T → H` of a
bounded self-adjoint operator `T : H →L[ℝ] H` on a real Hilbert space, mapping each
`y ∈ LinearMap.range T` to its unique preimage in `(LinearMap.range T).topologicalClosure`. -/
def selfAdjointRangeInv (T : H →L[ℝ] H) (hT : IsSelfAdjoint T)
    (y : LinearMap.range (T : H →ₗ[ℝ] H)) : H :=
  (existsUnique_mem_topologicalClosure_range_apply_eq hT y.property).choose

/-- Definitional formula for `ContinuousLinearMap.selfAdjointRangeInv`. -/
theorem selfAdjointRangeInv_def (T : H →L[ℝ] H) (hT : IsSelfAdjoint T)
    (y : LinearMap.range (T : H →ₗ[ℝ] H)) :
    selfAdjointRangeInv T hT y =
      (existsUnique_mem_topologicalClosure_range_apply_eq hT y.property).choose := by rfl

/-- Unbundled extension `selfAdjointRangeInvFun T hT : H → H` equal to `selfAdjointRangeInv` on
`LinearMap.range T` and `0` outside. -/
def selfAdjointRangeInvFun (T : H →L[ℝ] H) (hT : IsSelfAdjoint T) (y : H) : H := by
  classical
  exact if hy : y ∈ LinearMap.range (T : H →ₗ[ℝ] H) then selfAdjointRangeInv T hT ⟨y, hy⟩ else 0

/-- Definitional formula for `ContinuousLinearMap.selfAdjointRangeInvFun`. -/
theorem selfAdjointRangeInvFun_def (T : H →L[ℝ] H) (hT : IsSelfAdjoint T) (y : H) :
    selfAdjointRangeInvFun T hT y =
      @dite _ (y ∈ LinearMap.range (T : H →ₗ[ℝ] H)) (Classical.propDecidable _)
        (fun hy ↦ selfAdjointRangeInv T hT ⟨y, hy⟩) (fun _ ↦ 0) := by rfl

/-- Evaluation of `selfAdjointRangeInvFun` on elements of `LinearMap.range T`. -/
@[simp, grind =]
theorem selfAdjointRangeInvFun_of_mem (T : H →L[ℝ] H) (hT : IsSelfAdjoint T) {y : H}
    (hy : y ∈ LinearMap.range (T : H →ₗ[ℝ] H)) :
    selfAdjointRangeInvFun T hT y = selfAdjointRangeInv T hT ⟨y, hy⟩ := by
  rw [selfAdjointRangeInvFun_def, dite_eq_left hy]

/-- Evaluation of `selfAdjointRangeInvFun` outside `LinearMap.range T`. -/
@[simp, grind =]
theorem selfAdjointRangeInvFun_of_not_mem (T : H →L[ℝ] H) (hT : IsSelfAdjoint T) {y : H}
    (hy : y ∉ LinearMap.range (T : H →ₗ[ℝ] H)) :
    selfAdjointRangeInvFun T hT y = 0 := by
  rw [selfAdjointRangeInvFun_def, dite_eq_right hy]

/-- Every output of `selfAdjointRangeInv T hT` belongs to
`(LinearMap.range T).topologicalClosure`. -/
theorem selfAdjointRangeInv_mem_closure (T : H →L[ℝ] H) (hT : IsSelfAdjoint T)
    (y : LinearMap.range (T : H →ₗ[ℝ] H)) :
    selfAdjointRangeInv T hT y ∈ (LinearMap.range (T : H →ₗ[ℝ] H)).topologicalClosure :=
  (existsUnique_mem_topologicalClosure_range_apply_eq hT y.property).choose_spec.1.1

/-- Right-inverse identity: `T (selfAdjointRangeInv T hT y) = y`. -/
@[simp, grind =]
theorem apply_selfAdjointRangeInv (T : H →L[ℝ] H) (hT : IsSelfAdjoint T)
    (y : LinearMap.range (T : H →ₗ[ℝ] H)) :
    T (selfAdjointRangeInv T hT y) = y :=
  (existsUnique_mem_topologicalClosure_range_apply_eq hT y.property).choose_spec.1.2

/-- Uniqueness characterization of `selfAdjointRangeInv`: any
`x ∈ (LinearMap.range T).topologicalClosure` solving `T x = y` equals
`selfAdjointRangeInv T hT y`. -/
theorem eq_selfAdjointRangeInv_of_mem_closure_of_apply_eq (T : H →L[ℝ] H) (hT : IsSelfAdjoint T)
    (y : LinearMap.range (T : H →ₗ[ℝ] H)) {x : H}
    (hx : x ∈ (LinearMap.range (T : H →ₗ[ℝ] H)).topologicalClosure) (hTx : T x = y) :
    x = selfAdjointRangeInv T hT y :=
  (existsUnique_mem_topologicalClosure_range_apply_eq hT y.property).choose_spec.2 x ⟨hx, hTx⟩

/-- Additivity of `selfAdjointRangeInv` on `LinearMap.range T`. -/
@[simp, grind =]
theorem selfAdjointRangeInv_add (T : H →L[ℝ] H) (hT : IsSelfAdjoint T)
    (y₁ y₂ : LinearMap.range (T : H →ₗ[ℝ] H)) :
    selfAdjointRangeInv T hT (y₁ + y₂) =
      selfAdjointRangeInv T hT y₁ + selfAdjointRangeInv T hT y₂ := by
  symm
  refine eq_selfAdjointRangeInv_of_mem_closure_of_apply_eq T hT (y₁ + y₂)
    (Submodule.add_mem _ (selfAdjointRangeInv_mem_closure T hT y₁)
      (selfAdjointRangeInv_mem_closure T hT y₂)) ?_
  rw [map_add, apply_selfAdjointRangeInv, apply_selfAdjointRangeInv, Submodule.coe_add]

/-- Scalar homogeneity of `selfAdjointRangeInv` on `LinearMap.range T`. -/
@[simp, grind =]
theorem selfAdjointRangeInv_smul (T : H →L[ℝ] H) (hT : IsSelfAdjoint T) (c : ℝ)
    (y : LinearMap.range (T : H →ₗ[ℝ] H)) :
    selfAdjointRangeInv T hT (c • y) = c • selfAdjointRangeInv T hT y := by
  symm
  refine eq_selfAdjointRangeInv_of_mem_closure_of_apply_eq T hT (c • y)
    (Submodule.smul_mem _ c (selfAdjointRangeInv_mem_closure T hT y)) ?_
  rw [map_smul, apply_selfAdjointRangeInv, Submodule.coe_smul]

/-- `selfAdjointRangeInv T hT 0 = 0`. -/
@[simp, grind =]
theorem selfAdjointRangeInv_zero (T : H →L[ℝ] H) (hT : IsSelfAdjoint T) :
    selfAdjointRangeInv T hT 0 = 0 := by
  symm
  exact eq_selfAdjointRangeInv_of_mem_closure_of_apply_eq T hT 0 (Submodule.zero_mem _) (map_zero T)

/-- When `T` is injective (`LinearMap.ker T = ⊥`), `selfAdjointRangeInv T hT ⟨T x, _⟩ = x` for
every `x : H`. -/
theorem selfAdjointRangeInv_eq_of_ker_eq_bot (T : H →L[ℝ] H) (hT : IsSelfAdjoint T)
    (hker : LinearMap.ker (T : H →ₗ[ℝ] H) = ⊥) (x : H) :
    selfAdjointRangeInv T hT ⟨T x, ⟨x, rfl⟩⟩ = x := by
  have hcl : (LinearMap.range (T : H →ₗ[ℝ] H)).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,
      ← ker_eq_orthogonal_range_of_isSelfAdjoint hT, hker, Submodule.bot_orthogonal_eq_top]
  exact (eq_selfAdjointRangeInv_of_mem_closure_of_apply_eq T hT ⟨T x, ⟨x, rfl⟩⟩
    (hcl ▸ Submodule.mem_top) rfl).symm

end SelfAdjointRangeInv

/-! ### 4. Tikhonov Resolvent Perturbation & Spectral Source-Condition Bias Bound -/

section TikhonovPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact second resolvent difference identity for `posAddSmulEquiv`:
`(B + ε I)⁻¹ y - (A + ε I)⁻¹ x = (B + ε I)⁻¹ (y - x) + (B + ε I)⁻¹ ((A - B) ((A + ε I)⁻¹ x))`. -/
theorem posAddSmulEquiv_symm_sub_posAddSmulEquiv_symm {A B : H →L[ℝ] H}
    (hA : A.IsPositive) (hB : B.IsPositive) {ε : ℝ} (hε : 0 < ε) (x y : H) :
    (posAddSmulEquiv B hB hε).symm y - (posAddSmulEquiv A hA hε).symm x =
      (posAddSmulEquiv B hB hε).symm (y - x) +
        (posAddSmulEquiv B hB hε).symm ((A - B) ((posAddSmulEquiv A hA hε).symm x)) := by
  set R_A := posAddSmulEquiv A hA hε
  set R_B := posAddSmulEquiv B hB hε
  set u := R_A.symm x
  apply R_B.injective
  rw [map_sub, map_add, R_B.apply_symm_apply, R_B.apply_symm_apply, R_B.apply_symm_apply]
  have hAu : A u + ε • u = x := by
    rw [← posAddSmulEquiv_apply A hA hε u]
    exact R_A.apply_symm_apply x
  have hBu : R_B u = B u + ε • u := posAddSmulEquiv_apply B hB hε u
  rw [hBu, sub_apply, ← hAu]
  abel

/-- Uniform contraction bound for the Tikhonov filter: for any positive operator `A : H →L[ℝ] H`
and `0 < ε`, `‖(A + ε I)⁻¹ ∘L A‖ ≤ 1`. -/
theorem opNorm_posAddSmulEquiv_symm_comp_self_le_one (A : H →L[ℝ] H) (hA : A.IsPositive)
    {ε : ℝ} (hε : 0 < ε) :
    ‖(posAddSmulEquiv A hA hε).symm.toContinuousLinearMap ∘L A‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, comp_apply, ContinuousLinearEquiv.coe_coe]
  set u := (posAddSmulEquiv A hA hε).symm (A v)
  have hu : A u + ε • u = A v := by
    rw [← posAddSmulEquiv_apply A hA hε u]
    exact (posAddSmulEquiv A hA hε).apply_symm_apply (A v)
  have hdiff : ε • u = A (v - u) := by
    rw [map_sub]
    exact eq_sub_of_add_eq' hu
  have hnn : 0 ≤ ⟪A (v - u), v - u⟫_ℝ := by simpa using hA.re_inner_nonneg_left (v - u)
  rw [← hdiff, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq] at hnn
  have huv : ‖u‖ ^ 2 ≤ ⟪u, v⟫_ℝ := by nlinarith
  have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have hsq : ‖u‖ ^ 2 ≤ ‖u‖ * ‖v‖ := huv.trans hcs
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]; exact norm_nonneg v
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    nlinarith

/-- Scalar spectral source-condition bias inequality: for `0 ≤ lam`, `0 < ε`, and `0 < β ≤ 1`,
`ε * lam ^ β / (lam + ε) ≤ ε ^ β`. -/
theorem tikhonov_bias_scalar_le {lam ε β : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ε * lam ^ β / (lam + ε) ≤ ε ^ β := by
  have hden : 0 < lam + ε := by linarith
  rw [div_le_iff₀ hden]
  by_cases hlam0 : lam = 0
  · rw [hlam0, Real.zero_rpow hβ0.ne', mul_zero, zero_add]
    exact mul_nonneg (Real.rpow_nonneg hε.le β) hε.le
  rcases eq_or_lt_of_le hβ1 with rfl | hβlt
  · rw [Real.rpow_one, Real.rpow_one]
    nlinarith
  have h1m : 0 < 1 - β := sub_pos.mpr hβlt
  have hsplit : ε * lam ^ β = ε ^ β * (lam ^ β * ε ^ (1 - β)) := by
    rw [← mul_assoc, mul_comm (ε ^ β) (lam ^ β), mul_assoc, ← Real.rpow_add hε,
      add_sub_cancel, Real.rpow_one, mul_comm]
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε.le β)
  have hgeom := Real.geom_mean_le_arith_mean2_weighted hβ0.le h1m.le hlam hε.le
    (add_sub_cancel β 1)
  have hlin : β * lam + (1 - β) * ε ≤ lam + ε := by nlinarith
  exact hgeom.trans hlin

/-- Hilbert-basis Tikhonov bias bound under a Hölder spectral source condition `R = A^β w`:
if a Hilbert basis `b` diagonalizes positive `A` with eigenvalues `lam i ≥ 0` and
`b.repr R i = (lam i) ^ β * b.repr w i` (`0 < β ≤ 1`), then
`‖(posAddSmulEquiv A hA hε).symm (A R) - R‖ ≤ ε ^ β * ‖w‖`. -/
theorem norm_tikhonov_bias_le_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℝ H)
    {A : H →L[ℝ] H} (hA : A.IsPositive) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (heig : ∀ i, A (b i) = lam i • b i) {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {R w : H} (hsrc : ∀ i, b.repr R i = (lam i) ^ β * b.repr w i) :
    ‖(posAddSmulEquiv A hA hε).symm (A R) - R‖ ≤ ε ^ β * ‖w‖ := by
  set d : H := (posAddSmulEquiv A hA hε).symm (A R) - R
  have hd_eq : A d + ε • d = -(ε • R) := by
    have h1 : A ((posAddSmulEquiv A hA hε).symm (A R)) +
        ε • (posAddSmulEquiv A hA hε).symm (A R) = A R := by
      rw [← posAddSmulEquiv_apply A hA hε ((posAddSmulEquiv A hA hε).symm (A R))]
      exact (posAddSmulEquiv A hA hε).apply_symm_apply (A R)
    simp only [d, map_sub, smul_sub]
    have h2 : A ((posAddSmulEquiv A hA hε).symm (A R)) - A R +
        (ε • (posAddSmulEquiv A hA hε).symm (A R) - ε • R) =
        (A ((posAddSmulEquiv A hA hε).symm (A R)) +
          ε • (posAddSmulEquiv A hA hε).symm (A R)) - A R - ε • R := by abel
    rw [h2, h1, sub_self, zero_sub]
  have hrepr_A : ∀ (u : H) (i : ι), b.repr (A u) i = lam i * b.repr u i := fun u i ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    have hsym : ⟪b i, A u⟫_ℝ = ⟪A (b i), u⟫_ℝ := (hA.isSymmetric (b i) u).symm
    rw [hsym, heig i, real_inner_smul_left]
  have hrepr_d : ∀ i : ι, b.repr d i = -(ε * (lam i) ^ β / (lam i + ε)) * b.repr w i := fun i ↦ by
    have hden : lam i + ε ≠ 0 := by linarith [hlam i]
    have hi := congrArg (fun u : H ↦ b.repr u i) hd_eq
    simp only [map_add, map_smul, map_neg, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_neg,
      Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hrepr_A d i, hsrc i] at hi
    have hfac : (lam i + ε) * b.repr d i = -(ε * (lam i) ^ β * b.repr w i) := by linarith
    calc b.repr d i = (lam i + ε) * b.repr d i / (lam i + ε) := (mul_div_cancel_left₀ _ hden).symm
      _ = -(ε * (lam i) ^ β * b.repr w i) / (lam i + ε) := by rw [hfac]
      _ = -(ε * (lam i) ^ β / (lam i + ε)) * b.repr w i := by ring
  have hparseval (u : H) : ∑' i : ι, (b.repr u i) ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner u u]
    refine tsum_congr fun i ↦ ?_
    rw [sq, b.repr_apply_apply, real_inner_comm (b i) u]
  have hsumm (u : H) : Summable (fun i : ι ↦ (b.repr u i) ^ 2) := by
    convert b.summable_inner_mul_inner u u using 1
    funext i
    rw [sq, b.repr_apply_apply, real_inner_comm (b i) u]
  have hterm_le : ∀ i : ι, (b.repr d i) ^ 2 ≤ (ε ^ β) ^ 2 * (b.repr w i) ^ 2 := fun i ↦ by
    rw [hrepr_d i, mul_pow, neg_sq]
    have hsc : ε * (lam i) ^ β / (lam i + ε) ≤ ε ^ β :=
      tikhonov_bias_scalar_le (hlam i) hε hβ0 hβ1
    have hsc_nn : 0 ≤ ε * (lam i) ^ β / (lam i + ε) :=
      div_nonneg (mul_nonneg hε.le (Real.rpow_nonneg (hlam i) β)) (by linarith [hlam i])
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsc_nn hsc 2) (sq_nonneg _)
  have hnorm_sq : ‖d‖ ^ 2 ≤ (ε ^ β * ‖w‖) ^ 2 := by
    rw [mul_pow, ← hparseval d, ← hparseval w, ← tsum_mul_left]
    exact (hsumm d).tsum_le_tsum hterm_le ((hsumm w).mul_left _)
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.rpow_nonneg hε.le β) (norm_nonneg w)) hnorm_sq

/-- **Master Tikhonov resolvent perturbation & bias bound**: for positive operators
`A, B : H →L[ℝ] H`, `0 < ε`, a Hilbert basis `b` diagonalizing `A` with eigenvalues `lam i ≥ 0`,
and a source vector `R` satisfying `b.repr R i = (lam i) ^ β * b.repr w i` (`0 < β ≤ 1`),
`‖(B + ε I)⁻¹ y - R‖ ≤ ε⁻¹ * ‖y - A R‖ + ε⁻¹ * ‖B - A‖ * ‖R‖ + ε ^ β * ‖w‖`. -/
theorem norm_posAddSmulEquiv_symm_sub_le {ι : Type*} (b : HilbertBasis ι ℝ H)
    {A B : H →L[ℝ] H} (hA : A.IsPositive) (hB : B.IsPositive)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (heig : ∀ i, A (b i) = lam i • b i)
    {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {R w : H} (hsrc : ∀ i, b.repr R i = (lam i) ^ β * b.repr w i) (y : H) :
    ‖(posAddSmulEquiv B hB hε).symm y - R‖ ≤
      ε⁻¹ * ‖y - A R‖ + ε⁻¹ * ‖B - A‖ * ‖R‖ + ε ^ β * ‖w‖ := by
  set R_A := posAddSmulEquiv A hA hε
  set R_B := posAddSmulEquiv B hB hε
  have hsplit : R_B.symm y - R =
      R_B.symm (y - A R) + R_B.symm ((A - B) (R_A.symm (A R))) + (R_A.symm (A R) - R) := by
    have hres := posAddSmulEquiv_symm_sub_posAddSmulEquiv_symm hA hB hε (A R) y
    calc R_B.symm y - R
        = (R_B.symm y - R_A.symm (A R)) + (R_A.symm (A R) - R) := by abel
      _ = R_B.symm (y - A R) + R_B.symm ((A - B) (R_A.symm (A R))) + (R_A.symm (A R) - R) := by
          rw [hres]
  have hRB_norm : ‖R_B.symm.toContinuousLinearMap‖ ≤ ε⁻¹ :=
    opNorm_posAddSmulEquiv_symm_le B hB hε
  have hterm1 : ‖R_B.symm (y - A R)‖ ≤ ε⁻¹ * ‖y - A R‖ :=
    (R_B.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hRB_norm (norm_nonneg _))
  have hAR_norm : ‖R_A.symm (A R)‖ ≤ ‖R‖ := by
    have hcomp : R_A.symm (A R) = (R_A.symm.toContinuousLinearMap ∘L A) R := rfl
    rw [hcomp]
    exact ((R_A.symm.toContinuousLinearMap ∘L A).le_opNorm R).trans <| by
      simpa using mul_le_mul_of_nonneg_right
        (opNorm_posAddSmulEquiv_symm_comp_self_le_one A hA hε) (norm_nonneg R)
  have hAB_eq : ‖A - B‖ = ‖B - A‖ := norm_sub_rev A B
  have hterm2 : ‖R_B.symm ((A - B) (R_A.symm (A R)))‖ ≤ ε⁻¹ * ‖B - A‖ * ‖R‖ := by
    calc ‖R_B.symm ((A - B) (R_A.symm (A R)))‖
        ≤ ‖R_B.symm.toContinuousLinearMap‖ * ‖(A - B) (R_A.symm (A R))‖ :=
          R_B.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ε⁻¹ * (‖A - B‖ * ‖R_A.symm (A R)‖) :=
          mul_le_mul hRB_norm ((A - B).le_opNorm _) (norm_nonneg _) (inv_nonneg.mpr hε.le)
      _ ≤ ε⁻¹ * (‖B - A‖ * ‖R‖) := by
          rw [hAB_eq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hAR_norm (norm_nonneg _)) (inv_nonneg.mpr hε.le)
      _ = ε⁻¹ * ‖B - A‖ * ‖R‖ := by ring
  have hterm3 : ‖R_A.symm (A R) - R‖ ≤ ε ^ β * ‖w‖ :=
    norm_tikhonov_bias_le_of_hilbertBasis b hA hlam heig hε hβ0 hβ1 hsrc
  rw [hsplit]
  calc ‖R_B.symm (y - A R) + R_B.symm ((A - B) (R_A.symm (A R))) + (R_A.symm (A R) - R)‖
      ≤ ‖R_B.symm (y - A R) + R_B.symm ((A - B) (R_A.symm (A R)))‖ + ‖R_A.symm (A R) - R‖ :=
        norm_add_le _ _
    _ ≤ ‖R_B.symm (y - A R)‖ + ‖R_B.symm ((A - B) (R_A.symm (A R)))‖ + ‖R_A.symm (A R) - R‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ ≤ ε⁻¹ * ‖y - A R‖ + ε⁻¹ * ‖B - A‖ * ‖R‖ + ε ^ β * ‖w‖ :=
        add_le_add (add_le_add hterm1 hterm2) hterm3

end TikhonovPerturbation

end ContinuousLinearMap

/-! ### 5. Nontrivial Positive & Negative Witnesses -/

section Witnesses

namespace RKHS

/-- Concrete positive witness for `RKHS.IsExtendedCarleman` on `EuclideanSpace ℝ (Fin 2)`:
the continuous linear evaluation map `v ↦ (x ↦ ⟪v, x⟫_ℝ)` into
`EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ` is an extended Carleman operator whose inducing function is the
identity `x ↦ x`. -/
theorem exists_isExtendedCarleman_witness_finTwo :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      (hA : IsExtendedCarleman A),
      ∀ x : EuclideanSpace ℝ (Fin 2), hA.inducingFun x = x := by
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap
  have hA : IsExtendedCarleman A := fun x ↦ by
    have hfun : (fun h : EuclideanSpace ℝ (Fin 2) ↦ A h x) = fun h ↦ ⟪h, x⟫_ℝ := rfl
    rw [hfun]
    exact continuous_id.inner continuous_const
  refine ⟨A, hA, fun x ↦ (hA.inducingFun_unique fun h ↦ ?_).symm⟩
  exact real_inner_comm h x

/-- Concrete negative (non-tautology) witness for `RKHS.IsExtendedCarleman`: on the
infinite-dimensional real Hilbert space `ℓ²(ℕ, ℝ)`, there exists a discontinuous linear functional
producing a linear map `A : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)` that is *not* an
extended Carleman operator. -/
theorem exists_not_isExtendedCarleman_witness :
    ∃ A : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ((Fin 2 → ℝ) →ₗ[ℝ] ℝ), ¬ IsExtendedCarleman A := by
  classical
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  have hinf : ¬ FiniteDimensional ℝ H := by
    intro hfin
    have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single 2 n (1 : ℝ)) := by
      rw [linearIndependent_iff']
      intro s g hg i hi
      have hev : (∑ j ∈ s, g j • lp.single 2 j (1 : ℝ)) i = 0 := by
        rw [hg]; rfl
      have hsn : (∑ j ∈ s, g j • lp.single 2 j (1 : ℝ)) i = g i := by
        rw [FunLike.coe_sum, Finset.sum_apply]
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single i]
        · simp
        · intro c _ hci
          simp [Ne.symm hci]
        · intro hi'
          exact (hi' hi).elim
      linarith
    have hcard := LinearIndependent.cardinal_lift_le_rank hli
    have hlt : Module.rank ℝ H < Cardinal.aleph0 := Module.rank_lt_aleph0 ℝ H
    simp only [Cardinal.lift_id, Cardinal.mk_nat] at hcard
    exact not_lt_of_ge hcard hlt
  have hbasis := Module.Basis.ofVectorSpace ℝ H
  let B := Module.Basis.ofVectorSpaceIndex ℝ H
  have hB_inf : Infinite B := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hinf (Module.Finite.of_basis hbasis)
  let e : ℕ ↪ B := Infinite.natEmbedding B
  let φ : H →ₗ[ℝ] ℝ := hbasis.constr ℝ fun b ↦
    if h : ∃ n : ℕ, e n = b then ((h.choose : ℝ) + 1) * ‖hbasis b‖ else 0
  have hφ_not_cont : ¬ Continuous φ := by
    intro hcont
    let φc : H →L[ℝ] ℝ := ⟨φ, hcont⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖φc‖
    have hbn : hbasis (e n) ≠ 0 := hbasis.ne_zero (e n)
    have hnorm_pos : 0 < ‖hbasis (e n)‖ := norm_pos_iff.mpr hbn
    have heval : φ (hbasis (e n)) = ((n : ℝ) + 1) * ‖hbasis (e n)‖ := by
      have hex : ∃ m : ℕ, e m = e n := ⟨n, rfl⟩
      have hch : hex.choose = n := e.injective hex.choose_spec
      simp only [φ, Module.Basis.constr_basis, dite_eq_left hex, hch]
    have hle : ‖φc (hbasis (e n))‖ ≤ ‖φc‖ * ‖hbasis (e n)‖ := φc.le_opNorm (hbasis (e n))
    have hval : ‖φc (hbasis (e n))‖ = ((n : ℝ) + 1) * ‖hbasis (e n)‖ := by
      change |φ (hbasis (e n))| = _
      rw [heval, abs_of_pos (mul_pos (by positivity) hnorm_pos)]
    rw [hval] at hle
    nlinarith
  let A : H →ₗ[ℝ] ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) :=
    { toFun := fun h ↦ (LinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight (φ h)
      map_add' := fun h₁ h₂ ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.add_apply, map_add,
          smul_eq_mul]
        ring
      map_smul' := fun c h ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.smul_apply, map_smul,
          RingHom.id_apply, smul_eq_mul]
        ring }
  refine ⟨A, fun hA ↦ hφ_not_cont ?_⟩
  have hcont0 := (isExtendedCarleman_iff A).mp hA (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  have hfun : (fun h : H ↦ A h (fun i : Fin 2 ↦ if i = 0 then 1 else 0)) = φ := by
    ext h; simp [A]
  rwa [hfun] at hcont0

end RKHS

namespace ContinuousLinearMap

/-- Concrete nontrivial witness for `selfAdjointRangeInv` on `EuclideanSpace ℝ (Fin 2)`:
for the rank-one self-adjoint projection `fstProjFinTwo` (whose kernel is nontrivial),
`selfAdjointRangeInv` maps `!₂[3, 0]` to `!₂[3, 0]`, whereas `!₂[3, 5]` also solves
`fstProjFinTwo x = !₂[3, 0]` yet differs from the range inverse. -/
theorem selfAdjointRangeInv_fstProjFinTwo_witness :
    ∃ (hT : IsSelfAdjoint fstProjFinTwo)
      (hy : !₂[(3 : ℝ), 0] ∈
        LinearMap.range (fstProjFinTwo : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))),
      selfAdjointRangeInv fstProjFinTwo hT ⟨!₂[3, 0], hy⟩ = !₂[3, 0] ∧
      fstProjFinTwo !₂[3, 5] = !₂[3, 0] ∧
      (!₂[(3 : ℝ), 5] ≠ !₂[3, 0]) := by
  have hT : IsSelfAdjoint fstProjFinTwo := by
    rw [isSelfAdjoint_iff_isSymmetric]
    intro u v
    change ⟪fstProjFinTwo u, v⟫_ℝ = ⟪u, fstProjFinTwo v⟫_ℝ
    simp only [PiLp.inner_apply, Fin.sum_univ_two, fstProjFinTwo_apply, ↓reduceIte,
      RCLike.inner_apply, conj_trivial]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [h10, mul_comm]
  have h30 : fstProjFinTwo !₂[3, 0] = !₂[3, 0] := by
    ext i; fin_cases i <;> simp [fstProjFinTwo_apply]
  have h35 : fstProjFinTwo !₂[3, 5] = !₂[3, 0] := by
    ext i; fin_cases i <;> simp [fstProjFinTwo_apply]
  have hy : !₂[(3 : ℝ), 0] ∈
      LinearMap.range (fstProjFinTwo : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨!₂[3, 0], h30⟩
  refine ⟨hT, hy, ?_, h35, ?_⟩
  · symm
    refine eq_selfAdjointRangeInv_of_mem_closure_of_apply_eq fstProjFinTwo hT ⟨!₂[3, 0], hy⟩
      (Submodule.le_topologicalClosure _ hy) h30
  · intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    norm_num at h1

/-- Concrete nontrivial witness for `norm_tikhonov_bias_le_of_hilbertBasis` on
`EuclideanSpace ℝ (Fin 2)`: for the positive rank-one projection `fstProjFinTwo`, diagonalized
by the standard orthonormal basis with eigenvalues `(1, 0)`, source vector `R = w = !₂[1, 0]`
(`β = 1`), and `ε = 1`, the Tikhonov bias norm equals `1/2 ≤ 1 ^ 1 * ‖w‖ = 1`. -/
theorem tikhonov_bias_fstProjFinTwo_witness :
    ∃ (hA : fstProjFinTwo.IsPositive) (b : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ i : Fin 2, fstProjFinTwo (b i) = (if i = 0 then (1 : ℝ) else 0) • b i) ∧
      ‖(posAddSmulEquiv fstProjFinTwo hA zero_lt_one).symm (fstProjFinTwo !₂[1, 0]) -
        !₂[1, 0]‖ ≤ (1 : ℝ) ^ (1 : ℝ) * ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(posAddSmulEquiv fstProjFinTwo hA zero_lt_one).symm (fstProjFinTwo !₂[1, 0]) -
        !₂[1, 0]‖ = (1 / 2 : ℝ) := by
  have hA : fstProjFinTwo.IsPositive := by
    rw [isPositive_iff']
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [isSelfAdjoint_iff_isSymmetric]
      intro u v
      change ⟪fstProjFinTwo u, v⟫_ℝ = ⟪u, fstProjFinTwo v⟫_ℝ
      simp only [PiLp.inner_apply, Fin.sum_univ_two, fstProjFinTwo_apply, ↓reduceIte,
        RCLike.inner_apply, conj_trivial]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [h10, mul_comm]
    · rw [RCLike.nonneg_iff]
      refine ⟨?_, rfl⟩
      simp only [RCLike.re_to_real, PiLp.inner_apply, Fin.sum_univ_two, fstProjFinTwo_apply,
        ↓reduceIte, RCLike.inner_apply, conj_trivial]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [h10, mul_self_nonneg]
  let b : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hlam : ∀ i : Fin 2, 0 ≤ lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have heig : ∀ i : Fin 2, fstProjFinTwo (b i) = lam i • b i := fun i ↦ by
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [b, lam, fstProjFinTwo_apply, EuclideanSpace.basisFun_apply]
  have hsrc : ∀ i : Fin 2, b.repr !₂[(1 : ℝ), 0] i = (lam i) ^ (1 : ℝ) * b.repr !₂[(1 : ℝ), 0] i :=
    fun i ↦ by
      rw [b.repr_apply_apply]
      fin_cases i
      · simp [lam]
      · simp [b, lam, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
  have hbound := norm_tikhonov_bias_le_of_hilbertBasis b hA hlam heig zero_lt_one zero_lt_one
    le_rfl hsrc
  have hsol : (posAddSmulEquiv fstProjFinTwo hA zero_lt_one).symm (fstProjFinTwo !₂[1, 0]) =
      !₂[(1 / 2 : ℝ), 0] := by
    apply (posAddSmulEquiv fstProjFinTwo hA zero_lt_one).injective
    rw [(posAddSmulEquiv fstProjFinTwo hA zero_lt_one).apply_symm_apply, posAddSmulEquiv_apply]
    ext i; fin_cases i <;> norm_num [fstProjFinTwo_apply]
  refine ⟨hA, b, heig, hbound, ?_⟩
  rw [hsol]
  have hsq : ‖(!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 0]‖ ^ 2 =
      (1 / 2 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num
  nlinarith [norm_nonneg ((!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 0])]

end ContinuousLinearMap

end Witnesses
