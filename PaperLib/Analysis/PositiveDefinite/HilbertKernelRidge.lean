module

public import PaperLib.Analysis.InnerProductSpace.Tikhonov
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Positive.Trace
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Hilbert-Valued Kernel Ridge Regression, Resolvent Stability, and Effective Dimension

This module develops domain-agnostic real Hilbert-valued Kernel Ridge Regression (KRR) on
Mathlib's vector-valued reproducing kernel Hilbert space interface `RKHS ℝ H X V`
(`Mathlib.Analysis.InnerProductSpace.Reproducing`), building directly on the Tikhonov
regularization framework (`PaperLib.Analysis.InnerProductSpace.Tikhonov`), Aronszajn's
reproducing-kernel uniqueness and pullback theory
(`PaperLib.Analysis.PositiveDefinite.Aronszajn`), and `TauCeti`'s trace-class / nuclear
approximation-number API (`TauCeti.Analysis.OperatorIdeal.Nuclear.Basic`).

## Main declarations

* `ContinuousLinearMap.posAddSmulEquiv`, `ContinuousLinearMap.effectiveDim`,
  `ContinuousLinearMap.effectiveDim_nonneg`, `ContinuousLinearMap.effectiveDim_eq_trace`:
  general positive-plus-scalar resolvent and effective dimension via the nuclear
  approximation-number gauge.
* `RKHS.IsScalarIdKernel`, `RKHS.isScalarIdKernel_iff`, `RKHS.IsScalarIdKernel.diag_nonneg`,
  `RKHS.IsScalarIdKernel.symm`, `RKHS.IsScalarIdKernel.norm_kerFun`,
  `RKHS.IsScalarIdKernel.norm_kerFun_sub`, `RKHS.IsScalarIdKernel.norm_apply_le`:
  separable (scalar-times-identity) vector-valued reproducing kernels.
* `RKHS.polyKernel`, `RKHS.polyKernel_def`, `RKHS.posSemidef_polyKernel`,
  `RKHS.polyKernel_linearIsometry`, `RKHS.exists_polyKernel_diag_le_on_bounded`,
  `RKHS.exists_polyKernel_feature_lipschitz_on_bounded`,
  `RKHS.exists_kerFun_lipschitz_polyKernel`: polynomial inner-product kernels on real inner-product
  spaces, positive semidefiniteness, isometry invariance, and uniform boundedness / feature-map
  Lipschitz bounds on bounded sets.
* `RKHS.involutionEquiv`, `RKHS.involutionEquiv_apply`, `RKHS.involutionEquiv_symm_apply`,
  `RKHS.involutionEquiv_involutive`, `RKHS.involutionEquiv_kerFun`: isometric input-involution
  pullback equivalence on an invariant RKHS.
* `RKHS.sampleEvalOp`, `RKHS.empiricalCovOp`, `RKHS.empiricalRHS`, `RKHS.krrObjective`,
  `RKHS.krrEstimator`, `RKHS.empiricalResolvent`, `RKHS.norm_krrEstimator_sub_le`:
  empirical Hilbert-valued KRR objective, scaled evaluation operator, empirical covariance
  operator, boundedly invertible resolvent, unique global minimizer with normal-equation
  characterization, input-involution and target-isometry equivariance, scalar-Gram representer
  system, and the resolvent input-perturbation theorem.
* `RKHS.covOp`, `RKHS.isSelfAdjoint_covOp`, `RKHS.isPositive_covOp`: Bochner-integral population
  covariance operator.
* `RKHS.exists_scalarId_polyKernel_witness`, `RKHS.exists_not_isScalarIdKernel_finTwo`,
  `RKHS.exists_nontrivial_krrEstimator_finTwo`: concrete non-vacuity and non-tautology witnesses on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Yongkang Huo, Thomas Chaffey, Rodolphe Sepulchre, *Kernel Modelling of Fading Memory Systems*,
  arXiv:2403.11945 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

/-! ### Positive-plus-scalar resolvent and effective dimension -/

namespace ContinuousLinearMap

section PosAddSmul

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a positive bounded operator `T : H →L[ℝ] H` on a real Hilbert space and `0 < lam`,
the shifted operator `T + lam • 1` is a boundedly invertible continuous linear equivalence
`H ≃L[ℝ] H`. -/
def posAddSmulEquiv (T : H →L[ℝ] H) (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    H ≃L[ℝ] H :=
  ContinuousLinearEquiv.ofUnit <|
    (isUnit_of_coercive (T + lam • (1 : H →L[ℝ] H)) hlam fun v ↦ by
      have hTv : 0 ≤ ⟪T v, v⟫_ℝ := by simpa using hT.re_inner_nonneg_left v
      simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, RCLike.re_to_real]
      linarith).unit

/-- Evaluation formula for the forward action of `ContinuousLinearMap.posAddSmulEquiv`. -/
@[simp, grind =]
theorem posAddSmulEquiv_apply (T : H →L[ℝ] H) (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam)
    (v : H) :
    posAddSmulEquiv T hT hlam v = T v + lam • v := by rfl

/-- The coerced continuous linear map of `posAddSmulEquiv T hT hlam` is `T + lam • 1`. -/
theorem posAddSmulEquiv_toCLM (T : H →L[ℝ] H) (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    (posAddSmulEquiv T hT hlam : H →L[ℝ] H) = T + lam • (1 : H →L[ℝ] H) := by
  ext v; exact posAddSmulEquiv_apply T hT hlam v

/-- Operator-norm resolvent bound: `‖(T + lam • 1)⁻¹‖ ≤ lam⁻¹`. -/
theorem opNorm_posAddSmulEquiv_symm_le (T : H →L[ℝ] H) (hT : T.IsPositive) {lam : ℝ}
    (hlam : 0 < lam) :
    ‖(posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap‖ ≤ lam⁻¹ := by
  refine opNorm_le_bound _ (inv_nonneg.mpr hlam.le) fun v ↦ ?_
  set u := (posAddSmulEquiv T hT hlam).symm v
  have hcoer : lam * ‖u‖ ≤ ‖(T + lam • (1 : H →L[ℝ] H)) u‖ :=
    mul_norm_le_norm_apply_of_coercive (T + lam • (1 : H →L[ℝ] H)) (fun w ↦ by
      have hTw : 0 ≤ ⟪T w, w⟫_ℝ := by simpa using hT.re_inner_nonneg_left w
      simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, RCLike.re_to_real]
      linarith) u
  have huv : (T + lam • (1 : H →L[ℝ] H)) u = v :=
    (posAddSmulEquiv T hT hlam).apply_symm_apply v
  rw [huv] at hcoer
  rw [ContinuousLinearEquiv.coe_coe]
  calc ‖u‖ = lam⁻¹ * (lam * ‖u‖) := by rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
    _ ≤ lam⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_left hcoer (inv_nonneg.mpr hlam.le)

/-- Self-adjointness of the inverse resolvent `(T + lam • 1)⁻¹`. -/
theorem isSelfAdjoint_posAddSmulEquiv_symm (T : H →L[ℝ] H) (hT : T.IsPositive) {lam : ℝ}
    (hlam : 0 < lam) :
    IsSelfAdjoint (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro u v
  set R := posAddSmulEquiv T hT hlam
  have hsym : ∀ a b : H, ⟪R a, b⟫_ℝ = ⟪a, R b⟫_ℝ := fun a b ↦ by
    simp only [R, posAddSmulEquiv_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    have hT_sym : ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ := hT.isSymmetric a b
    rw [hT_sym]
  have h := hsym (R.symm u) (R.symm v)
  rw [R.apply_symm_apply, R.apply_symm_apply] at h
  exact h.symm

/-- `T` commutes with `(T + lam • 1)⁻¹`. -/
theorem comp_posAddSmulEquiv_symm_comm (T : H →L[ℝ] H) (hT : T.IsPositive) {lam : ℝ}
    (hlam : 0 < lam) :
    T.comp (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap =
      (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap.comp T := by
  set R := posAddSmulEquiv T hT hlam
  ext v
  apply R.injective
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, R.apply_symm_apply]
  have hcomm : R (T (R.symm v)) = T (R (R.symm v)) := by
    rw [posAddSmulEquiv_apply, posAddSmulEquiv_apply, map_add, map_smul]
  rw [hcomm, R.apply_symm_apply]

/-- The operator `T (T + lam • 1)⁻¹` is positive for positive `T` and `0 < lam`. -/
theorem isPositive_comp_posAddSmulEquiv_symm (T : H →L[ℝ] H) (hT : T.IsPositive) {lam : ℝ}
    (hlam : 0 < lam) :
    (T.comp (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap).IsPositive := by
  set R := posAddSmulEquiv T hT hlam
  rw [isPositive_iff']
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [isSelfAdjoint_iff', adjoint_comp,
      (isSelfAdjoint_posAddSmulEquiv_symm T hT hlam).adjoint_eq, hT.isSelfAdjoint.adjoint_eq]
    exact (comp_posAddSmulEquiv_symm_comm T hT hlam).symm
  · set w := R.symm v
    have hv : v = T w + lam • w := (R.apply_symm_apply v).symm
    have hTw_nonneg : 0 ≤ ⟪T w, w⟫_ℝ := by simpa using hT.re_inner_nonneg_left w
    have hcomp : (T.comp R.symm.toContinuousLinearMap) v = T w := rfl
    rw [hcomp, hv, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hlam.le hTw_nonneg)

/-- The **effective dimension** (degrees of freedom) of a positive self-adjoint operator
`T : H →L[ℝ] H` at regularization level `lam > 0`, defined as the real nuclear gauge
`(T (T + lam • 1)⁻¹).nuclearENorm.toReal`. -/
def effectiveDim (T : H →L[ℝ] H) (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) : ℝ :=
  ENNReal.toReal (T.comp (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap).nuclearENorm

/-- Unfolding formula for `ContinuousLinearMap.effectiveDim`. -/
theorem effectiveDim_def (T : H →L[ℝ] H) (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    effectiveDim T hT hlam =
      ENNReal.toReal
        (T.comp (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap).nuclearENorm := by
  rfl

/-- Effective dimension is always nonnegative. -/
theorem effectiveDim_nonneg (T : H →L[ℝ] H) (hT : T.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ effectiveDim T hT hlam :=
  ENNReal.toReal_nonneg

/-- On a finite-dimensional real Hilbert space, `effectiveDim T hT hlam` equals the linear-algebraic
trace `LinearMap.trace ℝ H (T ∘ (T + lam • 1)⁻¹)`. -/
theorem effectiveDim_eq_trace [FiniteDimensional ℝ H] (T : H →L[ℝ] H) (hT : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    effectiveDim T hT hlam =
      LinearMap.trace ℝ H
        ((T.comp (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap : H →L[ℝ] H) :
          H →ₗ[ℝ] H) := by
  set A : H →L[ℝ] H := T.comp (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap
  have hApos : A.IsPositive := isPositive_comp_posAddSmulEquiv_symm T hT hlam
  set n := Module.finrank ℝ H
  have hrank : LinearMap.rank (A : H →ₗ[ℝ] H) ≤ n := by
    rw [show (n : Cardinal) = Module.rank ℝ H from Module.finrank_eq_rank ℝ H]
    exact Submodule.rank_le (LinearMap.range (A : H →ₗ[ℝ] H))
  have hA_enorm : A.nuclearENorm = (A.kyFanGauge n : ℝ≥0∞) :=
    A.nuclearENorm_eq_kyFanGauge_of_rank_le hrank
  rw [effectiveDim_def, hA_enorm]
  change (A.kyFanGauge n : ℝ) = _
  rw [kyFanGauge_eq_kyFanSum]
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv, hsum⟩ := hApos.toLinearMap.exists_orthonormal_sum_re_inner_eq_kyFanSum le_rfl
    have hle := (A : H →ₗ[ℝ] H).sum_re_inner_le_re_trace_of_re_inner_nonneg
      hApos.toLinearMap.re_inner_nonneg_right hv
    rw [← hsum]
    simpa only [RCLike.re_to_real] using hle
  · let b := stdOrthonormalBasis ℝ H
    rw [LinearMap.trace_eq_sum_inner _ b]
    have hnn : 0 ≤ ∑ i, ⟪b i, (A : H →ₗ[ℝ] H) (b i)⟫_ℝ :=
      Finset.sum_nonneg fun i _ ↦ by simpa using hApos.re_inner_nonneg_right (b i)
    have hbound := (A : H →ₗ[ℝ] H).norm_sum_inner_le_kyFanSum b.orthonormal b.orthonormal
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Fintype.card_fin] at hbound
    exact hbound

end PosAddSmul

end ContinuousLinearMap

/-! ### Separable (scalar-times-identity) vector-valued RKHSs -/

namespace RKHS

section ScalarIdKernel

variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X V]

/-- A real vector-valued RKHS `H` on `X → V` has a **separable (scalar-times-identity) kernel**
associated with `k : X → X → ℝ` when `RKHS.kernel H x y = k x y • id ℝ V` for all `x, y : X`. -/
def IsScalarIdKernel (k : X → X → ℝ) : Prop :=
  ∀ x y : X, kernel H x y = k x y • ContinuousLinearMap.id ℝ V

/-- Characterization of `RKHS.IsScalarIdKernel`. -/
@[simp, grind =]
theorem isScalarIdKernel_iff (k : X → X → ℝ) :
    IsScalarIdKernel H k ↔ ∀ x y : X, kernel H x y = k x y • ContinuousLinearMap.id ℝ V :=
  Iff.rfl

variable {H}

/-- For a separable kernel on a nontrivial target `V`, the diagonal `k x x` is nonnegative. -/
theorem IsScalarIdKernel.diag_nonneg [Nontrivial V] {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (x : X) : 0 ≤ k x x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hinner : ⟪kernel H x x v, v⟫_ℝ = ‖kerFun H x v‖ ^ 2 := by
    rw [kernel_inner, real_inner_self_eq_norm_sq]
  rw [hk x x, smul_apply, id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith [sq_nonneg ‖kerFun H x v‖]

/-- For a separable kernel on a nontrivial target `V`, the scalar kernel `k` is symmetric. -/
theorem IsScalarIdKernel.symm [Nontrivial V] {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (x y : X) : k x y = k y x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 : ⟪kernel H x y v, v⟫_ℝ = ⟪kernel H y x v, v⟫_ℝ := by
    rw [kernel_inner, kernel_inner, real_inner_comm]
  rw [hk x y, hk y x] at h1
  simp only [smul_apply, id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
  exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)) h1

/-- Operator norm of the kernel feature map `kerFun H x` for a separable kernel on nontrivial `V`:
`‖kerFun H x‖ = √(k x x)`. -/
theorem IsScalarIdKernel.norm_kerFun [Nontrivial V] {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (x : X) : ‖kerFun H x‖ = Real.sqrt (k x x) := by
  rw [norm_kerFun_eq_sqrt_norm_kernel, hk x x, norm_smul, ContinuousLinearMap.norm_id,
    mul_one, Real.norm_eq_abs, abs_of_nonneg (hk.diag_nonneg x)]

/-- Operator-norm distance between kernel feature maps `kerFun H x` and `kerFun H y` for a
separable kernel on nontrivial `V`: `‖kerFun H x - kerFun H y‖ = √(k x x - 2 * k x y + k y y)`. -/
theorem IsScalarIdKernel.norm_kerFun_sub [Nontrivial V] {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (x y : X) :
    ‖kerFun H x - kerFun H y‖ = Real.sqrt (k x x - 2 * k x y + k y y) := by
  have hcomb : kernel H x x - kernel H y x - kernel H x y + kernel H y y =
      (k x x - 2 * k x y + k y y) • ContinuousLinearMap.id ℝ V := by
    rw [hk x x, hk y x, hk x y, hk y y, hk.symm y x]
    ext v
    simp only [add_apply, sub_apply, smul_apply, id_apply]
    module
  have hnn : 0 ≤ k x x - 2 * k x y + k y y := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hsq : 0 ≤ ‖kerFun H x v - kerFun H y v‖ ^ 2 := sq_nonneg _
    have hexp : ‖kerFun H x v - kerFun H y v‖ ^ 2 = (k x x - 2 * k x y + k y y) * ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        ← kernel_inner, ← kernel_inner, ← kernel_inner, ← kernel_inner,
        hk x x, hk y x, hk x y, hk y y, hk.symm y x]
      simp only [smul_apply, id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    nlinarith
  rw [norm_kerFun_sub_kerFun, hcomb, norm_smul, ContinuousLinearMap.norm_id, mul_one,
    Real.norm_eq_abs, abs_of_nonneg hnn]

/-- Pointwise evaluation bound for a separable kernel on nontrivial `V`:
`‖f x‖ ≤ √(k x x) * ‖f‖`. -/
theorem IsScalarIdKernel.norm_apply_le [Nontrivial V] {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (f : H) (x : X) :
    ‖f x‖ ≤ Real.sqrt (k x x) * ‖f‖ := by
  have h := RKHS.norm_apply_le f x
  rw [← norm_kerFun_eq_sqrt_norm_kernel, hk.norm_kerFun x, mul_comm] at h
  exact h

end ScalarIdKernel

/-! ### Polynomial inner-product scalar kernel -/

section PolyKernel

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The polynomial inner-product kernel `k(x, y) = (γ * ⟪x, y⟫_ℝ + c) ^ d` on a real inner-product
space `E`. -/
def polyKernel (γ c : ℝ) (d : ℕ) (x y : E) : ℝ :=
  (γ * ⟪x, y⟫_ℝ + c) ^ d

/-- Definitional formula for `RKHS.polyKernel`. -/
theorem polyKernel_def (γ c : ℝ) (d : ℕ) (x y : E) :
    polyKernel γ c d x y = (γ * ⟪x, y⟫_ℝ + c) ^ d := by rfl

/-- Evaluation formula for `RKHS.polyKernel`. -/
@[simp, grind =]
theorem polyKernel_apply (γ c : ℝ) (d : ℕ) (x y : E) :
    polyKernel γ c d x y = (γ * ⟪x, y⟫_ℝ + c) ^ d := by rfl

/-- For `0 ≤ γ` and `0 ≤ c`, the polynomial kernel `(γ * ⟪x, y⟫_ℝ + c) ^ d` is positive
semidefinite on any real inner-product space. -/
theorem posSemidef_polyKernel {γ c : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c) (d : ℕ) :
    Matrix.PosSemidef (polyKernel (E := E) γ c d) := by
  have hbase : Matrix.PosSemidef (fun x y : E ↦ γ * ⟪x, y⟫_ℝ + c) := by
    have h1 : Matrix.PosSemidef (fun x y : E ↦ γ * ⟪x, y⟫_ℝ) :=
      (TauCeti.posSemidef_of_inner_eq (Φ₀ := id) (fun _ _ ↦ rfl)).smul hγ
    exact h1.add (TauCeti.posSemidef_const_of_nonneg hc)
  exact hbase.hadamard_pow d

/-- Linear-isometry invariance of `RKHS.polyKernel`: for any `U : E →ₗᵢ[ℝ] E`,
`polyKernel γ c d (U x) (U y) = polyKernel γ c d x y`. -/
theorem polyKernel_linearIsometry (γ c : ℝ) (d : ℕ) (U : E →ₗᵢ[ℝ] E) (x y : E) :
    polyKernel γ c d (U x) (U y) = polyKernel γ c d x y := by
  simp [U.inner_map_map]

/-- Uniform diagonal bound for `RKHS.polyKernel` on any bounded set `s ⊆ E`: there exists
`κ ≥ 0` such that `polyKernel γ c d x x ≤ κ ^ 2` for all `x ∈ s`. -/
theorem exists_polyKernel_diag_le_on_bounded {γ c : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c) (d : ℕ)
    {s : Set E} (hs : Bornology.IsBounded s) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ x ∈ s, polyKernel γ c d x x ≤ κ ^ 2 := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : E)
  let R' := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  let M : ℝ := (γ * R' ^ 2 + c) ^ d
  have hM : 0 ≤ M := by positivity
  refine ⟨Real.sqrt M, Real.sqrt_nonneg M, fun x hx ↦ ?_⟩
  rw [Real.sq_sqrt hM, polyKernel_def, real_inner_self_eq_norm_sq]
  have hxR : ‖x‖ ≤ R' := by
    have hmem := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  have hsq : ‖x‖ ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hxR 2
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) d

private lemma abs_pow_sub_pow_le {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (d : ℕ) :
    |a ^ d - b ^ d| ≤ (d : ℝ) * M ^ (d - 1) * |a - b| := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  induction d with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hsplit : a ^ (m + 2) - b ^ (m + 2) =
          a * (a ^ (m + 1) - b ^ (m + 1)) + (a - b) * b ^ (m + 1) := by ring
      rw [hsplit]
      have h1 : |a * (a ^ (m + 1) - b ^ (m + 1))| ≤
          M * ((m + 1 : ℝ) * M ^ m * |a - b|) := by
        rw [abs_mul]
        exact mul_le_mul ha (by simpa using ih) (abs_nonneg _) hM
      have h2 : |(a - b) * b ^ (m + 1)| ≤ |a - b| * M ^ (m + 1) := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg b) hb _) (abs_nonneg _)
      calc |a * (a ^ (m + 1) - b ^ (m + 1)) + (a - b) * b ^ (m + 1)|
          ≤ |a * (a ^ (m + 1) - b ^ (m + 1))| + |(a - b) * b ^ (m + 1)| := abs_add_le _ _
        _ ≤ M * ((m + 1 : ℝ) * M ^ m * |a - b|) + |a - b| * M ^ (m + 1) := add_le_add h1 h2
        _ = ((m + 2 : ℕ) : ℝ) * M ^ (m + 2 - 1) * |a - b| := by push_cast; ring

private lemma polyKernel_two_point_nonneg {γ c : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c) (k : ℕ)
    (x y : E) :
    0 ≤ polyKernel γ c k x x - 2 * polyKernel γ c k x y + polyKernel γ c k y y := by
  have hpsd := posSemidef_polyKernel (E := E) hγ hc k
  have hfin := hpsd.submatrix (fun i : Fin 2 ↦ if i = 0 then x else y)
  have hquad := hfin.dotProduct_mulVec_nonneg (![1, -1] : Fin 2 → ℝ)
  have hsym : polyKernel γ c k y x = polyKernel γ c k x y := by simp [real_inner_comm]
  have h00 : Matrix.submatrix (polyKernel γ c k) (fun i : Fin 2 ↦ if i = 0 then x else y)
      (fun i : Fin 2 ↦ if i = 0 then x else y) 0 0 = polyKernel γ c k x x := rfl
  have h01 : Matrix.submatrix (polyKernel γ c k) (fun i : Fin 2 ↦ if i = 0 then x else y)
      (fun i : Fin 2 ↦ if i = 0 then x else y) 0 1 = polyKernel γ c k x y := rfl
  have h10 : Matrix.submatrix (polyKernel γ c k) (fun i : Fin 2 ↦ if i = 0 then x else y)
      (fun i : Fin 2 ↦ if i = 0 then x else y) 1 0 = polyKernel γ c k y x := rfl
  have h11 : Matrix.submatrix (polyKernel γ c k) (fun i : Fin 2 ↦ if i = 0 then x else y)
      (fun i : Fin 2 ↦ if i = 0 then x else y) 1 1 = polyKernel γ c k y y := rfl
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, h00, h01, h10, h11, hsym] at hquad
  linarith

/-- Uniform Lipschitz bound on the induced feature-map metric of `RKHS.polyKernel` over any
bounded set `s ⊆ E`: there exists `L ≥ 0` such that
`√(k(x, x) - 2 k(x, y) + k(y, y)) ≤ L * ‖x - y‖` for all `x, y ∈ s`. -/
theorem exists_polyKernel_feature_lipschitz_on_bounded {γ c : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (d : ℕ) {s : Set E} (hs : Bornology.IsBounded s) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ s, ∀ y ∈ s,
      Real.sqrt (polyKernel γ c d x x - 2 * polyKernel γ c d x y + polyKernel γ c d y y) ≤
        L * ‖x - y‖ := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : E)
  let R' := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  have hind : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E, ‖x‖ ≤ R' → ‖y‖ ≤ R' →
      polyKernel γ c n x x - 2 * polyKernel γ c n x y + polyKernel γ c n y y ≤
        C * ‖x - y‖ ^ 2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, le_rfl, fun x y _ _ ↦ ?_⟩
      simp only [polyKernel_apply, pow_zero, zero_mul]
      norm_num
    | succ k ih =>
      obtain ⟨Ck, hCk, hboundk⟩ := ih
      let M : ℝ := γ * R' ^ 2 + c
      have hM : 0 ≤ M := by positivity
      let C_next : ℝ := M * Ck + M ^ k * γ + 2 * ((k : ℝ) * M ^ (k - 1) * (γ * R') ^ 2)
      refine ⟨C_next, by positivity, fun x y hx hy ↦ ?_⟩
      let axx := γ * ⟪x, x⟫_ℝ + c
      let axy := γ * ⟪x, y⟫_ℝ + c
      let ayy := γ * ⟪y, y⟫_ℝ + c
      let bxx := axx ^ k
      let bxy := axy ^ k
      let byy := ayy ^ k
      have hid : polyKernel γ c (k + 1) x x - 2 * polyKernel γ c (k + 1) x y +
          polyKernel γ c (k + 1) y y =
          axy * (bxx - 2 * bxy + byy) + bxy * (axx - 2 * axy + ayy) +
            (axx - axy) * (bxx - bxy) + (ayy - axy) * (byy - bxy) := by
        simp only [polyKernel_apply, pow_succ', axx, axy, ayy, bxx, bxy, byy]
        ring
      have haxx_abs : |axx| ≤ M := by
        have h1 : 0 ≤ γ * ⟪x, x⟫_ℝ + c := by rw [real_inner_self_eq_norm_sq]; positivity
        rw [show |axx| = γ * ⟪x, x⟫_ℝ + c from abs_of_nonneg h1, real_inner_self_eq_norm_sq]
        nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx 2]
      have hayy_abs : |ayy| ≤ M := by
        have h1 : 0 ≤ γ * ⟪y, y⟫_ℝ + c := by rw [real_inner_self_eq_norm_sq]; positivity
        rw [show |ayy| = γ * ⟪y, y⟫_ℝ + c from abs_of_nonneg h1, real_inner_self_eq_norm_sq]
        nlinarith [pow_le_pow_left₀ (norm_nonneg y) hy 2]
      have haxy_abs : |axy| ≤ M := by
        have hcs : |⟪x, y⟫_ℝ| ≤ R' ^ 2 := by
          calc |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
            _ ≤ R' * R' := mul_le_mul hx hy (norm_nonneg y) hR'
            _ = R' ^ 2 := (sq R').symm
        calc |γ * ⟪x, y⟫_ℝ + c| ≤ |γ * ⟪x, y⟫_ℝ| + |c| := abs_add_le _ _
          _ = γ * |⟪x, y⟫_ℝ| + c := by rw [abs_mul, abs_of_nonneg hγ, abs_of_nonneg hc]
          _ ≤ γ * R' ^ 2 + c := by nlinarith
      have hbxy_le : bxy ≤ M ^ k :=
        le_of_abs_le (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg axy) haxy_abs k)
      have ha_quad : axx - 2 * axy + ayy = γ * ‖x - y‖ ^ 2 := by
        have hsub : ‖x - y‖ ^ 2 = ⟪x, x⟫_ℝ - 2 * ⟪x, y⟫_ℝ + ⟪y, y⟫_ℝ := by
          rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        simp only [axx, axy, ayy, hsub]; ring
      have hb_nn : 0 ≤ bxx - 2 * bxy + byy := polyKernel_two_point_nonneg hγ hc k x y
      have hterm1 : axy * (bxx - 2 * bxy + byy) ≤ M * (Ck * ‖x - y‖ ^ 2) :=
        (mul_le_mul_of_nonneg_right (le_of_abs_le haxy_abs) hb_nn).trans
          (mul_le_mul_of_nonneg_left (hboundk x y hx hy) hM)
      have hterm2 : bxy * (axx - 2 * axy + ayy) ≤ M ^ k * (γ * ‖x - y‖ ^ 2) := by
        rw [ha_quad]; exact mul_le_mul_of_nonneg_right hbxy_le (by positivity)
      have hdx : |axx - axy| ≤ γ * R' * ‖x - y‖ := by
        have hsub : axx - axy = γ * ⟪x, x - y⟫_ℝ := by
          simp only [axx, axy, inner_sub_right]; ring
        rw [hsub, abs_mul, abs_of_nonneg hγ]
        calc γ * |⟪x, x - y⟫_ℝ| ≤ γ * (‖x‖ * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x (x - y)) hγ
          _ ≤ γ * (R' * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) hγ
          _ = γ * R' * ‖x - y‖ := by ring
      have hdy : |ayy - axy| ≤ γ * R' * ‖x - y‖ := by
        have hsub : ayy - axy = γ * ⟪y, y - x⟫_ℝ := by
          simp only [ayy, axy, inner_sub_right, real_inner_comm x y]; ring
        rw [hsub, abs_mul, abs_of_nonneg hγ]
        calc γ * |⟪y, y - x⟫_ℝ| ≤ γ * (‖y‖ * ‖y - x‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y (y - x)) hγ
          _ = γ * (‖y‖ * ‖x - y‖) := by rw [norm_sub_rev]
          _ ≤ γ * (R' * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (norm_nonneg _)) hγ
          _ = γ * R' * ‖x - y‖ := by ring
      have hcross : ∀ {u v : ℝ}, |u| ≤ M → |v| ≤ M → |u - v| ≤ γ * R' * ‖x - y‖ →
          (u - v) * (u ^ k - v ^ k) ≤ (k : ℝ) * M ^ (k - 1) * (γ * R') ^ 2 * ‖x - y‖ ^ 2 :=
        fun {u v} hu hv huv ↦ by
          have h1 : |(u - v) * (u ^ k - v ^ k)| ≤
              |u - v| * ((k : ℝ) * M ^ (k - 1) * |u - v|) := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le hu hv k) (abs_nonneg _)
          have h2 : |u - v| ^ 2 ≤ (γ * R' * ‖x - y‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) huv 2
          calc (u - v) * (u ^ k - v ^ k) ≤ |(u - v) * (u ^ k - v ^ k)| := le_abs_self _
            _ ≤ (k : ℝ) * M ^ (k - 1) * |u - v| ^ 2 := by nlinarith
            _ ≤ (k : ℝ) * M ^ (k - 1) * (γ * R' * ‖x - y‖) ^ 2 :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = (k : ℝ) * M ^ (k - 1) * (γ * R') ^ 2 * ‖x - y‖ ^ 2 := by ring
      have hterm3 := hcross haxx_abs haxy_abs hdx
      have hterm4 := hcross hayy_abs haxy_abs hdy
      rw [hid]
      linarith
  obtain ⟨C, hC, hbound⟩ := hind d
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun x hx y hy ↦ ?_⟩
  have hxR : ‖x‖ ≤ R' := by
    have hmem := hR hx; rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  have hyR : ‖y‖ ≤ R' := by
    have hmem := hR hy; rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  calc Real.sqrt (polyKernel γ c d x x - 2 * polyKernel γ c d x y + polyKernel γ c d y y)
      ≤ Real.sqrt (C * ‖x - y‖ ^ 2) := Real.sqrt_le_sqrt (hbound x y hxR hyR)
    _ = Real.sqrt C * ‖x - y‖ := by rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)]

/-- For any separable RKHS with polynomial kernel `polyKernel γ c d` (`0 ≤ γ`, `0 ≤ c`) on a
nontrivial target `V`, the feature map `kerFun H` is Lipschitz on every bounded set `s ⊆ E`. -/
theorem exists_kerFun_lipschitz_polyKernel {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E V]
    {γ c : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c) (d : ℕ)
    (hk : IsScalarIdKernel H (polyKernel γ c d)) {s : Set E} (hs : Bornology.IsBounded s) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ s, ∀ y ∈ s, ‖kerFun H x - kerFun H y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL, hbound⟩ := exists_polyKernel_feature_lipschitz_on_bounded hγ hc d hs
  refine ⟨L, hL, fun x hx y hy ↦ ?_⟩
  rw [hk.norm_kerFun_sub x y]
  exact hbound x hx y hy

end PolyKernel

/-! ### Isometric input-involution pullback -/

section Involution

variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X V]

/-- Given an involution `J : X → X` preserving the reproducing kernel
`kernel H (J x) (J y) = kernel H x y`, `RKHS.involutionEquiv` is the bundled isometric linear
automorphism `H ≃ₗᵢ[ℝ] H` acting on functions by precomposition `(U f) x = f (J x)`. -/
def involutionEquiv {J : X → X} (hJ : Function.Involutive J)
    (hK : ∀ x y : X, kernel H (J x) (J y) = kernel H x y) : H ≃ₗᵢ[ℝ] H :=
  let hker : kernel (PullbackSpace H J) = kernel H := by
    ext x y; rw [kernel_pullbackSpace, hK x y]
  have hbot : pullbackKer H J = ⊥ := by
    ext f
    simp only [mem_pullbackKer_iff, Submodule.mem_bot]
    refine ⟨fun hf ↦ RKHS.ext fun x ↦ ?_, fun hf x ↦ by simp [hf]⟩
    simpa [hJ x] using hf (J x)
  let qEquiv : H ≃ₗᵢ[ℝ] PullbackSpace H J :=
    { toLinearEquiv := Submodule.quotEquivOfEqBot (pullbackKer H J) hbot |>.symm
      norm_map' := fun f ↦ by
        change ‖(Submodule.Quotient.mk f : PullbackSpace H J)‖ = ‖f‖
        rw [norm_mk_pullbackSpace_eq_norm_starProjection]
        have hfmem : f ∈ (pullbackKer H J)ᗮ := by
          rw [hbot, Submodule.bot_orthogonal_eq_top]
          exact Submodule.mem_top
        rw [Submodule.starProjection_eq_self_iff.mpr hfmem] }
  qEquiv.trans (equiv hker)

variable {H}

/-- Evaluating `involutionEquiv H hJ hK f` at `x` gives `f (J x)`. -/
@[simp, grind =]
theorem involutionEquiv_apply {J : X → X} (hJ : Function.Involutive J)
    (hK : ∀ x y : X, kernel H (J x) (J y) = kernel H x y) (f : H) (x : X) :
    involutionEquiv H hJ hK f x = f (J x) := by
  change (equiv (H := PullbackSpace H J) (H' := H) _
    (Submodule.Quotient.mk f : PullbackSpace H J)) x = f (J x)
  rw [coe_equiv, pullbackSpace_mk_apply]

/-- The inverse of `involutionEquiv H hJ hK` also acts by precomposition with `J`. -/
@[simp, grind =]
theorem involutionEquiv_symm_apply {J : X → X} (hJ : Function.Involutive J)
    (hK : ∀ x y : X, kernel H (J x) (J y) = kernel H x y) (f : H) (x : X) :
    (involutionEquiv H hJ hK).symm f x = f (J x) := by
  have h := involutionEquiv_apply hJ hK ((involutionEquiv H hJ hK).symm f) (J x)
  rw [(involutionEquiv H hJ hK).apply_symm_apply, hJ x] at h
  exact h.symm

/-- `involutionEquiv H hJ hK` is an involution on `H`. -/
@[simp, grind =]
theorem involutionEquiv_involutive {J : X → X} (hJ : Function.Involutive J)
    (hK : ∀ x y : X, kernel H (J x) (J y) = kernel H x y) :
    Function.Involutive (involutionEquiv H hJ hK) := fun f ↦
  RKHS.ext fun x ↦ by rw [involutionEquiv_apply, involutionEquiv_apply, hJ x]

/-- Kernel feature transport under `involutionEquiv`:
`involutionEquiv H hJ hK (kerFun H x v) = kerFun H (J x) v`. -/
@[simp, grind =]
theorem involutionEquiv_kerFun {J : X → X} (hJ : Function.Involutive J)
    (hK : ∀ x y : X, kernel H (J x) (J y) = kernel H x y) (x : X) (v : V) :
    involutionEquiv H hJ hK (kerFun H x v) = kerFun H (J x) v := by
  refine RKHS.ext fun y ↦ ?_
  rw [involutionEquiv_apply, kerFun_apply, kerFun_apply]
  have h := hK y (J x)
  rw [hJ x] at h
  rw [h]

end Involution

/-! ### Empirical Hilbert-valued Kernel Ridge Regression -/

section EmpiricalKRRBasic

variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X V]

/-- Scaled empirical evaluation operator
`S_x : H →L[ℝ] PiLp 2 (fun _ : Fin n ↦ V)` sending `f` to `i ↦ (√n)⁻¹ • f (x i)`,
so that `‖S_x f‖ ^ 2 = n⁻¹ * ∑ i, ‖f (x i)‖ ^ 2`. -/
def sampleEvalOp {n : ℕ} (x : Fin n → X) : H →L[ℝ] PiLp 2 (fun _ : Fin n ↦ V) :=
  (Real.sqrt (n : ℝ))⁻¹ •
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin n ↦ eval H (x i)))

/-- Unfolding formula for `RKHS.sampleEvalOp`. -/
theorem sampleEvalOp_def {n : ℕ} (x : Fin n → X) :
    sampleEvalOp H x =
      (Real.sqrt (n : ℝ))⁻¹ •
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin n ↦ eval H (x i))) := by rfl

variable {H} in
/-- Coordinate evaluation of `RKHS.sampleEvalOp`. -/
@[simp, grind =]
theorem sampleEvalOp_apply {n : ℕ} (x : Fin n → X) (f : H) (i : Fin n) :
    sampleEvalOp H x f i = (Real.sqrt (n : ℝ))⁻¹ • f (x i) := by
  simp [sampleEvalOp_def]

/-- Squared norm of `sampleEvalOp H x f` equals the empirical mean squared norm
`(n : ℝ)⁻¹ * ∑ i, ‖f (x i)‖ ^ 2`. -/
theorem norm_sampleEvalOp_sq {n : ℕ} (x : Fin n → X) (f : H) :
    ‖sampleEvalOp H x f‖ ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖f (x i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [sampleEvalOp_apply, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    ← Finset.mul_sum]

/-- Empirical Hilbert-valued Kernel Ridge Regression objective:
`J_{x,y,λ}(f) = n⁻¹ * ∑ i, ‖f (x i) - y i‖ ^ 2 + lam * ‖f‖ ^ 2`. -/
def krrObjective {n : ℕ} (x : Fin n → X) (y : Fin n → V) (lam : ℝ) (f : H) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖f (x i) - y i‖ ^ 2) + lam * ‖f‖ ^ 2

/-- Unfolding formula for `RKHS.krrObjective`. -/
theorem krrObjective_def {n : ℕ} (x : Fin n → X) (y : Fin n → V) (lam : ℝ) (f : H) :
    krrObjective H x y lam f =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖f (x i) - y i‖ ^ 2) + lam * ‖f‖ ^ 2 := by rfl

/-- `krrObjective H x y lam f` equals the Tikhonov functional of `sampleEvalOp H x` at the
`n⁻¹/²`-scaled target tuple with zero prior and regularization parameter `lam`. -/
theorem krrObjective_eq_tikhonovFunctional {n : ℕ} (x : Fin n → X) (y : Fin n → V)
    (lam : ℝ) (f : H) :
    krrObjective H x y lam f =
      (sampleEvalOp H x).tikhonovFunctional
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm
          (fun i : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹ • y i))
        0 lam f := by
  rw [krrObjective_def, tikhonovFunctional_def, sub_zero, PiLp.norm_sq_eq_of_L2]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub :
      (sampleEvalOp H x f -
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm
          (fun j : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹ • y j)) i =
        (Real.sqrt (n : ℝ))⁻¹ • (f (x i) - y i) := by
    simp [sampleEvalOp_apply, smul_sub]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

end EmpiricalKRRBasic

section EmpiricalKRR

variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X V]

/-- Empirical covariance operator
`T_x = n⁻¹ • ∑ i, (kerFun H (x i)).comp (eval H (x i)) : H →L[ℝ] H`. -/
def empiricalCovOp {n : ℕ} (x : Fin n → X) : H →L[ℝ] H :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, (kerFun H (x i)).comp (eval H (x i))

/-- Unfolding formula for `RKHS.empiricalCovOp`. -/
theorem empiricalCovOp_def {n : ℕ} (x : Fin n → X) :
    empiricalCovOp H x = ((n : ℝ)⁻¹) • ∑ i : Fin n, (kerFun H (x i)).comp (eval H (x i)) := by rfl

variable {H} in
/-- Action of `RKHS.empiricalCovOp` on `f : H`. -/
@[simp, grind =]
theorem empiricalCovOp_apply {n : ℕ} (x : Fin n → X) (f : H) :
    empiricalCovOp H x f = (n : ℝ)⁻¹ • ∑ i : Fin n, kerFun H (x i) (f (x i)) := by
  simp [empiricalCovOp_def]

/-- Empirical right-hand side vector `b_{x,y} = n⁻¹ • ∑ i, kerFun H (x i) (y i) : H`. -/
def empiricalRHS {n : ℕ} (x : Fin n → X) (y : Fin n → V) : H :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, kerFun H (x i) (y i)

/-- Unfolding formula for `RKHS.empiricalRHS`. -/
theorem empiricalRHS_def {n : ℕ} (x : Fin n → X) (y : Fin n → V) :
    empiricalRHS H x y = ((n : ℝ)⁻¹) • ∑ i : Fin n, kerFun H (x i) (y i) := by rfl

/-- Adjoint of `sampleEvalOp H x`: for any tuple `z : PiLp 2 (fun _ : Fin n ↦ V)`,
`(sampleEvalOp H x).adjoint z = (√n)⁻¹ • ∑ i, kerFun H (x i) (z i)`. -/
theorem adjoint_sampleEvalOp_apply {n : ℕ} (x : Fin n → X)
    (z : PiLp 2 (fun _ : Fin n ↦ V)) :
    (sampleEvalOp H x).adjoint z = (Real.sqrt (n : ℝ))⁻¹ • ∑ i : Fin n, kerFun H (x i) (z i) := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [adjoint_inner_left, PiLp.inner_apply, real_inner_smul_left, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sampleEvalOp_apply, real_inner_smul_right, kerFun_inner]

/-- `empiricalCovOp H x` equals `(sampleEvalOp H x).adjoint.comp (sampleEvalOp H x)`. -/
theorem empiricalCovOp_eq_adjoint_comp_sampleEvalOp {n : ℕ} (x : Fin n → X) :
    empiricalCovOp H x = (sampleEvalOp H x).adjoint.comp (sampleEvalOp H x) := by
  ext f
  rw [empiricalCovOp_apply, comp_apply, adjoint_sampleEvalOp_apply]
  simp only [sampleEvalOp_apply, map_smul, ← Finset.smul_sum, smul_smul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- `empiricalCovOp H x` is a positive operator on `H`. -/
theorem isPositive_empiricalCovOp {n : ℕ} (x : Fin n → X) :
    (empiricalCovOp H x).IsPositive := by
  rw [empiricalCovOp_eq_adjoint_comp_sampleEvalOp]
  exact isPositive_adjoint_comp_self (sampleEvalOp H x)

/-- `empiricalCovOp H x` is self-adjoint on `H`. -/
theorem isSelfAdjoint_empiricalCovOp {n : ℕ} (x : Fin n → X) :
    IsSelfAdjoint (empiricalCovOp H x) :=
  (isPositive_empiricalCovOp H x).isSelfAdjoint

/-- Quadratic form of `empiricalCovOp H x` is nonnegative:
`0 ≤ ⟪empiricalCovOp H x f, f⟫_ℝ`. -/
theorem inner_empiricalCovOp_nonneg {n : ℕ} (x : Fin n → X) (f : H) :
    0 ≤ ⟪empiricalCovOp H x f, f⟫_ℝ := by
  simpa using (isPositive_empiricalCovOp H x).re_inner_nonneg_left f

private lemma adjoint_sampleEvalOp_scaledTarget {n : ℕ} (x : Fin n → X) (y : Fin n → V) :
    (sampleEvalOp H x).adjoint
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm
          (fun i : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹ • y i)) =
      empiricalRHS H x y := by
  rw [adjoint_sampleEvalOp_apply, empiricalRHS_def]
  simp only [PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, map_smul, ← Finset.smul_sum,
    smul_smul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Empirical Hilbert-valued KRR estimator `f̂_{x,y,λ} : H`, defined via
`ContinuousLinearMap.tikhonovMinimizer`. -/
def krrEstimator {n : ℕ} (x : Fin n → X) (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam) : H :=
  (sampleEvalOp H x).tikhonovMinimizer hlam
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm
      (fun i : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹ • y i))
    0

omit [CompleteSpace V] in
/-- Unfolding formula for `RKHS.krrEstimator`. -/
theorem krrEstimator_def {n : ℕ} (x : Fin n → X) (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam) :
    krrEstimator H x y hlam =
      (sampleEvalOp H x).tikhonovMinimizer hlam
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm
          (fun i : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹ • y i))
        0 := by rfl

/-- Boundedly invertible empirical resolvent `(empiricalCovOp H x + lam • 1) : H ≃L[ℝ] H`. -/
def empiricalResolvent {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) : H ≃L[ℝ] H :=
  posAddSmulEquiv (empiricalCovOp H x) (isPositive_empiricalCovOp H x) hlam

/-- Forward evaluation of `RKHS.empiricalResolvent`. -/
@[simp, grind =]
theorem empiricalResolvent_apply {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) (f : H) :
    empiricalResolvent H x hlam f = empiricalCovOp H x f + lam • f := by rfl

/-- Resolvent operator norm bound: `‖(empiricalResolvent H x hlam).symm‖ ≤ lam⁻¹`. -/
theorem opNorm_empiricalResolvent_symm_le {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    ‖(empiricalResolvent H x hlam).symm.toContinuousLinearMap‖ ≤ lam⁻¹ :=
  opNorm_posAddSmulEquiv_symm_le (empiricalCovOp H x) (isPositive_empiricalCovOp H x) hlam

omit [CompleteSpace V] in
/-- Global `IsLeast` optimality of `krrEstimator H x y hlam` for `krrObjective H x y lam`. -/
theorem isLeast_krrObjective {n : ℕ} (x : Fin n → X) (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (krrObjective H x y lam))
      (krrObjective H x y lam (krrEstimator H x y hlam)) := by
  let yS := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm
    (fun i : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹ • y i)
  have hfun : krrObjective H x y lam = (sampleEvalOp H x).tikhonovFunctional yS 0 lam :=
    funext fun f ↦ krrObjective_eq_tikhonovFunctional H x y lam f
  rw [hfun, krrEstimator_def]
  exact (sampleEvalOp H x).isLeast_tikhonovFunctional hlam yS 0

omit [CompleteSpace V] in
/-- Strict global optimality of `krrEstimator`: any `f ≠ krrEstimator H x y hlam` strictly
increases `krrObjective H x y lam`. -/
theorem krrObjective_lt_of_ne_krrEstimator {n : ℕ} (x : Fin n → X) (y : Fin n → V) {lam : ℝ}
    (hlam : 0 < lam) {f : H} (hf : f ≠ krrEstimator H x y hlam) :
    krrObjective H x y lam (krrEstimator H x y hlam) < krrObjective H x y lam f := by
  rw [krrObjective_eq_tikhonovFunctional, krrObjective_eq_tikhonovFunctional]
  exact (sampleEvalOp H x).tikhonovFunctional_lt_of_ne_tikhonovMinimizer hlam _ 0 hf

omit [CompleteSpace V] in
/-- Uniqueness of global minimizers of `krrObjective H x y lam`. -/
theorem eq_krrEstimator_of_isMinOn {n : ℕ} (x : Fin n → X) (y : Fin n → V) {lam : ℝ}
    (hlam : 0 < lam) {f : H} (hmin : IsMinOn (krrObjective H x y lam) Set.univ f) :
    f = krrEstimator H x y hlam := by
  by_contra hne
  exact (krrObjective_lt_of_ne_krrEstimator H x y hlam hne).not_ge (hmin (Set.mem_univ _))

/-- Normal equation for the KRR estimator:
`empiricalCovOp H x f̂ + lam • f̂ = empiricalRHS H x y`. -/
theorem krrEstimator_normal_eq {n : ℕ} (x : Fin n → X) (y : Fin n → V) {lam : ℝ}
    (hlam : 0 < lam) :
    empiricalCovOp H x (krrEstimator H x y hlam) + lam • krrEstimator H x y hlam =
      empiricalRHS H x y := by
  let yS := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm
    (fun i : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹ • y i)
  have h := (sampleEvalOp H x).tikhonovMinimizer_normal_eq hlam yS 0
  rw [smul_zero, add_zero, adjoint_sampleEvalOp_scaledTarget] at h
  rw [empiricalCovOp_eq_adjoint_comp_sampleEvalOp, comp_apply, krrEstimator_def]
  exact h

/-- Converse of the KRR normal equation: any `f : H` solving
`empiricalCovOp H x f + lam • f = empiricalRHS H x y` equals `krrEstimator H x y hlam`. -/
theorem eq_krrEstimator_of_normal_eq {n : ℕ} (x : Fin n → X) (y : Fin n → V) {lam : ℝ}
    (hlam : 0 < lam) {f : H}
    (hnorm : empiricalCovOp H x f + lam • f = empiricalRHS H x y) :
    f = krrEstimator H x y hlam := by
  rw [krrEstimator_def]
  refine (sampleEvalOp H x).eq_tikhonovMinimizer_of_normal_eq hlam ?_
  rw [smul_zero, add_zero, adjoint_sampleEvalOp_scaledTarget]
  rwa [empiricalCovOp_eq_adjoint_comp_sampleEvalOp, comp_apply] at hnorm

/-- Resolvent representation of the KRR estimator:
`krrEstimator H x y hlam = (empiricalResolvent H x hlam).symm (empiricalRHS H x y)`. -/
theorem krrEstimator_eq_empiricalResolvent_symm {n : ℕ} (x : Fin n → X) (y : Fin n → V)
    {lam : ℝ} (hlam : 0 < lam) :
    krrEstimator H x y hlam = (empiricalResolvent H x hlam).symm (empiricalRHS H x y) := by
  apply (empiricalResolvent H x hlam).injective
  rw [empiricalResolvent_apply, (empiricalResolvent H x hlam).apply_symm_apply]
  exact krrEstimator_normal_eq H x y hlam

/-- **Input-involution equivariance of KRR**: if `J : X → X` is an involution preserving the
reproducing kernel of `H`, then applying `involutionEquiv H hJ hK` to `krrEstimator H x y hlam`
equals `krrEstimator H (J ∘ x) y hlam`. -/
theorem involutionEquiv_krrEstimator {n : ℕ} {J : X → X} (hJ : Function.Involutive J)
    (hK : ∀ a b : X, kernel H (J a) (J b) = kernel H a b)
    (x : Fin n → X) (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam) :
    involutionEquiv H hJ hK (krrEstimator H x y hlam) = krrEstimator H (J ∘ x) y hlam := by
  refine eq_krrEstimator_of_normal_eq H (J ∘ x) y hlam ?_
  have hnorm := congrArg (involutionEquiv H hJ hK) (krrEstimator_normal_eq H x y hlam)
  simp only [map_add, map_smul, empiricalCovOp_apply, empiricalRHS_def, map_sum,
    involutionEquiv_kerFun] at hnorm
  rw [empiricalCovOp_apply, empiricalRHS_def]
  set f := krrEstimator H x y hlam
  have hcov :
      ∑ i : Fin n, kerFun H ((J ∘ x) i) (involutionEquiv H hJ hK f ((J ∘ x) i)) =
        ∑ i : Fin n, kerFun H (J (x i)) (f (x i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [Function.comp_apply, involutionEquiv_apply, hJ (x i)]
  rw [hcov]
  exact hnorm

private lemma krrEstimator_rep_formula {n : ℕ} (x : Fin n → X) (y : Fin n → V) {lam : ℝ}
    (hlam : 0 < lam) :
    krrEstimator H x y hlam =
      ∑ j : Fin n, kerFun H (x j) (((n : ℝ) * lam)⁻¹ • (y j - krrEstimator H x y hlam (x j))) := by
  have hnorm := krrEstimator_normal_eq H x y hlam
  rw [empiricalCovOp_apply, empiricalRHS_def] at hnorm
  have hlam_eq : lam • krrEstimator H x y hlam =
      (n : ℝ)⁻¹ • ∑ j : Fin n, kerFun H (x j) (y j - krrEstimator H x y hlam (x j)) := by
    have : lam • krrEstimator H x y hlam =
        (n : ℝ)⁻¹ • ∑ j : Fin n, kerFun H (x j) (y j) -
          (n : ℝ)⁻¹ • ∑ j : Fin n, kerFun H (x j) (krrEstimator H x y hlam (x j)) :=
      eq_sub_of_add_eq' hnorm
    rw [this, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (map_sub (kerFun H (x j)) _ _).symm
  calc krrEstimator H x y hlam
      = lam⁻¹ • (lam • krrEstimator H x y hlam) := (inv_smul_smul₀ hlam.ne' _).symm
    _ = lam⁻¹ • ((n : ℝ)⁻¹ • ∑ j : Fin n,
          kerFun H (x j) (y j - krrEstimator H x y hlam (x j))) := by rw [hlam_eq]
    _ = ∑ j : Fin n, kerFun H (x j)
          (((n : ℝ) * lam)⁻¹ • (y j - krrEstimator H x y hlam (x j))) := by
        rw [smul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← map_smul, mul_comm lam⁻¹ (n : ℝ)⁻¹, ← mul_inv]

private lemma sum_kerFun_apply_of_isScalarIdKernel {n : ℕ} {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (x : Fin n → X) (v : Fin n → V) (z : X) :
    (∑ i : Fin n, kerFun H (x i) (v i)) z = ∑ i : Fin n, k z (x i) • v i := by
  rw [← eval_apply (H := H) z, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_apply, kerFun_apply, hk z (x i), smul_apply, id_apply]

/-- **Target linear-isometry equivariance for separable kernels**: when `IsScalarIdKernel H k`
and `Q : V ≃ₗᵢ[ℝ] V`, transforming the targets `y ↦ Q ∘ y` transforms the KRR estimator pointwise
by `Q`: `(krrEstimator H x (Q ∘ y) hlam) z = Q ((krrEstimator H x y hlam) z)`. -/
theorem krrEstimator_target_linearIsometryEquiv {n : ℕ} {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (Q : V ≃ₗᵢ[ℝ] V) (x : Fin n → X) (y : Fin n → V)
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ z : X, krrEstimator H x (Q ∘ y) hlam z = Q (krrEstimator H x y hlam z) := by
  set f := krrEstimator H x y hlam
  let α : Fin n → V := fun i ↦ ((n : ℝ) * lam)⁻¹ • (y i - f (x i))
  have hf_rep : f = ∑ i : Fin n, kerFun H (x i) (α i) := krrEstimator_rep_formula H x y hlam
  let g : H := ∑ i : Fin n, kerFun H (x i) (Q (α i))
  have hg_eval (z : X) : g z = Q (f z) := by
    rw [show g z = ∑ i : Fin n, k z (x i) • Q (α i) from
        sum_kerFun_apply_of_isScalarIdKernel H hk x (fun i ↦ Q (α i)) z,
      show f z = ∑ i : Fin n, k z (x i) • α i from by
        rw [hf_rep]; exact sum_kerFun_apply_of_isScalarIdKernel H hk x α z,
      map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul Q _ _).symm
  have hg_norm : empiricalCovOp H x g + lam • g = empiricalRHS H x (Q ∘ y) := by
    have hnorm := krrEstimator_normal_eq H x y hlam
    refine RKHS.ext fun z ↦ ?_
    have hfz := congrArg (fun h : H ↦ h z) hnorm
    simp only [coe_add, Pi.add_apply, coe_smul, Pi.smul_apply, empiricalCovOp_apply,
      empiricalRHS_def, sum_kerFun_apply_of_isScalarIdKernel H hk] at hfz ⊢
    have hQ := congrArg Q hfz
    simp only [map_add, map_smul, map_sum, Function.comp_apply] at hQ ⊢
    simpa [hg_eval] using hQ
  have hg_eq : g = krrEstimator H x (Q ∘ y) hlam :=
    eq_krrEstimator_of_normal_eq H x (Q ∘ y) hlam hg_norm
  intro z
  rw [← hg_eq, hg_eval z]

/-- **Shared scalar Gram-matrix representer system for separable kernels**: when
`IsScalarIdKernel H k`, the KRR estimator admits coefficients `α : Fin n → V` such that
`krrEstimator H x y hlam = ∑ j, kerFun H (x j) (α j)` and for every `i : Fin n`,
`(n : ℝ)⁻¹ • ∑ j, k (x i) (x j) • α j + lam • α i = (n : ℝ)⁻¹ • y i`. -/
theorem krrEstimator_scalarId_gram_representer {n : ℕ} {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (x : Fin n → X) (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam) :
    ∃ α : Fin n → V,
      krrEstimator H x y hlam = ∑ j : Fin n, kerFun H (x j) (α j) ∧
      ∀ i : Fin n,
        (n : ℝ)⁻¹ • ∑ j : Fin n, k (x i) (x j) • α j + lam • α i = (n : ℝ)⁻¹ • y i := by
  set f := krrEstimator H x y hlam
  let α : Fin n → V := fun i ↦ ((n : ℝ) * lam)⁻¹ • (y i - f (x i))
  have hf_rep : f = ∑ j : Fin n, kerFun H (x j) (α j) := krrEstimator_rep_formula H x y hlam
  refine ⟨α, hf_rep, fun i ↦ ?_⟩
  have hfi : f (x i) = ∑ j : Fin n, k (x i) (x j) • α j := by
    rw [hf_rep]; exact sum_kerFun_apply_of_isScalarIdKernel H hk x α (x i)
  rw [← hfi]
  have hlamα : lam • α i = (n : ℝ)⁻¹ • (y i - f (x i)) := by
    simp only [α, smul_smul]
    congr 1
    rw [mul_inv, mul_comm (n : ℝ)⁻¹ lam⁻¹, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  rw [hlamα, smul_sub, add_sub_cancel]

/-! ### Resolvent input-perturbation stability theorem -/

private lemma opNorm_empiricalCovOp_sub_le {n : ℕ} (x₁ x₂ : Fin n → X) {κ L_f E_b : ℝ}
    (hκ : 0 ≤ κ) (hLf : 0 ≤ L_f) (hEb : 0 ≤ E_b)
    (hx₁ : ∀ i, ‖kerFun H (x₁ i)‖ ≤ κ) (hx₂ : ∀ i, ‖kerFun H (x₂ i)‖ ≤ κ)
    (hdiff : ∀ i, ‖kerFun H (x₁ i) - kerFun H (x₂ i)‖ ≤ L_f * E_b) :
    ‖empiricalCovOp H x₁ - empiricalCovOp H x₂‖ ≤ 2 * κ * L_f * E_b := by
  by_cases hn : n = 0
  · subst hn
    simp only [empiricalCovOp_def, Nat.cast_zero, inv_zero, zero_smul, sub_self, norm_zero]
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsub : empiricalCovOp H x₁ - empiricalCovOp H x₂ =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        ((kerFun H (x₁ i)).comp (eval H (x₁ i)) - (kerFun H (x₂ i)).comp (eval H (x₂ i))) := by
    rw [empiricalCovOp_def, empiricalCovOp_def, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hn_pos.le]
  have hterm : ∀ i : Fin n,
      ‖(kerFun H (x₁ i)).comp (eval H (x₁ i)) - (kerFun H (x₂ i)).comp (eval H (x₂ i))‖ ≤
        2 * κ * L_f * E_b := fun i ↦ by
    have hsplit : (kerFun H (x₁ i)).comp (eval H (x₁ i)) -
        (kerFun H (x₂ i)).comp (eval H (x₂ i)) =
        (kerFun H (x₁ i) - kerFun H (x₂ i)).comp (eval H (x₁ i)) +
          (kerFun H (x₂ i)).comp (eval H (x₁ i) - eval H (x₂ i)) := by
      ext f; simp [sub_apply]
    have hev₁ : ‖eval H (x₁ i)‖ ≤ κ := by
      rw [← LinearIsometryEquiv.norm_map adjoint (eval H (x₁ i)), ← kerFun_eq_adjoint_eval]
      exact hx₁ i
    have hev_diff : ‖eval H (x₁ i) - eval H (x₂ i)‖ ≤ L_f * E_b := by
      rw [← LinearIsometryEquiv.norm_map adjoint (eval H (x₁ i) - eval H (x₂ i)), map_sub,
        ← kerFun_eq_adjoint_eval, ← kerFun_eq_adjoint_eval]
      exact hdiff i
    rw [hsplit]
    calc ‖(kerFun H (x₁ i) - kerFun H (x₂ i)).comp (eval H (x₁ i)) +
            (kerFun H (x₂ i)).comp (eval H (x₁ i) - eval H (x₂ i))‖
        ≤ ‖(kerFun H (x₁ i) - kerFun H (x₂ i)).comp (eval H (x₁ i))‖ +
            ‖(kerFun H (x₂ i)).comp (eval H (x₁ i) - eval H (x₂ i))‖ := norm_add_le _ _
      _ ≤ ‖kerFun H (x₁ i) - kerFun H (x₂ i)‖ * ‖eval H (x₁ i)‖ +
            ‖kerFun H (x₂ i)‖ * ‖eval H (x₁ i) - eval H (x₂ i)‖ :=
          add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
      _ ≤ (L_f * E_b) * κ + κ * (L_f * E_b) :=
          add_le_add (mul_le_mul (hdiff i) hev₁ (norm_nonneg _) (by positivity))
            (mul_le_mul (hx₂ i) hev_diff (norm_nonneg _) hκ)
      _ = 2 * κ * L_f * E_b := by ring
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n,
          ((kerFun H (x₁ i)).comp (eval H (x₁ i)) - (kerFun H (x₂ i)).comp (eval H (x₂ i)))‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(kerFun H (x₁ i)).comp (eval H (x₁ i)) - (kerFun H (x₂ i)).comp (eval H (x₂ i))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (2 * κ * L_f * E_b) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.mpr hn_pos.le)
    _ = 2 * κ * L_f * E_b := by simp [← mul_assoc, inv_mul_cancel₀ hn_pos.ne']

private lemma norm_empiricalRHS_le {n : ℕ} (x : Fin n → X) (y : Fin n → V) {κ R_m : ℝ}
    (hκ : 0 ≤ κ) (hRm : 0 ≤ R_m)
    (hx : ∀ i, ‖kerFun H (x i)‖ ≤ κ) (hy : ∀ i, ‖y i‖ ≤ R_m) :
    ‖empiricalRHS H x y‖ ≤ κ * R_m := by
  by_cases hn : n = 0
  · subst hn
    simp only [empiricalRHS_def, Nat.cast_zero, inv_zero, zero_smul, norm_zero]
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [empiricalRHS_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hn_pos.le]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, kerFun H (x i) (y i)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖kerFun H (x i) (y i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (κ * R_m) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hn_pos.le)
        exact ((kerFun H (x i)).le_opNorm (y i)).trans
          (mul_le_mul (hx i) (hy i) (norm_nonneg _) hκ)
    _ = κ * R_m := by simp [← mul_assoc, inv_mul_cancel₀ hn_pos.ne']

private lemma norm_empiricalRHS_sub_le {n : ℕ} (x₁ x₂ : Fin n → X) (y : Fin n → V)
    {L_f E_b R_m : ℝ} (hLf : 0 ≤ L_f) (hEb : 0 ≤ E_b) (hRm : 0 ≤ R_m)
    (hdiff : ∀ i, ‖kerFun H (x₁ i) - kerFun H (x₂ i)‖ ≤ L_f * E_b) (hy : ∀ i, ‖y i‖ ≤ R_m) :
    ‖empiricalRHS H x₁ y - empiricalRHS H x₂ y‖ ≤ L_f * E_b * R_m := by
  by_cases hn : n = 0
  · subst hn
    simp only [empiricalRHS_def, Nat.cast_zero, inv_zero, zero_smul, sub_self, norm_zero]
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsub : empiricalRHS H x₁ y - empiricalRHS H x₂ y =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (kerFun H (x₁ i) - kerFun H (x₂ i)) (y i) := by
    rw [empiricalRHS_def, empiricalRHS_def, ← smul_sub, ← Finset.sum_sub_distrib]
    rfl
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hn_pos.le]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (kerFun H (x₁ i) - kerFun H (x₂ i)) (y i)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(kerFun H (x₁ i) - kerFun H (x₂ i)) (y i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (L_f * E_b * R_m) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hn_pos.le)
        exact ((kerFun H (x₁ i) - kerFun H (x₂ i)).le_opNorm (y i)).trans
          (mul_le_mul (hdiff i) (hy i) (norm_nonneg _) (by positivity))
    _ = L_f * E_b * R_m := by simp [← mul_assoc, inv_mul_cancel₀ hn_pos.ne']

/-- **Resolvent Input-Perturbation Theorem for Hilbert-valued KRR**: given two sample input
designs `x₁, x₂ : Fin n → X` with bounded feature norms `‖kerFun H (xₖ i)‖ ≤ κ` and feature
perturbation `‖kerFun H (x₁ i) - kerFun H (x₂ i)‖ ≤ L_f * E_b`, and targets satisfying
`‖y i‖ ≤ R_m`, the corresponding KRR estimators at regularization `lam > 0` satisfy
`‖f̂₁ - f̂₂‖ ≤ R_m * L_f * (E_b / lam + 2 * κ ^ 2 * E_b / lam ^ 2)`. -/
theorem norm_krrEstimator_sub_le {n : ℕ} (x₁ x₂ : Fin n → X) (y : Fin n → V) {lam : ℝ}
    (hlam : 0 < lam) {κ L_f E_b R_m : ℝ}
    (hκ : 0 ≤ κ) (hLf : 0 ≤ L_f) (hEb : 0 ≤ E_b) (hRm : 0 ≤ R_m)
    (hx₁ : ∀ i, ‖kerFun H (x₁ i)‖ ≤ κ) (hx₂ : ∀ i, ‖kerFun H (x₂ i)‖ ≤ κ)
    (hdiff : ∀ i, ‖kerFun H (x₁ i) - kerFun H (x₂ i)‖ ≤ L_f * E_b)
    (hy : ∀ i, ‖y i‖ ≤ R_m) :
    ‖krrEstimator H x₁ y hlam - krrEstimator H x₂ y hlam‖ ≤
      R_m * L_f * (E_b / lam + 2 * κ ^ 2 * E_b / lam ^ 2) := by
  set R₁ := empiricalResolvent H x₁ hlam
  set R₂ := empiricalResolvent H x₂ hlam
  set f₁ := krrEstimator H x₁ y hlam
  set f₂ := krrEstimator H x₂ y hlam
  set b₁ := empiricalRHS H x₁ y
  set b₂ := empiricalRHS H x₂ y
  have hid : f₁ - f₂ = R₁.symm ((b₁ - b₂) - (empiricalCovOp H x₁ - empiricalCovOp H x₂) f₂) := by
    apply R₁.injective
    rw [R₁.apply_symm_apply, map_sub]
    have h1 : R₁ f₁ = b₁ := krrEstimator_normal_eq H x₁ y hlam
    have h2 : R₂ f₂ = b₂ := krrEstimator_normal_eq H x₂ y hlam
    have hdiff_op : (empiricalCovOp H x₁ - empiricalCovOp H x₂) f₂ = R₁ f₂ - R₂ f₂ := by
      simp [R₁, R₂, sub_apply]
    rw [h1, ← h2, hdiff_op]
    abel
  have hR₁ : ‖R₁.symm.toContinuousLinearMap‖ ≤ lam⁻¹ := opNorm_empiricalResolvent_symm_le H x₁ hlam
  have hR₂ : ‖R₂.symm.toContinuousLinearMap‖ ≤ lam⁻¹ := opNorm_empiricalResolvent_symm_le H x₂ hlam
  have hf₂_norm : ‖f₂‖ ≤ lam⁻¹ * (κ * R_m) := by
    rw [show f₂ = R₂.symm b₂ from krrEstimator_eq_empiricalResolvent_symm H x₂ y hlam]
    exact (R₂.symm.toContinuousLinearMap.le_opNorm b₂).trans
      (mul_le_mul hR₂ (norm_empiricalRHS_le H x₂ y hκ hRm hx₂ hy) (norm_nonneg _)
        (inv_nonneg.mpr hlam.le))
  have hb_diff : ‖b₁ - b₂‖ ≤ L_f * E_b * R_m :=
    norm_empiricalRHS_sub_le H x₁ x₂ y hLf hEb hRm hdiff hy
  have hT_diff : ‖empiricalCovOp H x₁ - empiricalCovOp H x₂‖ ≤ 2 * κ * L_f * E_b :=
    opNorm_empiricalCovOp_sub_le H x₁ x₂ hκ hLf hEb hx₁ hx₂ hdiff
  have hTf₂ : ‖(empiricalCovOp H x₁ - empiricalCovOp H x₂) f₂‖ ≤
      (2 * κ * L_f * E_b) * (lam⁻¹ * (κ * R_m)) :=
    ((empiricalCovOp H x₁ - empiricalCovOp H x₂).le_opNorm f₂).trans
      (mul_le_mul hT_diff hf₂_norm (norm_nonneg _) (by positivity))
  rw [hid]
  calc ‖R₁.symm ((b₁ - b₂) - (empiricalCovOp H x₁ - empiricalCovOp H x₂) f₂)‖
      ≤ ‖R₁.symm.toContinuousLinearMap‖ *
          ‖(b₁ - b₂) - (empiricalCovOp H x₁ - empiricalCovOp H x₂) f₂‖ :=
        R₁.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ lam⁻¹ * (‖b₁ - b₂‖ + ‖(empiricalCovOp H x₁ - empiricalCovOp H x₂) f₂‖) :=
        mul_le_mul hR₁ (norm_sub_le _ _) (norm_nonneg _) (inv_nonneg.mpr hlam.le)
    _ ≤ lam⁻¹ * (L_f * E_b * R_m + (2 * κ * L_f * E_b) * (lam⁻¹ * (κ * R_m))) :=
        mul_le_mul_of_nonneg_left (add_le_add hb_diff hTf₂) (inv_nonneg.mpr hlam.le)
    _ = R_m * L_f * (E_b / lam + 2 * κ ^ 2 * E_b / lam ^ 2) := by
        field_simp [hlam.ne']

end EmpiricalKRR

/-! ### Population covariance operator -/

section PopulationCovOp

variable {X V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X V]

/-- Population covariance operator `T_μ = ∫ x, (kerFun H x).comp (eval H x) ∂μ : H →L[ℝ] H`
defined via the Bochner integral in `H →L[ℝ] H`. -/
def covOp (μ : Measure X) : H →L[ℝ] H :=
  ∫ x, (kerFun H x).comp (eval H x) ∂μ

/-- Unfolding formula for `RKHS.covOp`. -/
theorem covOp_def (μ : Measure X) :
    covOp H μ = ∫ x, (kerFun H x).comp (eval H x) ∂μ := by rfl

/-- Pointwise inner-product formula for the population covariance operator when the rank-operator
integrand is Bochner integrable. -/
theorem inner_covOp_eq_integral {μ : Measure X}
    (hint : Integrable (fun x : X ↦ (kerFun H x).comp (eval H x)) μ) (f g : H) :
    ⟪covOp H μ f, g⟫_ℝ = ∫ x, ⟪f x, g x⟫_ℝ ∂μ := by
  rw [covOp_def]
  have happ : (∫ x, (kerFun H x).comp (eval H x) ∂μ) f =
      ∫ x, ((kerFun H x).comp (eval H x)) f ∂μ :=
    ContinuousLinearMap.integral_apply hint f
  rw [happ]
  have hinner : ⟪∫ x, ((kerFun H x).comp (eval H x)) f ∂μ, g⟫_ℝ =
      ∫ x, ⟪((kerFun H x).comp (eval H x)) f, g⟫_ℝ ∂μ :=
    ((innerSL ℝ g).comp (ContinuousLinearMap.id ℝ H)).integral_comp_comm
      ((ContinuousLinearMap.apply ℝ H f).integrable_comp hint) |>.symm |> fun h ↦ by
      simpa [real_inner_comm] using h
  rw [hinner]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [comp_apply, kerFun_inner]

/-- When `x ↦ (kerFun H x).comp (eval H x)` is Bochner integrable, `covOp H μ` is a positive
bounded operator on `H`. -/
theorem isPositive_covOp {μ : Measure X}
    (hint : Integrable (fun x : X ↦ (kerFun H x).comp (eval H x)) μ) :
    (covOp H μ).IsPositive := by
  rw [isPositive_iff']
  refine ⟨?_, fun f ↦ ?_⟩
  · rw [isSelfAdjoint_iff_isSymmetric]
    intro f g
    change ⟪covOp H μ f, g⟫_ℝ = ⟪f, covOp H μ g⟫_ℝ
    rw [inner_covOp_eq_integral H hint f g, real_inner_comm,
      inner_covOp_eq_integral H hint g f]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  · rw [RCLike.nonneg_iff]
    refine ⟨?_, rfl⟩
    simp only [RCLike.re_to_real]
    rw [inner_covOp_eq_integral H hint f f]
    exact integral_nonneg fun x ↦ real_inner_self_nonneg

/-- When `x ↦ (kerFun H x).comp (eval H x)` is Bochner integrable, `covOp H μ` is self-adjoint. -/
theorem isSelfAdjoint_covOp {μ : Measure X}
    (hint : Integrable (fun x : X ↦ (kerFun H x).comp (eval H x)) μ) :
    IsSelfAdjoint (covOp H μ) :=
  (isPositive_covOp H hint).isSelfAdjoint

/-- Positivity of the quadratic form of `covOp H μ`: `0 ≤ ⟪covOp H μ f, f⟫_ℝ`. -/
theorem inner_covOp_nonneg {μ : Measure X}
    (hint : Integrable (fun x : X ↦ (kerFun H x).comp (eval H x)) μ) (f : H) :
    0 ≤ ⟪covOp H μ f, f⟫_ℝ := by
  simpa using (isPositive_covOp H hint).re_inner_nonneg_left f

end PopulationCovOp

/-! ### Concrete non-vacuity and non-tautology witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma posSemidef_scalarId_opKernel {X V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {k : X → X → ℝ} (hk : Matrix.PosSemidef k) :
    (Matrix.of fun x y : X ↦ k x y • ContinuousLinearMap.id ℝ V).PosSemidef := by
  rw [posSemidef_iff_re_sum_kernel']
  have hsym : ∀ a b : X, k a b = k b a := fun a b ↦ by
    simpa using (hk.isHermitian.apply b a)
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y v
    refine ext_inner_right ℝ fun w ↦ ?_
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_eq_adjoint, adjoint_inner_left,
      smul_apply, id_apply, real_inner_smul_left, real_inner_smul_right, hsym y x]
  · classical
    simp only [RCLike.re_to_real, Matrix.of_apply, smul_apply, id_apply, real_inner_smul_left]
    let W : Submodule ℝ V := Submodule.span ℝ (vv.support.image fun x ↦ vv x : Set V)
    have : FiniteDimensional ℝ W :=
      FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
    let b := stdOrthonormalBasis ℝ W
    have hinner (x x' : X) (hx : x ∈ vv.support) (hx' : x' ∈ vv.support) :
        ⟪vv x, vv x'⟫_ℝ = ∑ r, ⟪(b r : V), vv x⟫_ℝ * ⟪(b r : V), vv x'⟫_ℝ := by
      let wx : W := ⟨vv x, Submodule.subset_span (Finset.mem_image_of_mem _ hx)⟩
      let wx' : W := ⟨vv x', Submodule.subset_span (Finset.mem_image_of_mem _ hx')⟩
      have h := b.sum_inner_mul_inner wx wx'
      simpa [wx, wx', real_inner_comm] using h.symm
    have hsum_eq :
        (vv.sum fun x w ↦ vv.sum fun x' w' ↦ k x' x * ⟪w, w'⟫_ℝ) =
          ∑ r, vv.support.sum fun x ↦ vv.support.sum fun x' ↦
            (⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ) := by
      simp only [Finsupp.sum]
      calc ∑ x ∈ vv.support, ∑ x' ∈ vv.support, k x' x * ⟪vv x, vv x'⟫_ℝ
          = ∑ x ∈ vv.support, ∑ x' ∈ vv.support,
              ∑ r, ⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ := by
            refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun x' hx' ↦ ?_
            rw [hinner x x' hx hx', Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ x ∈ vv.support, ∑ r, ∑ x' ∈ vv.support,
              ⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r, ∑ x ∈ vv.support, ∑ x' ∈ vv.support,
              ⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ := Finset.sum_comm
    rw [hsum_eq]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    let c : X →₀ ℝ := Finsupp.onFinset vv.support
      (fun x ↦ if x ∈ vv.support then ⟪(b r : V), vv x⟫_ℝ else 0)
      (fun x hx ↦ by by_contra h; exact hx (ite_eq_right_iff.mpr fun hm ↦ (h hm).elim))
    have hcr := hk.2 c
    have hc_eq : (c.sum fun x a ↦ c.sum fun x' b' ↦ star a * k x x' * b') =
        ∑ x ∈ vv.support, ∑ x' ∈ vv.support,
          ⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ := by
      have hsub : c.support ⊆ vv.support := Finsupp.support_onFinset_subset
      rw [Finsupp.sum_of_support_subset c hsub _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finsupp.sum_of_support_subset c hsub _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun x' hx' ↦ ?_
      have hcx : c x = ⟪(b r : V), vv x⟫_ℝ := by
        simp only [c, Finsupp.onFinset_apply, ite_eq_left_iff]
        intro h; exact (h hx).elim
      have hcx' : c x' = ⟪(b r : V), vv x'⟫_ℝ := by
        simp only [c, Finsupp.onFinset_apply, ite_eq_left_iff]
        intro h; exact (h hx').elim
      rw [hcx, hcx', star_trivial, hsym x' x]
    linarith [hcr]

/-- Concrete positive witness: on `X = EuclideanSpace ℝ (Fin 2)` and `V = EuclideanSpace ℝ (Fin 2)`,
there exists a real Hilbert-valued RKHS `H` whose reproducing kernel is separable with scalar
polynomial kernel `polyKernel 1 1 2` (`(⟪x, y⟫_ℝ + 1) ^ 2`). -/
theorem exists_scalarId_polyKernel_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      IsScalarIdKernel H (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 1 2) := by
  let K : Matrix E2 E2 (E2 →L[ℝ] E2) :=
    Matrix.of fun x y ↦ polyKernel 1 1 2 x y • ContinuousLinearMap.id ℝ E2
  have hK : K.PosSemidef :=
    posSemidef_scalarId_opKernel (posSemidef_polyKernel zero_le_one zero_le_one 2)
  let : Fact K.PosSemidef := ⟨hK⟩
  refine ⟨OfKernel K, inferInstance, inferInstance, inferInstance, inferInstance, fun x y ↦ ?_⟩
  rw [OfKernel.kernel_ofKernel]
  rfl

/-- Concrete negative (non-tautology) witness: on `EuclideanSpace ℝ (Fin 2)`, the vector-valued
RKHS generated by the constant rank-one projection operator kernel `(x, y) ↦ fstProjFinTwo` is
*not* a separable (`IsScalarIdKernel`) kernel for any scalar kernel `k`. -/
theorem exists_not_isScalarIdKernel_finTwo :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      ∀ k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ, ¬ IsScalarIdKernel H k := by
  let K : Matrix E2 E2 (E2 →L[ℝ] E2) := Matrix.of fun _ _ ↦ fstProjFinTwo
  have hinner (w w' : E2) : ⟪fstProjFinTwo w, w'⟫_ℝ = w 0 * w' 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, fstProjFinTwo_apply, ↓reduceIte,
      RCLike.inner_apply, conj_trivial]
    have h10 : ((1 : Fin 2) ≠ 0) := by decide
    simp [h10, mul_comm]
  have hK : K.PosSemidef := by
    rw [posSemidef_iff_re_sum_kernel']
    refine ⟨?_, fun vv ↦ ?_⟩
    · refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
      change ⟪fstProjFinTwo.adjoint v, w⟫_ℝ = ⟪fstProjFinTwo v, w⟫_ℝ
      rw [adjoint_inner_left, real_inner_comm, hinner, hinner, mul_comm]
    · simp only [K, Matrix.of_apply, RCLike.re_to_real]
      have hquad :
          (vv.sum fun _ w ↦ vv.sum fun _ w' ↦ ⟪fstProjFinTwo w, w'⟫_ℝ) =
            (vv.sum fun _ w ↦ w 0) ^ 2 := by
        simp only [hinner, Finsupp.sum, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hquad]
      exact sq_nonneg _
  let : Fact K.PosSemidef := ⟨hK⟩
  refine ⟨OfKernel K, inferInstance, inferInstance, inferInstance, inferInstance, fun k hk ↦ ?_⟩
  have h00 := hk 0 0
  rw [OfKernel.kernel_ofKernel] at h00
  have he0 := congrArg (fun T : E2 →L[ℝ] E2 ↦ T !₂[1, 0] 0) h00
  have he1 := congrArg (fun T : E2 →L[ℝ] E2 ↦ T !₂[0, 1] 1) h00
  simp [K, fstProjFinTwo_apply] at he0 he1
  linarith

/-- Concrete nontrivial KRR witness on `EuclideanSpace ℝ (Fin 2)`: with the linear separable
kernel `polyKernel 1 0 1` on `X = E2`, `V = E2`, one sample `x 0 = !₂[1, 0]`, target
`y 0 = !₂[2, 4]`, and `lam = 1`, the KRR estimator evaluates at `!₂[1, 0]` to `!₂[1, 2]` and
strictly minimizes `krrObjective` relative to `0`. -/
theorem exists_nontrivial_krrEstimator_finTwo :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (x : Fin 1 → EuclideanSpace ℝ (Fin 2)) (y : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (hlam : (0 : ℝ) < 1),
      krrEstimator H x y hlam !₂[1, 0] = !₂[1, 2] ∧
      krrObjective H x y 1 (krrEstimator H x y hlam) < krrObjective H x y 1 0 := by
  let K : Matrix E2 E2 (E2 →L[ℝ] E2) :=
    Matrix.of fun x y ↦ polyKernel 1 0 1 x y • ContinuousLinearMap.id ℝ E2
  have hK : K.PosSemidef :=
    posSemidef_scalarId_opKernel (posSemidef_polyKernel zero_le_one le_rfl 1)
  let : Fact K.PosSemidef := ⟨hK⟩
  let H := OfKernel K
  let x : Fin 1 → E2 := fun _ ↦ !₂[1, 0]
  let y : Fin 1 → E2 := fun _ ↦ !₂[2, 4]
  have hk : IsScalarIdKernel H (polyKernel (E := E2) 1 0 1) := fun a b ↦ by
    rw [OfKernel.kernel_ofKernel]; rfl
  have hdiag : polyKernel (E := E2) 1 0 1 !₂[1, 0] !₂[1, 0] = 1 := by
    rw [polyKernel_apply, pow_one, one_mul, add_zero, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [RCLike.inner_apply]
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, x, y, zero_lt_one, ?_, ?_⟩
  · have hcand : krrEstimator H x y zero_lt_one = kerFun H !₂[1, 0] !₂[1, 2] := by
      symm
      refine eq_krrEstimator_of_normal_eq H x y zero_lt_one ?_
      rw [empiricalCovOp_apply, empiricalRHS_def]
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul, x, y, kerFun_apply,
        hk !₂[1, 0] !₂[1, 0], hdiag, id_apply, ← map_add]
      congr 1
      ext i; fin_cases i <;> norm_num
    rw [hcand, kerFun_apply, hk !₂[1, 0] !₂[1, 0], hdiag, one_smul, id_apply]
  · refine krrObjective_lt_of_ne_krrEstimator H x y zero_lt_one ?_
    intro h0
    have hnorm := krrEstimator_normal_eq H x y zero_lt_one
    rw [← h0, map_zero, smul_zero, add_zero, empiricalRHS_def] at hnorm
    have hev := congrArg (fun f : H ↦ f !₂[1, 0] 0) hnorm
    simp [x, y, hk !₂[1, 0] !₂[1, 0]] at hev

end Witnesses

end RKHS
