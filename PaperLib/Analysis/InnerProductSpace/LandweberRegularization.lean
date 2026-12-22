module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Landweber Regularization, Morozov Discrepancy Principle, and Hölder Convergence Rates

Formalizes Landweber iteration for `y = y₀ + A x` with bounded linear `A : H₁ →L[ℝ] H₂` between
real Hilbert spaces:

1. **Affine misfit, gradient, and normal solutions**: `ContinuousLinearMap.affineResidual`,
   `ContinuousLinearMap.affineMisfit`, `ContinuousLinearMap.hasGradientAt_affineMisfit`, and
   `ContinuousLinearMap.IsNormalSolution`.
2. **Landweber iteration & exact-data convergence**: `ContinuousLinearMap.gramOp`,
   `ContinuousLinearMap.landweberErrorOp`, `ContinuousLinearMap.landweberStep`,
   `ContinuousLinearMap.landweberIter`, exact error decomposition, `√k` stability, monotone energy
   decay, residual square-summability, and strong convergence to
   `x_star + (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)).starProjection (x₀ - x_star)` for `‖A‖ ≤ 1`.
3. **Morozov discrepancy principle**: perturbed-data step decrease (`λ > 2`),
   `ContinuousLinearMap.morozovStop`, finite termination, and convergence as `δ → 0⁺` for `λ > 1`.
4. **Spectral interpolation and Hölder rates**: `cfc` / `CFC.rpow` bounds, exact-data decay under
   `x₀ - x_star = (A.gramOp ^ μ) ω` (`μ > 0`), `norm_gramOp_rpow_le_interpolation`, and the
   `O(δ^(2μ/(2μ+1)))` Morozov discrepancy rate for all `λ > 1`.
5. **Witnesses on `ℝ`**: convergence witness for `(1 / 2 : ℝ) • id` and divergence for `2 • id`.

## Main declarations

* `ContinuousLinearMap.affineResidual`, `ContinuousLinearMap.affineMisfit`,
  `ContinuousLinearMap.hasGradientAt_affineMisfit`, `ContinuousLinearMap.IsNormalSolution`.
* `ContinuousLinearMap.gramOp`, `ContinuousLinearMap.landweberErrorOp`,
  `ContinuousLinearMap.landweberStep`, `ContinuousLinearMap.landweberIter`,
  `ContinuousLinearMap.landweberIter_sub_eq`,
  `ContinuousLinearMap.norm_landweberIter_sub_landweberIter_le`,
  `ContinuousLinearMap.norm_landweberIter_succ_sub_sq_add_apply_le`,
  `ContinuousLinearMap.summable_norm_apply_landweberIter_sub_sq`,
  `ContinuousLinearMap.tendsto_landweberIter`.
* `ContinuousLinearMap.norm_landweberIter_succ_sub_sq_add_le`, `ContinuousLinearMap.morozovStop`,
  `ContinuousLinearMap.exists_norm_affineResidual_landweberIter_lt`,
  `ContinuousLinearMap.tendsto_landweberIter_morozovStop`.
* `ContinuousLinearMap.opNorm_landweberErrorOp_pow_comp_gramOp_rpow_le`,
  `ContinuousLinearMap.norm_gramOp_rpow_le_interpolation`,
  `ContinuousLinearMap.norm_landweberIter_morozovStop_sub_le_of_source`,
  `ContinuousLinearMap.starProjection_ker_gramOp_rpow_eq_zero`.
* `ContinuousLinearMap.real_half_id_landweber_witness`,
  `ContinuousLinearMap.real_two_id_landweber_diverges`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace Gradient

namespace ContinuousLinearMap

/-! ### 1. Affine Residual, Misfit, Fréchet Gradient, and Normal Solutions -/

section AffineMisfit

variable {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- The affine least-squares residual `y - (y₀ + A x)` for `A : H₁ →L[ℝ] H₂`. -/
def affineResidual (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) : H₂ := y - (y₀ + A x)

theorem affineResidual_def (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) :
    A.affineResidual y₀ y = fun x ↦ y - (y₀ + A x) := rfl

@[simp, grind =] theorem affineResidual_apply (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) :
    A.affineResidual y₀ y x = y - (y₀ + A x) := rfl

/-- The affine least-squares misfit functional `(1 / 2) * ‖y - (y₀ + A x)‖ ^ 2`. -/
noncomputable def affineMisfit (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) : ℝ :=
  (1 / 2 : ℝ) * ‖y - (y₀ + A x)‖ ^ 2

theorem affineMisfit_def (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) :
    A.affineMisfit y₀ y = fun x ↦ (1 / 2 : ℝ) * ‖y - (y₀ + A x)‖ ^ 2 := rfl

@[simp, grind =] theorem affineMisfit_apply (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) :
    A.affineMisfit y₀ y x = (1 / 2 : ℝ) * ‖y - (y₀ + A x)‖ ^ 2 := rfl

theorem affineMisfit_nonneg (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) :
    0 ≤ A.affineMisfit y₀ y x := by rw [affineMisfit_apply]; positivity

end AffineMisfit

theorem affineMisfit_eq_zero_iff {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) :
    A.affineMisfit y₀ y x = 0 ↔ y₀ + A x = y := by
  rw [affineMisfit_apply, mul_eq_zero, or_iff_right (by norm_num), sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero, eq_comm]

section GradientAndNormal

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The affine misfit `x ↦ (1 / 2) * ‖y - (y₀ + A x)‖ ^ 2` is Fréchet differentiable everywhere
with gradient `-A.adjoint (y - (y₀ + A x))`. -/
theorem hasGradientAt_affineMisfit (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) :
    HasGradientAt (A.affineMisfit y₀ y) (-(A.adjoint (y - (y₀ + A x)))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : (fun z : H₁ ↦ (1 / 2 : ℝ) * ‖A z - (y - y₀)‖ ^ 2) = A.affineMisfit y₀ y := by
    ext z; rw [affineMisfit_apply, show y - (y₀ + A z) = -(A z - (y - y₀)) by abel, norm_neg]
  refine hf ▸ (((A.hasFDerivAt.sub_const (y - y₀)).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, comp_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, inner_neg_left, adjoint_inner_left]
  rw [show y - (y₀ + A x) = -(A x - (y - y₀)) by abel, inner_neg_left, neg_neg]; ring

/-- The gradient of `A.affineMisfit y₀ y` at `x` is `-A.adjoint (y - (y₀ + A x))`. -/
theorem gradient_affineMisfit (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) :
    ∇ (A.affineMisfit y₀ y) x = -(A.adjoint (y - (y₀ + A x))) :=
  (A.hasGradientAt_affineMisfit y₀ y x).gradient

/-- Normal-equation solution predicate for `y₀ + A x ≈ y`:
`A.adjoint (A x) = A.adjoint (y - y₀)`. -/
def IsNormalSolution (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) : Prop :=
  A.adjoint (A x) = A.adjoint (y - y₀)

theorem isNormalSolution_def (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) :
    A.IsNormalSolution y₀ y x = (A.adjoint (A x) = A.adjoint (y - y₀)) := rfl

@[simp, grind =] theorem isNormalSolution_iff (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) :
    A.IsNormalSolution y₀ y x ↔ A.adjoint (A x) = A.adjoint (y - y₀) := Iff.rfl

theorem isNormalSolution_iff_adjoint_affineResidual_eq_zero (A : H₁ →L[ℝ] H₂) (y₀ y : H₂)
    (x : H₁) : A.IsNormalSolution y₀ y x ↔ A.adjoint (A.affineResidual y₀ y x) = 0 := by
  rw [affineResidual_apply, show y - (y₀ + A x) = (y - y₀) - A x by abel, map_sub,
    sub_eq_zero, isNormalSolution_iff, eq_comm]

theorem isNormalSolution_iff_forall_norm_sub_le (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) :
    A.IsNormalSolution y₀ y x ↔ ∀ z : H₁, ‖y - (y₀ + A x)‖ ≤ ‖y - (y₀ + A z)‖ := by
  have hsub : ∀ z : H₁, y - (y₀ + A z) = (y - y₀) - A z := fun z ↦ by abel
  simp_rw [hsub]
  rw [isNormalSolution_iff_adjoint_affineResidual_eq_zero, affineResidual_apply, hsub,
    ← A.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero (y - y₀) x]

theorem isNormalSolution_iff_forall_affineMisfit_le (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) :
    A.IsNormalSolution y₀ y x ↔ ∀ z : H₁, A.affineMisfit y₀ y x ≤ A.affineMisfit y₀ y z := by
  rw [isNormalSolution_iff_forall_norm_sub_le]
  exact forall_congr' fun z ↦ by
    simp only [affineMisfit_apply]
    exact ⟨fun h ↦ by gcongr, fun h ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)⟩

theorem isNormalSolution_iff_gradient_eq_zero (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) :
    A.IsNormalSolution y₀ y x ↔ ∇ (A.affineMisfit y₀ y) x = 0 := by
  rw [isNormalSolution_iff_adjoint_affineResidual_eq_zero, affineResidual_apply,
    gradient_affineMisfit, neg_eq_zero]

theorem isNormalSolution_iff_apply_eq_of_eq_add (A : H₁ →L[ℝ] H₂) (y₀ : H₂) (x_star x : H₁) :
    A.IsNormalSolution y₀ (y₀ + A x_star) x ↔ A x = A x_star := by
  rw [isNormalSolution_iff, add_sub_cancel_left]
  simpa only [LinearMap.mem_ker, coe_coe, comp_apply, map_sub, sub_eq_zero] using
    SetLike.ext_iff.mp (ker_adjoint_comp_self A) (x - x_star)

theorem isNormalSolution_iff_add_apply_eq_of_mem_range (A : H₁ →L[ℝ] H₂) {y₀ y : H₂}
    (hy : y - y₀ ∈ LinearMap.range (A : H₁ →ₗ[ℝ] H₂)) (x : H₁) :
    A.IsNormalSolution y₀ y x ↔ y₀ + A x = y := by
  rcases hy with ⟨x_star, hx_star⟩
  have hy_eq : y = y₀ + A x_star := by change A x_star = y - y₀ at hx_star; rw [hx_star]; abel
  rw [hy_eq, isNormalSolution_iff_apply_eq_of_eq_add]
  exact ⟨fun h ↦ by rw [h], fun h ↦ add_left_cancel h⟩

/-- The projected solution `x_star + (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)).starProjection (x₀ - x_star)`
is a normal solution for `y = y₀ + A x_star`. -/
theorem isNormalSolution_add_starProjection_ker (A : H₁ →L[ℝ] H₂) (y₀ : H₂) (x_star x₀ : H₁) :
    A.IsNormalSolution y₀ (y₀ + A x_star)
      (x_star + (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)).starProjection (x₀ - x_star)) := by
  rw [isNormalSolution_iff_apply_eq_of_eq_add, map_add]
  have hker : A ((LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)).starProjection (x₀ - x_star)) = 0 :=
    (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)).starProjection_apply_mem (x₀ - x_star)
  rw [hker, add_zero]

omit [CompleteSpace H₂] in
/-- Among all `x` with `A x = A x_star`, `x_star + (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)).starProjection
(x₀ - x_star)` is uniquely closest to `x₀`. -/
theorem norm_sub_le_norm_sub_of_apply_eq (A : H₁ →L[ℝ] H₂) (x_star x₀ x : H₁)
    (hx : A x = A x_star) :
    ‖x_star + (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)).starProjection (x₀ - x_star) - x₀‖ ≤ ‖x - x₀‖ := by
  let K : Submodule ℝ H₁ := LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)
  have hx_mem : x - x_star ∈ K := by change A (x - x_star) = 0; rw [map_sub, hx, sub_self]
  have hdist : ‖x_star + K.starProjection (x₀ - x_star) - x₀‖ =
      ‖(x₀ - x_star) - K.starProjection (x₀ - x_star)‖ := by rw [← norm_neg]; congr 1; abel
  rw [hdist, Submodule.starProjection_minimal]
  exact (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    ⟨x - x_star, hx_mem⟩).trans_eq
    (by rw [show x₀ - x_star - (x - x_star) = -(x - x₀) by abel, norm_neg])

end GradientAndNormal

/-! ### 2. Gram and Error Operators, Landweber Iteration, and Exact-Data Convergence -/

section OperatorsAndIter

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma inner_le_inner_of_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {S₁ S₂ : X →L[ℝ] X} (h : S₁ ≤ S₂) (u : X) :
    ⟪u, S₁ u⟫_ℝ ≤ ⟪u, S₂ u⟫_ℝ := by
  simpa only [sub_apply, inner_sub_right, RCLike.re_to_real, sub_nonneg] using
    (le_def.mp h).re_inner_nonneg_right u

private lemma inner_cfc_le_const_mul_norm_sq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {T : X →L[ℝ] X} {f : ℝ → ℝ} {c : ℝ}
    (hT : IsSelfAdjoint T) (hf : ContinuousOn f (spectrum ℝ T))
    (hle : ∀ t ∈ spectrum ℝ T, f t ≤ c) (u : X) : ⟪u, cfc f T u⟫_ℝ ≤ c * ‖u‖ ^ 2 :=
  (inner_le_inner_of_le (cfc_le_algebraMap f c T hle hf hT) u).trans_eq (by
    simp [Algebra.algebraMap_eq_smul_one, real_inner_smul_right])

private lemma norm_adjoint_apply_le {A : H₁ →L[ℝ] H₂} (hA : ‖A‖ ≤ 1) (v : H₂) :
    ‖A.adjoint v‖ ≤ ‖v‖ :=
  (A.adjoint.le_opNorm v).trans (by
    rw [LinearIsometryEquiv.norm_map]; exact mul_le_of_le_one_left (norm_nonneg v) hA)

/-- The source Gram operator `A.adjoint ∘L A : H₁ →L[ℝ] H₁`. -/
noncomputable def gramOp (A : H₁ →L[ℝ] H₂) : H₁ →L[ℝ] H₁ := A.adjoint.comp A

theorem gramOp_def (A : H₁ →L[ℝ] H₂) : A.gramOp = A.adjoint ∘L A := rfl

@[simp, grind =] theorem gramOp_apply (A : H₁ →L[ℝ] H₂) (x : H₁) :
    A.gramOp x = A.adjoint (A x) := rfl

theorem isPositive_gramOp (A : H₁ →L[ℝ] H₂) : A.gramOp.IsPositive := isPositive_adjoint_comp_self A

theorem isSelfAdjoint_gramOp (A : H₁ →L[ℝ] H₂) : IsSelfAdjoint A.gramOp :=
  A.isPositive_gramOp.isSelfAdjoint

theorem nonneg_gramOp (A : H₁ →L[ℝ] H₂) : 0 ≤ A.gramOp :=
  nonneg_iff_isPositive.mpr A.isPositive_gramOp

theorem opNorm_gramOp (A : H₁ →L[ℝ] H₂) : ‖A.gramOp‖ = ‖A‖ ^ 2 := by
  rw [gramOp_def, norm_adjoint_comp_self, sq]

theorem ker_gramOp (A : H₁ →L[ℝ] H₂) :
    LinearMap.ker (A.gramOp : H₁ →ₗ[ℝ] H₁) = LinearMap.ker (A : H₁ →ₗ[ℝ] H₂) :=
  ker_adjoint_comp_self A

theorem gramOp_le_one_of_opNorm_le_one (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1) : A.gramOp ≤ 1 := by
  rw [le_def, isPositive_iff]
  refine ⟨((IsSelfAdjoint.one _).sub A.isSelfAdjoint_gramOp).isSymmetric, fun x ↦ ?_⟩
  simp only [sub_apply, one_apply_eq_self, inner_sub_left, real_inner_self_eq_norm_sq, gramOp_apply,
    adjoint_inner_left, sub_nonneg]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    ((A.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hA))

/-- The Landweber error propagation operator `1 - A.adjoint ∘L A : H₁ →L[ℝ] H₁`. -/
noncomputable def landweberErrorOp (A : H₁ →L[ℝ] H₂) : H₁ →L[ℝ] H₁ := 1 - A.adjoint.comp A

theorem landweberErrorOp_def (A : H₁ →L[ℝ] H₂) : A.landweberErrorOp = 1 - A.adjoint ∘L A := rfl

@[simp, grind =] theorem landweberErrorOp_apply (A : H₁ →L[ℝ] H₂) (x : H₁) :
    A.landweberErrorOp x = x - A.adjoint (A x) := rfl

theorem isSelfAdjoint_landweberErrorOp (A : H₁ →L[ℝ] H₂) : IsSelfAdjoint A.landweberErrorOp :=
  (IsSelfAdjoint.one _).sub A.isSelfAdjoint_gramOp

theorem nonneg_landweberErrorOp (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1) : 0 ≤ A.landweberErrorOp :=
  sub_nonneg.mpr (A.gramOp_le_one_of_opNorm_le_one hA)

theorem landweberErrorOp_le_one (A : H₁ →L[ℝ] H₂) : A.landweberErrorOp ≤ 1 :=
  sub_le_self 1 A.nonneg_gramOp

theorem opNorm_landweberErrorOp_le_one (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1) :
    ‖A.landweberErrorOp‖ ≤ 1 := by
  rw [← cfc_id' ℝ A.landweberErrorOp A.isSelfAdjoint_landweberErrorOp]
  refine norm_cfc_le zero_le_one fun t ht ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (spectrum_nonneg_of_nonneg (A.nonneg_landweberErrorOp hA) ht)]
  exact (CFC.le_one_iff (R := ℝ) A.landweberErrorOp A.isSelfAdjoint_landweberErrorOp).mp
    A.landweberErrorOp_le_one t ht

theorem opNorm_landweberErrorOp_pow_le_one (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1) (k : ℕ) :
    ‖A.landweberErrorOp ^ k‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa only [pow_zero] using opNorm_le_bound (1 : H₁ →L[ℝ] H₁) zero_le_one fun x ↦ by simp
  · exact (norm_pow_le' _ hk).trans
      (pow_le_one₀ (norm_nonneg _) (A.opNorm_landweberErrorOp_le_one hA))

theorem landweberErrorOp_eq_cfc (A : H₁ →L[ℝ] H₂) :
    A.landweberErrorOp = cfc (fun t : ℝ ↦ 1 - t) A.gramOp := by
  have hsa := A.isSelfAdjoint_gramOp
  rw [cfc_sub (fun _ : ℝ ↦ 1) (fun t : ℝ ↦ t) A.gramOp continuousOn_const continuousOn_id,
    cfc_const_one ℝ A.gramOp hsa, cfc_id' ℝ A.gramOp hsa]; rfl

theorem landweberErrorOp_pow_eq_cfc (A : H₁ →L[ℝ] H₂) (k : ℕ) :
    A.landweberErrorOp ^ k = cfc (fun t : ℝ ↦ (1 - t) ^ k) A.gramOp := by
  rw [landweberErrorOp_eq_cfc, ← cfc_pow (fun t : ℝ ↦ 1 - t) k A.gramOp (by fun_prop)
    A.isSelfAdjoint_gramOp]

theorem apply_landweberErrorOp (A : H₁ →L[ℝ] H₂) (x : H₁) :
    A (A.landweberErrorOp x) = A.adjoint.landweberErrorOp (A x) := by
  simp only [landweberErrorOp_apply, map_sub, adjoint_adjoint]

theorem apply_landweberErrorOp_pow (A : H₁ →L[ℝ] H₂) (k : ℕ) (x : H₁) :
    A ((A.landweberErrorOp ^ k) x) = (A.adjoint.landweberErrorOp ^ k) (A x) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', mul_apply_eq_comp, A.apply_landweberErrorOp, ih]

theorem landweberErrorOp_pow_adjoint_apply (A : H₁ →L[ℝ] H₂) (k : ℕ) (y : H₂) :
    (A.landweberErrorOp ^ k) (A.adjoint y) = A.adjoint ((A.adjoint.landweberErrorOp ^ k) y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp, ih, landweberErrorOp_apply, adjoint_adjoint, map_sub]

theorem landweberErrorOp_pow_eq_self_of_mem_ker (A : H₁ →L[ℝ] H₂) {x : H₁}
    (hx : x ∈ LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)) (k : ℕ) : (A.landweberErrorOp ^ k) x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hAx : A x = 0 := hx
    rw [pow_succ', mul_apply_eq_comp, ih, landweberErrorOp_apply, hAx, map_zero, sub_zero]

theorem landweberErrorOp_pow_mem_orthogonal_ker (A : H₁ →L[ℝ] H₂) {x : H₁}
    (hx : x ∈ (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂))ᗮ) (k : ℕ) :
    (A.landweberErrorOp ^ k) x ∈ (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂))ᗮ := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, landweberErrorOp_apply]
    refine Submodule.sub_mem _ ih ((Submodule.mem_orthogonal _ _).mpr fun w hw ↦ ?_)
    have hAw : A w = 0 := hw; rw [adjoint_inner_right, hAw, inner_zero_left]

/-- One Landweber iteration step `x ↦ x + A.adjoint (y - (y₀ + A x))`. -/
noncomputable def landweberStep (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) : H₁ :=
  x + A.adjoint (y - (y₀ + A x))

theorem landweberStep_def (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) :
    A.landweberStep y₀ y x = x + A.adjoint (y - (y₀ + A x)) := rfl

@[simp, grind =] theorem landweberStep_sub (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x₁ x₂ : H₁) :
    A.landweberStep y₀ y x₁ - A.landweberStep y₀ y x₂ = A.landweberErrorOp (x₁ - x₂) := by
  simp only [landweberStep_def, landweberErrorOp_apply, map_sub, map_add]; abel

theorem landweberStep_sub_add (A : H₁ →L[ℝ] H₂) (y₀ y₁ y₂ : H₂) (x₁ x₂ : H₁) :
    A.landweberStep y₀ y₁ x₁ - A.landweberStep y₀ y₂ x₂ =
      A.landweberErrorOp (x₁ - x₂) + A.adjoint (y₁ - y₂) := by
  simp only [landweberStep_def, landweberErrorOp_apply, map_sub, map_add]; abel

@[simp] theorem landweberStep_eq_self_iff (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x : H₁) :
    A.landweberStep y₀ y x = x ↔ A.IsNormalSolution y₀ y x := by
  rw [landweberStep_def, add_eq_left, isNormalSolution_iff_adjoint_affineResidual_eq_zero,
    affineResidual_apply]

@[grind =] theorem landweberStep_eq_self_of_isNormalSolution (A : H₁ →L[ℝ] H₂)
    {y₀ y : H₂} {x : H₁} (hx : A.IsNormalSolution y₀ y x) : A.landweberStep y₀ y x = x :=
  (A.landweberStep_eq_self_iff y₀ y x).mpr hx

/-- The `k`-th Landweber iterate starting from `x₀`, defined via `Nat.iterate`. -/
noncomputable def landweberIter (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x₀ : H₁) (k : ℕ) : H₁ :=
  (A.landweberStep y₀ y)^[k] x₀

@[simp, grind =] theorem landweberIter_zero (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x₀ : H₁) :
    A.landweberIter y₀ y x₀ 0 = x₀ := rfl

@[simp, grind =] theorem landweberIter_succ (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x₀ : H₁) (k : ℕ) :
    A.landweberIter y₀ y x₀ (k + 1) = A.landweberStep y₀ y (A.landweberIter y₀ y x₀ k) :=
  Function.iterate_succ_apply' (A.landweberStep y₀ y) k x₀

@[grind =] theorem landweberIter_fixed_of_isNormalSolution (A : H₁ →L[ℝ] H₂)
    {y₀ y : H₂} {x₀ : H₁} (hx₀ : A.IsNormalSolution y₀ y x₀) (k : ℕ) :
    A.landweberIter y₀ y x₀ k = x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [landweberIter_succ, ih, landweberStep_eq_self_of_isNormalSolution A hx₀]

theorem affineResidual_landweberIter_eq (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x₀ : H₁) (k : ℕ) :
    y - (y₀ + A (A.landweberIter y₀ y x₀ k)) =
      (A.adjoint.landweberErrorOp ^ k) (y - (y₀ + A x₀)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [landweberIter_succ, landweberStep_def, map_add,
      show y - (y₀ + (A (A.landweberIter y₀ y x₀ k) +
          A (A.adjoint (y - (y₀ + A (A.landweberIter y₀ y x₀ k)))))) =
        A.adjoint.landweberErrorOp (y - (y₀ + A (A.landweberIter y₀ y x₀ k))) by
        simp [landweberErrorOp_apply]; abel, ih, pow_succ', mul_apply_eq_comp]

private theorem landweberIter_sub_landweberIter_eq (A : H₁ →L[ℝ] H₂) (y₀ y₁ y₂ : H₂)
    (x₁ x₂ : H₁) (k : ℕ) :
    A.landweberIter y₀ y₁ x₁ k - A.landweberIter y₀ y₂ x₂ k =
      (A.landweberErrorOp ^ k) (x₁ - x₂) +
        ∑ j ∈ Finset.range k, (A.landweberErrorOp ^ j) (A.adjoint (y₁ - y₂)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [landweberIter_succ, landweberIter_succ, landweberStep_sub_add, ih, map_add, map_sum]
    simp_rw [← mul_apply_eq_comp, ← pow_succ']
    rw [Finset.sum_range_succ' (fun j ↦ (A.landweberErrorOp ^ j) (A.adjoint (y₁ - y₂))),
      pow_zero, one_apply_eq_self]; abel

/-- Exact error decomposition for Landweber iteration with arbitrary right-hand side `y`:
`x_k - x_star = (1 - A^* A)^k (x₀ - x_star) + ∑ j < k, (1 - A^* A)^j A^* (y - (y₀ + A x_star))`. -/
theorem landweberIter_sub_eq (A : H₁ →L[ℝ] H₂) (y₀ y : H₂) (x₀ x_star : H₁) (k : ℕ) :
    A.landweberIter y₀ y x₀ k - x_star =
      (A.landweberErrorOp ^ k) (x₀ - x_star) +
        ∑ j ∈ Finset.range k, (A.landweberErrorOp ^ j) (A.adjoint (y - (y₀ + A x_star))) := by
  have hfix : A.landweberIter y₀ (y₀ + A x_star) x_star k = x_star :=
    A.landweberIter_fixed_of_isNormalSolution
      ((A.isNormalSolution_iff_apply_eq_of_eq_add y₀ x_star x_star).mpr rfl) k
  simpa only [hfix] using A.landweberIter_sub_landweberIter_eq y₀ y (y₀ + A x_star) x₀ x_star k

theorem landweberIter_sub_exact (A : H₁ →L[ℝ] H₂) (y₀ : H₂) (x₀ x_star : H₁) (k : ℕ) :
    A.landweberIter y₀ (y₀ + A x_star) x₀ k - x_star = (A.landweberErrorOp ^ k) (x₀ - x_star) := by
  simp [landweberIter_sub_eq]

theorem landweberIter_sub_landweberIter (A : H₁ →L[ℝ] H₂) (y₀ yδ y : H₂) (x₀ : H₁) (k : ℕ) :
    A.landweberIter y₀ yδ x₀ k - A.landweberIter y₀ y x₀ k =
      ∑ j ∈ Finset.range k, (A.landweberErrorOp ^ j) (A.adjoint (yδ - y)) := by
  simpa only [sub_self, map_zero, zero_add] using
    A.landweberIter_sub_landweberIter_eq y₀ yδ y x₀ x₀ k

private lemma norm_adjoint_cfc_gramOp_sq (A : H₁ →L[ℝ] H₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ A.adjoint.gramOp)) (z : H₂) :
    ‖A.adjoint (cfc f A.adjoint.gramOp z)‖ ^ 2 =
      ⟪z, cfc (fun t : ℝ ↦ f t ^ 2 * t) A.adjoint.gramOp z⟫_ℝ := by
  let T : H₂ →L[ℝ] H₂ := A.adjoint.gramOp
  have hsaT := A.adjoint.isSelfAdjoint_gramOp
  have hcfa : IsSelfAdjoint (cfc f T) := cfc_predicate f T
  have hmul : cfc f T * T * cfc f T = cfc (fun t : ℝ ↦ f t ^ 2 * t) T := by
    conv_lhs => arg 1; arg 2; rw [← cfc_id' ℝ T hsaT]
    rw [← cfc_mul f (fun t ↦ t) T hf continuousOn_id,
      ← cfc_mul (fun t ↦ f t * t) f T (hf.mul continuousOn_id) hf]
    exact cfc_congr fun t _ ↦ by ring
  calc ‖A.adjoint (cfc f T z)‖ ^ 2
      = ⟪A.adjoint (cfc f T z), A.adjoint (cfc f T z)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪cfc f T z, T (cfc f T z)⟫_ℝ := by
        rw [adjoint_inner_right, real_inner_comm]; simp only [T, gramOp_apply, adjoint_adjoint]
    _ = ⟪z, (cfc f T * T * cfc f T) z⟫_ℝ := by
        nth_rw 1 [← hcfa.adjoint_eq]
        rw [adjoint_inner_left, ← mul_apply_eq_comp, ← mul_apply_eq_comp]
    _ = ⟪z, cfc (fun t : ℝ ↦ f t ^ 2 * t) T z⟫_ℝ := by rw [hmul]

/-- Sharp `√k` spectral stability bound on `∑ j < k, (1 - A^* A)^j (A^* u)` when `‖A‖ ≤ 1`. -/
theorem norm_sum_range_landweberErrorOp_pow_adjoint_le (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    (k : ℕ) (u : H₂) :
    ‖∑ j ∈ Finset.range k, (A.landweberErrorOp ^ j) (A.adjoint u)‖ ≤ Real.sqrt k * ‖u‖ := by
  let T : H₂ →L[ℝ] H₂ := A.adjoint.gramOp
  let f : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.range k, (1 - t) ^ j
  have hsaT := A.adjoint.isSelfAdjoint_gramOp
  have hsum_eq : ∑ j ∈ Finset.range k, (A.landweberErrorOp ^ j) (A.adjoint u) =
      A.adjoint (cfc f T u) := by
    have hP : ∑ j ∈ Finset.range k, A.adjoint.landweberErrorOp ^ j = cfc f T := by
      simp only [A.adjoint.landweberErrorOp_pow_eq_cfc]
      rw [← cfc_sum (fun j t ↦ (1 - t) ^ j) T (Finset.range k) (fun _ _ ↦ by fun_prop)]
      exact cfc_congr fun t _ ↦ by simp [f]
    rw [← hP, sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ A.landweberErrorOp_pow_adjoint_apply j u
  have hsq : ‖A.adjoint (cfc f T u)‖ ^ 2 ≤ (k : ℝ) * ‖u‖ ^ 2 := by
    rw [A.norm_adjoint_cfc_gramOp_sq (by fun_prop) u]
    refine inner_cfc_le_const_mul_norm_sq hsaT (by fun_prop) (fun t ht ↦ ?_) u
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg A.adjoint.nonneg_gramOp ht
    have hT1 : T ≤ 1 := A.adjoint.gramOp_le_one_of_opNorm_le_one
      (by simpa only [LinearIsometryEquiv.norm_map] using hA)
    have h1mt0 : 0 ≤ 1 - t := sub_nonneg.mpr ((CFC.le_one_iff (R := ℝ) T hsaT).mp hT1 t ht)
    have hf_le : f t ≤ k :=
      (Finset.sum_le_sum fun j _ ↦ pow_le_one₀ h1mt0 (sub_le_self 1 ht0)).trans_eq (by simp)
    have hft_le : f t * t ≤ 1 := by
      have hgeom := geom_sum_mul_neg (1 - t) k
      rw [show 1 - (1 - t) = t by ring] at hgeom
      exact (hgeom ▸ sub_le_self 1 (pow_nonneg h1mt0 k) : f t * t ≤ 1)
    have hf_nn : 0 ≤ f t := Finset.sum_nonneg fun j _ ↦ pow_nonneg h1mt0 j
    calc f t ^ 2 * t = f t * (f t * t) := by ring
      _ ≤ (k : ℝ) * 1 := mul_le_mul hf_le hft_le (mul_nonneg hf_nn ht0) (Nat.cast_nonneg k)
      _ = k := mul_one _
  rw [hsum_eq, ← Real.sqrt_sq (norm_nonneg (A.adjoint (cfc f T u)))]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by
    rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq (norm_nonneg u)])

/-- Perturbation stability bound for Landweber iterates: if `‖A‖ ≤ 1`, then
`‖x_k^δ - x_k‖ ≤ √k * ‖yδ - y‖`. -/
theorem norm_landweberIter_sub_landweberIter_le (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    (y₀ yδ y : H₂) (x₀ : H₁) (k : ℕ) :
    ‖A.landweberIter y₀ yδ x₀ k - A.landweberIter y₀ y x₀ k‖ ≤ Real.sqrt k * ‖yδ - y‖ := by
  rw [landweberIter_sub_landweberIter]
  exact A.norm_sum_range_landweberErrorOp_pow_adjoint_le hA k (yδ - y)

end OperatorsAndIter

section ExactConvergence

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Monotone energy decay per Landweber step in exact data (`y = y₀ + A x_star`, `‖A‖ ≤ 1`). -/
theorem norm_landweberIter_succ_sub_sq_add_apply_le (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    (y₀ : H₂) (x₀ x_star : H₁) (k : ℕ) :
    ‖A.landweberIter y₀ (y₀ + A x_star) x₀ (k + 1) - x_star‖ ^ 2 +
        ‖A (A.landweberIter y₀ (y₀ + A x_star) x₀ k - x_star)‖ ^ 2 ≤
      ‖A.landweberIter y₀ (y₀ + A x_star) x₀ k - x_star‖ ^ 2 := by
  set e := A.landweberIter y₀ (y₀ + A x_star) x₀ k - x_star
  have he1 : A.landweberIter y₀ (y₀ + A x_star) x₀ (k + 1) - x_star = e - A.adjoint (A e) := by
    rw [landweberIter_succ, landweberStep_def]; simp only [e, map_sub, map_add]; abel
  have hadj_sq : ‖A.adjoint (A e)‖ ^ 2 ≤ ‖A e‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_adjoint_apply_le hA (A e))
  rw [he1, norm_sub_sq_real, adjoint_inner_right, real_inner_self_eq_norm_sq]; linarith

theorem antitone_norm_landweberIter_sub (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    (y₀ : H₂) (x₀ x_star : H₁) :
    Antitone (fun k ↦ ‖A.landweberIter y₀ (y₀ + A x_star) x₀ k - x_star‖) :=
  antitone_nat_of_succ_le fun k ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    linarith [A.norm_landweberIter_succ_sub_sq_add_apply_le hA y₀ x₀ x_star k,
      sq_nonneg ‖A (A.landweberIter y₀ (y₀ + A x_star) x₀ k - x_star)‖])

theorem antitone_norm_apply_landweberIter_sub (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    (y₀ : H₂) (x₀ x_star : H₁) :
    Antitone (fun k ↦ ‖A (A.landweberIter y₀ (y₀ + A x_star) x₀ k - x_star)‖) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [landweberIter_sub_exact, landweberIter_sub_exact, A.apply_landweberErrorOp_pow,
    A.apply_landweberErrorOp_pow, pow_succ', mul_apply_eq_comp]
  exact (A.adjoint.landweberErrorOp.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (A.adjoint.opNorm_landweberErrorOp_le_one
      (by simpa only [LinearIsometryEquiv.norm_map] using hA)))

theorem sum_range_norm_apply_landweberIter_sub_sq_le (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    (y₀ : H₂) (x₀ x_star : H₁) (n : ℕ) :
    ∑ j ∈ Finset.range n, ‖A (A.landweberIter y₀ (y₀ + A x_star) x₀ j - x_star)‖ ^ 2 ≤
      ‖x₀ - x_star‖ ^ 2 := by
  calc ∑ j ∈ Finset.range n, ‖A (A.landweberIter y₀ (y₀ + A x_star) x₀ j - x_star)‖ ^ 2
      ≤ ∑ j ∈ Finset.range n, (‖A.landweberIter y₀ (y₀ + A x_star) x₀ j - x_star‖ ^ 2 -
          ‖A.landweberIter y₀ (y₀ + A x_star) x₀ (j + 1) - x_star‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ by
            linarith [A.norm_landweberIter_succ_sub_sq_add_apply_le hA y₀ x₀ x_star j]
    _ = ‖x₀ - x_star‖ ^ 2 - ‖A.landweberIter y₀ (y₀ + A x_star) x₀ n - x_star‖ ^ 2 := by
        rw [Finset.sum_range_sub' (fun j ↦ ‖A.landweberIter y₀ (y₀ + A x_star) x₀ j - x_star‖ ^ 2),
          landweberIter_zero]
    _ ≤ ‖x₀ - x_star‖ ^ 2 := sub_le_self _ (sq_nonneg _)

theorem summable_norm_apply_landweberIter_sub_sq (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    (y₀ : H₂) (x₀ x_star : H₁) :
    Summable (fun k ↦ ‖A (A.landweberIter y₀ (y₀ + A x_star) x₀ k - x_star)‖ ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (A.sum_range_norm_apply_landweberIter_sub_sq_le hA y₀ x₀ x_star)

theorem tsum_norm_apply_landweberIter_sub_sq_le (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    (y₀ : H₂) (x₀ x_star : H₁) :
    ∑' k, ‖A (A.landweberIter y₀ (y₀ + A x_star) x₀ k - x_star)‖ ^ 2 ≤ ‖x₀ - x_star‖ ^ 2 :=
  (A.summable_norm_apply_landweberIter_sub_sq hA y₀ x₀ x_star).tsum_le_of_sum_range_le
    (A.sum_range_norm_apply_landweberIter_sub_sq_le hA y₀ x₀ x_star)

theorem tendsto_apply_landweberIter_sub_nhds_zero (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    (y₀ : H₂) (x₀ x_star : H₁) :
    Tendsto (fun k ↦ A (A.landweberIter y₀ (y₀ + A x_star) x₀ k - x_star)) atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (A.summable_norm_apply_landweberIter_sub_sq hA y₀ x₀ x_star).tendsto_atTop_zero.sqrt)

private theorem norm_landweberErrorOp_pow_adjoint_sq_le (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    (k : ℕ) (z : H₂) :
    ‖(A.landweberErrorOp ^ k) (A.adjoint z)‖ ^ 2 ≤ (1 / ((2 * k : ℝ) + 1)) * ‖z‖ ^ 2 := by
  let T : H₂ →L[ℝ] H₂ := A.adjoint.gramOp
  have hsaT := A.adjoint.isSelfAdjoint_gramOp
  rw [A.landweberErrorOp_pow_adjoint_apply, A.adjoint.landweberErrorOp_pow_eq_cfc k,
    A.norm_adjoint_cfc_gramOp_sq (by fun_prop) z]
  refine inner_cfc_le_const_mul_norm_sq hsaT (by fun_prop) (fun t ht ↦ ?_) z
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg A.adjoint.nonneg_gramOp ht
  have hT1 : T ≤ 1 := A.adjoint.gramOp_le_one_of_opNorm_le_one
    (by simpa only [LinearIsometryEquiv.norm_map] using hA)
  have h1mt0 : 0 ≤ 1 - t := sub_nonneg.mpr ((CFC.le_one_iff (R := ℝ) T hsaT).mp hT1 t ht)
  have hpow1 : (t + (1 - t)) ^ (2 * k + 1) = (1 : ℝ) := by rw [add_sub_cancel, one_pow]
  rw [add_pow] at hpow1
  have hle := Finset.single_le_sum (f := fun j ↦ t ^ j * (1 - t) ^ (2 * k + 1 - j) *
    ((2 * k + 1).choose j : ℝ)) (fun j _ ↦ by positivity)
    (Finset.mem_range.mpr (by omega : 1 < 2 * k + 1 + 1))
  rw [hpow1, pow_one, Nat.add_sub_cancel, Nat.choose_one_right] at hle; push_cast at hle
  rw [show ((1 - t) ^ k) ^ 2 * t = t * (1 - t) ^ (2 * k) by ring]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 * k : ℝ) + 1)).mpr (by linarith)

theorem tendsto_landweberErrorOp_pow_of_mem_orthogonal_ker (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    {v : H₁} (hv : v ∈ (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂))ᗮ) :
    Tendsto (fun k ↦ (A.landweberErrorOp ^ k) v) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hcl : v ∈ A.adjoint.range.topologicalClosure := by rwa [← A.orthogonal_ker]
  obtain ⟨w, ⟨z, rfl⟩, hvw⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (half_pos hε)
  have hinv := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop
    (zero_lt_two : (0 : ℝ) < 2)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hsq_tend : Tendsto (fun k : ℕ ↦ (1 / ((2 * k : ℝ) + 1)) * ‖z‖ ^ 2) atTop (nhds 0) := by
    simpa only [one_div, zero_mul, Function.comp_apply] using hinv.mul_const (‖z‖ ^ 2)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hsq_tend (gt_mem_nhds (sq_pos_of_pos (half_pos hε))))
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [dist_zero_right]
  have h1 : ‖(A.landweberErrorOp ^ k) (v - A.adjoint z)‖ < ε / 2 := by
    have hnorm := ((A.landweberErrorOp ^ k).le_opNorm (v - A.adjoint z)).trans
      (mul_le_of_le_one_left (norm_nonneg (v - A.adjoint z))
        (A.opNorm_landweberErrorOp_pow_le_one hA k))
    rw [← dist_eq_norm] at hnorm; exact hnorm.trans_lt (by simpa only [coe_coe] using hvw)
  have h2 : ‖(A.landweberErrorOp ^ k) (A.adjoint z)‖ < ε / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (half_pos hε).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _)
      ((A.norm_landweberErrorOp_pow_adjoint_sq_le hA k z).trans_lt (hK k hk))
  calc ‖(A.landweberErrorOp ^ k) v‖
      ≤ ‖(A.landweberErrorOp ^ k) (v - A.adjoint z)‖ +
          ‖(A.landweberErrorOp ^ k) (A.adjoint z)‖ := by
        simpa only [← map_add, sub_add_cancel] using norm_add_le
          ((A.landweberErrorOp ^ k) (v - A.adjoint z)) ((A.landweberErrorOp ^ k) (A.adjoint z))
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

theorem tendsto_landweberErrorOp_pow (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1) (u : H₁) :
    Tendsto (fun k ↦ (A.landweberErrorOp ^ k) u) atTop
      (nhds ((LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)).starProjection u)) := by
  let K : Submodule ℝ H₁ := LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)
  have hdecomp : ∀ k : ℕ, (A.landweberErrorOp ^ k) u =
      K.starProjection u + (A.landweberErrorOp ^ k) (u - K.starProjection u) := fun k ↦ by
    calc (A.landweberErrorOp ^ k) u
        = (A.landweberErrorOp ^ k) (K.starProjection u + (u - K.starProjection u)) := by
          rw [add_sub_cancel]
      _ = K.starProjection u + (A.landweberErrorOp ^ k) (u - K.starProjection u) := by
          rw [map_add, A.landweberErrorOp_pow_eq_self_of_mem_ker (K.starProjection_apply_mem u) k]
  simp_rw [hdecomp]
  simpa only [add_zero] using tendsto_const_nhds.add
    (A.tendsto_landweberErrorOp_pow_of_mem_orthogonal_ker hA
      (K.sub_starProjection_mem_orthogonal u))

/-- Strong convergence of Landweber iteration in exact data (`y = y₀ + A x_star`, `‖A‖ ≤ 1`) to
`x_star + (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)).starProjection (x₀ - x_star)`. -/
theorem tendsto_landweberIter (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1) (y₀ : H₂) (x₀ x_star : H₁) :
    Tendsto (A.landweberIter y₀ (y₀ + A x_star) x₀) atTop
      (nhds (x_star + (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)).starProjection (x₀ - x_star))) := by
  have heq : A.landweberIter y₀ (y₀ + A x_star) x₀ =
      fun k ↦ x_star + (A.landweberErrorOp ^ k) (x₀ - x_star) := by
    ext k; rw [← A.landweberIter_sub_exact y₀ x₀ x_star k, add_sub_cancel]
  rw [heq]; exact tendsto_const_nhds.add (A.tendsto_landweberErrorOp_pow hA (x₀ - x_star))

end ExactConvergence

/-! ### 3. Morozov Discrepancy Principle and Regularization Convergence -/

section Morozov

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Perturbed-data step error decrease for `‖A‖ ≤ 1` when `‖yδ - (y₀ + A x)‖ ≥ λ * δ` (`λ > 2`). -/
theorem norm_landweberStep_sub_sq_add_le (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1) {y₀ yδ : H₂}
    {x_star x : H₁} {δ lam : ℝ} (hyδ : ‖yδ - (y₀ + A x_star)‖ ≤ δ) (hlam : 2 < lam)
    (hres : lam * δ ≤ ‖yδ - (y₀ + A x)‖) :
    ‖A.landweberStep y₀ yδ x - x_star‖ ^ 2 + (1 - 2 / lam) * ‖yδ - (y₀ + A x)‖ ^ 2 ≤
      ‖x - x_star‖ ^ 2 := by
  set r := yδ - (y₀ + A x); set η := yδ - (y₀ + A x_star); set e := x - x_star
  have hAe : A e = η - r := by simp only [e, η, r, map_sub]; abel
  have he_next : A.landweberStep y₀ yδ x - x_star = e + A.adjoint r := by
    rw [landweberStep_def]; simp only [e, r]; abel
  have hadj_sq : ‖A.adjoint r‖ ^ 2 ≤ ‖r‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_adjoint_apply_le hA r)
  have hcross : 2 * ⟪η, r⟫_ℝ ≤ (2 / lam) * ‖r‖ ^ 2 := by
    have hcs : ⟪η, r⟫_ℝ ≤ ‖η‖ * ‖r‖ := (abs_le.mp (abs_real_inner_le_norm η r)).2
    have hη : ‖η‖ * ‖r‖ ≤ δ * ‖r‖ := by gcongr
    have hδr : δ * ‖r‖ ≤ ‖r‖ ^ 2 / lam := (le_div_iff₀ (by linarith)).mpr
      (calc δ * ‖r‖ * lam = lam * δ * ‖r‖ := by ring
        _ ≤ ‖r‖ * ‖r‖ := mul_le_mul_of_nonneg_right hres (norm_nonneg r)
        _ = ‖r‖ ^ 2 := (sq ‖r‖).symm)
    linarith [show 2 * (‖r‖ ^ 2 / lam) = (2 / lam) * ‖r‖ ^ 2 by ring]
  rw [he_next, norm_add_sq_real, adjoint_inner_right, hAe, inner_sub_left,
    real_inner_self_eq_norm_sq]; linarith

/-- Perturbed-data iterate error decrease along `landweberIter` for `λ > 2`. -/
theorem norm_landweberIter_succ_sub_sq_add_le (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1) {y₀ yδ : H₂}
    {x_star : H₁} (x₀ : H₁) {δ lam : ℝ} (hyδ : ‖yδ - (y₀ + A x_star)‖ ≤ δ) (hlam : 2 < lam)
    {k : ℕ} (hres : lam * δ ≤ ‖yδ - (y₀ + A (A.landweberIter y₀ yδ x₀ k))‖) :
    ‖A.landweberIter y₀ yδ x₀ (k + 1) - x_star‖ ^ 2 +
        (1 - 2 / lam) * ‖yδ - (y₀ + A (A.landweberIter y₀ yδ x₀ k))‖ ^ 2 ≤
      ‖A.landweberIter y₀ yδ x₀ k - x_star‖ ^ 2 := by
  rw [landweberIter_succ]; exact A.norm_landweberStep_sub_sq_add_le hA hyδ hlam hres

/-- Morozov discrepancy stopping index: the least `k : ℕ` with `‖yδ - (y₀ + A x_k^δ)‖ < τ`
(totalized to `0` when no such index exists). -/
noncomputable def morozovStop (A : H₁ →L[ℝ] H₂) (y₀ yδ : H₂) (x₀ : H₁) (τ : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ‖yδ - (y₀ + A (A.landweberIter y₀ yδ x₀ k))‖ < τ
    then Nat.find h else 0

private theorem abs_sub_norm_affineResidual_le (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    {y₀ yδ : H₂} {x_star : H₁} (x₀ : H₁) {δ : ℝ} (hyδ : ‖yδ - (y₀ + A x_star)‖ ≤ δ) (k : ℕ) :
    |‖yδ - (y₀ + A (A.landweberIter y₀ yδ x₀ k))‖ -
        ‖A (A.landweberIter y₀ (y₀ + A x_star) x₀ k - x_star)‖| ≤ δ := by
  have hnorm_adj : ‖A.adjoint.landweberErrorOp ^ k‖ ≤ 1 :=
    A.adjoint.opNorm_landweberErrorOp_pow_le_one
      (by simpa only [LinearIsometryEquiv.norm_map] using hA) k
  rw [show A (A.landweberIter y₀ (y₀ + A x_star) x₀ k - x_star) =
    -((y₀ + A x_star) - (y₀ + A (A.landweberIter y₀ (y₀ + A x_star) x₀ k))) by rw [map_sub]; abel,
    norm_neg]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [affineResidual_landweberIter_eq, affineResidual_landweberIter_eq, ← map_sub,
    show yδ - (y₀ + A x₀) - (y₀ + A x_star - (y₀ + A x₀)) = yδ - (y₀ + A x_star) by abel]
  exact ((A.adjoint.landweberErrorOp ^ k).le_opNorm _).trans
    ((mul_le_mul hnorm_adj hyδ (norm_nonneg _) zero_le_one).trans_eq (one_mul δ))

/-- Existence of a finite Morozov stopping index for every `λ > 1` when `‖A‖ ≤ 1` and `δ > 0`. -/
theorem exists_norm_affineResidual_landweberIter_lt (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    {y₀ yδ : H₂} {x_star : H₁} (x₀ : H₁) {δ lam : ℝ} (hyδ : ‖yδ - (y₀ + A x_star)‖ ≤ δ)
    (hlam : 1 < lam) (hδ : 0 < δ) :
    ∃ k : ℕ, ‖yδ - (y₀ + A (A.landweberIter y₀ yδ x₀ k))‖ < lam * δ := by
  have hres0 := tendsto_zero_iff_norm_tendsto_zero.mp
    (A.tendsto_apply_landweberIter_sub_nhds_zero hA y₀ x₀ x_star)
  obtain ⟨k, hk⟩ := (hres0.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hlam) hδ))).exists
  have habs := abs_le.mp (A.abs_sub_norm_affineResidual_le hA x₀ hyδ k)
  exact ⟨k, by linarith⟩

theorem norm_affineResidual_landweberIter_morozovStop_lt (A : H₁ →L[ℝ] H₂)
    {y₀ yδ : H₂} {x₀ : H₁} {τ : ℝ}
    (hex : ∃ k : ℕ, ‖yδ - (y₀ + A (A.landweberIter y₀ yδ x₀ k))‖ < τ) :
    ‖yδ - (y₀ + A (A.landweberIter y₀ yδ x₀ (A.morozovStop y₀ yδ x₀ τ)))‖ < τ := by
  classical rw [morozovStop, dite_eq_left hex]; exact Nat.find_spec hex

theorem norm_affineResidual_landweberIter_morozovStop_lt_of_le (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    {y₀ yδ : H₂} {x_star : H₁} (x₀ : H₁) {δ lam : ℝ} (hyδ : ‖yδ - (y₀ + A x_star)‖ ≤ δ)
    (hlam : 1 < lam) (hδ : 0 < δ) :
    ‖yδ - (y₀ + A (A.landweberIter y₀ yδ x₀ (A.morozovStop y₀ yδ x₀ (lam * δ))))‖ < lam * δ :=
  A.norm_affineResidual_landweberIter_morozovStop_lt
    (A.exists_norm_affineResidual_landweberIter_lt hA x₀ hyδ hlam hδ)

theorem le_norm_affineResidual_landweberIter_of_lt_morozovStop (A : H₁ →L[ℝ] H₂)
    {y₀ yδ : H₂} {x₀ : H₁} {τ : ℝ} {k : ℕ} (hk : k < A.morozovStop y₀ yδ x₀ τ) :
    τ ≤ ‖yδ - (y₀ + A (A.landweberIter y₀ yδ x₀ k))‖ := by
  classical
  by_cases hex : ∃ m : ℕ, ‖yδ - (y₀ + A (A.landweberIter y₀ yδ x₀ m))‖ < τ
  · rw [morozovStop, dite_eq_left hex] at hk; exact not_lt.mp (Nat.find_min hex hk)
  · rw [morozovStop, dite_eq_right hex] at hk; exact (Nat.not_lt_zero k hk).elim

theorem morozovStop_le_of_lt (A : H₁ →L[ℝ] H₂) {y₀ yδ : H₂} {x₀ : H₁} {τ : ℝ} {k : ℕ}
    (hk : ‖yδ - (y₀ + A (A.landweberIter y₀ yδ x₀ k))‖ < τ) :
    A.morozovStop y₀ yδ x₀ τ ≤ k := by
  classical rw [morozovStop, dite_eq_left ⟨k, hk⟩]; exact Nat.find_min' ⟨k, hk⟩ hk

@[simp, grind =] theorem morozovStop_eq_zero_of_lt (A : H₁ →L[ℝ] H₂) {y₀ yδ : H₂} {x₀ : H₁}
    {τ : ℝ} (h0 : ‖yδ - (y₀ + A x₀)‖ < τ) : A.morozovStop y₀ yδ x₀ τ = 0 :=
  Nat.eq_zero_of_le_zero (A.morozovStop_le_of_lt (k := 0) (by simpa using h0))

theorem antitone_norm_landweberIter_sub_of_le_morozovStop (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    {y₀ yδ : H₂} {x_star : H₁} (x₀ : H₁) {δ lam : ℝ} (hyδ : ‖yδ - (y₀ + A x_star)‖ ≤ δ)
    (hlam : 2 < lam) {k m : ℕ} (hkm : k ≤ m)
    (hm : m ≤ A.morozovStop y₀ yδ x₀ (lam * δ)) :
    ‖A.landweberIter y₀ yδ x₀ m - x_star‖ ≤ ‖A.landweberIter y₀ yδ x₀ k - x_star‖ := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    have hm_lt : m < A.morozovStop y₀ yδ x₀ (lam * δ) := Nat.lt_of_succ_le hm
    have hstep := A.norm_landweberIter_succ_sub_sq_add_le hA x₀ hyδ hlam
      (A.le_norm_affineResidual_landweberIter_of_lt_morozovStop hm_lt)
    have h1 : 0 < 1 - 2 / lam := by rw [sub_pos, div_lt_one (by linarith)]; exact hlam
    have hcoeff : 0 ≤ (1 - 2 / lam) * ‖yδ - (y₀ + A (A.landweberIter y₀ yδ x₀ m))‖ ^ 2 := by
      positivity
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)).trans
      (ih (Nat.le_of_lt hm_lt))

private theorem landweberIter_exact_sub_min_mem_orthogonal_ker (A : H₁ →L[ℝ] H₂)
    (y₀ : H₂) (x_star x₀ : H₁) (k : ℕ) :
    A.landweberIter y₀ (y₀ + A x_star) x₀ k -
        (x_star + (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)).starProjection (x₀ - x_star)) ∈
      (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂))ᗮ := by
  let K : Submodule ℝ H₁ := LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)
  have hdecomp : (A.landweberErrorOp ^ k) (x₀ - x_star) - K.starProjection (x₀ - x_star) =
      (A.landweberErrorOp ^ k) ((x₀ - x_star) - K.starProjection (x₀ - x_star)) := by
    calc (A.landweberErrorOp ^ k) (x₀ - x_star) - K.starProjection (x₀ - x_star)
        = (A.landweberErrorOp ^ k) (K.starProjection (x₀ - x_star) +
            ((x₀ - x_star) - K.starProjection (x₀ - x_star))) -
            K.starProjection (x₀ - x_star) := by rw [add_sub_cancel]
      _ = (A.landweberErrorOp ^ k) ((x₀ - x_star) - K.starProjection (x₀ - x_star)) := by
          rw [map_add, A.landweberErrorOp_pow_eq_self_of_mem_ker (K.starProjection_apply_mem _) k,
            add_sub_cancel_left]
  rw [sub_add_eq_sub_sub, A.landweberIter_sub_exact y₀ x₀ x_star k, hdecomp]
  exact A.landweberErrorOp_pow_mem_orthogonal_ker (K.sub_starProjection_mem_orthogonal _) k

private theorem succ_le_morozovStop_of_lt_exact_residual (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    {y₀ yδ : H₂} {x₀ x_star : H₁} {δ lam : ℝ} (hyδ : ‖yδ - (y₀ + A x_star)‖ ≤ δ)
    (hlam : 1 < lam) (hδ : 0 < δ) {m : ℕ}
    (hm : (lam + 1) * δ < ‖A (A.landweberIter y₀ (y₀ + A x_star) x₀ m - x_star)‖) :
    m + 1 ≤ A.morozovStop y₀ yδ x₀ (lam * δ) := by
  by_contra hlt
  have hanti := A.antitone_norm_apply_landweberIter_sub hA y₀ x₀ x_star
    (Nat.le_of_lt_succ (Nat.lt_of_not_le hlt))
  have habs := abs_le.mp (A.abs_sub_norm_affineResidual_le hA x₀ hyδ
    (A.morozovStop y₀ yδ x₀ (lam * δ)))
  have hstop := A.norm_affineResidual_landweberIter_morozovStop_lt_of_le hA x₀ hyδ hlam hδ
  linarith

/-- Quantitative `ε-δ` convergence of Landweber iteration stopped by Morozov's discrepancy
principle for every `λ > 1` when `‖A‖ ≤ 1`. -/
theorem exists_delta_norm_landweberIter_morozovStop_sub_lt (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    (y₀ : H₂) (x₀ x_star : H₁) {lam : ℝ} (hlam : 1 < lam) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ yδ : H₂,
      ‖yδ - (y₀ + A x_star)‖ ≤ δ →
        ‖A.landweberIter y₀ yδ x₀ (A.morozovStop y₀ yδ x₀ (lam * δ)) -
            (x_star + (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)).starProjection (x₀ - x_star))‖ < ε := by
  intro ε hε
  let K : Submodule ℝ H₁ := LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)
  let x_min : H₁ := x_star + K.starProjection (x₀ - x_star)
  let x_ex : ℕ → H₁ := A.landweberIter y₀ (y₀ + A x_star) x₀
  let r_ex : ℕ → ℝ := fun k ↦ ‖A (x_ex k - x_star)‖
  have hAx_min : A x_min = A x_star := by
    have h0 : A (K.starProjection (x₀ - x_star)) = 0 := K.starProjection_apply_mem _
    change A (x_star + K.starProjection (x₀ - x_star)) = A x_star; rw [map_add, h0, add_zero]
  by_cases hzero : ∃ j : ℕ, r_ex j = 0
  · classical
    let j₀ := Nat.find hzero
    have hAx₀ : A (x_ex j₀ - x_min) = 0 := by
      rw [show A (x_ex j₀ - x_min) = A (x_ex j₀ - x_star) by rw [map_sub, map_sub, hAx_min]]
      exact norm_eq_zero.mp (Nat.find_spec hzero)
    have hx_j₀ : x_ex j₀ = x_min := by
      have hbot : x_ex j₀ - x_min ∈ (⊥ : Submodule ℝ H₁) := by
        rw [← K.orthogonal_disjoint.eq_bot]
        exact ⟨hAx₀, A.landweberIter_exact_sub_min_mem_orthogonal_ker y₀ x_star x₀ j₀⟩
      rw [Submodule.mem_bot] at hbot; exact sub_eq_zero.mp hbot
    rcases Nat.eq_zero_or_pos j₀ with hj0 | hj0_pos
    · refine ⟨1, zero_lt_one, fun δ hδ _ yδ hyδ ↦ ?_⟩
      have hx0_eq : x₀ = x_min := by rw [show x₀ = x_ex j₀ by rw [hj0]; rfl, hx_j₀]
      have hk0 : A.morozovStop y₀ yδ x₀ (lam * δ) = 0 := A.morozovStop_eq_zero_of_lt (by
        rw [show yδ - (y₀ + A x₀) = yδ - (y₀ + A x_star) by rw [hx0_eq, hAx_min]]
        exact hyδ.trans_lt ((lt_mul_iff_one_lt_left hδ).mpr hlam))
      have hx_stop : A.landweberIter y₀ yδ x₀ (A.morozovStop y₀ yδ x₀ (lam * δ)) = x_min := by
        rw [hk0, landweberIter_zero, hx0_eq]
      rw [hx_stop, sub_self, norm_zero]; exact hε
    · have hprev_pos : 0 < r_ex (j₀ - 1) := lt_of_le_of_ne (norm_nonneg _)
        (Ne.symm (Nat.find_min hzero (Nat.sub_lt hj0_pos zero_lt_one)))
      refine ⟨min (r_ex (j₀ - 1) / (lam + 1)) (ε / (Real.sqrt j₀ + 1)),
        lt_min (div_pos hprev_pos (by linarith)) (div_pos hε (by positivity)),
        fun δ hδ hδ_lt yδ hyδ ↦ ?_⟩
      have hδ1 : (lam + 1) * δ < r_ex (j₀ - 1) := by
        rw [mul_comm]; exact (lt_div_iff₀ (by linarith : 0 < lam + 1)).mp
          (hδ_lt.trans_le (min_le_left _ _))
      have hδ2 : δ < ε / (Real.sqrt j₀ + 1) := hδ_lt.trans_le (min_le_right _ _)
      have hj₀_le : j₀ ≤ A.morozovStop y₀ yδ x₀ (lam * δ) :=
        Nat.sub_add_cancel hj0_pos ▸ A.succ_le_morozovStop_of_lt_exact_residual hA hyδ hlam hδ hδ1
      have hle_j₀ : A.morozovStop y₀ yδ x₀ (lam * δ) ≤ j₀ := by
        refine A.morozovStop_le_of_lt ?_
        have habs := abs_le.mp (A.abs_sub_norm_affineResidual_le hA x₀ hyδ j₀)
        have hj₀_res : ‖A (A.landweberIter y₀ (y₀ + A x_star) x₀ j₀ - x_star)‖ = 0 :=
          Nat.find_spec hzero
        have hδ_mul : δ < lam * δ := (lt_mul_iff_one_lt_left hδ).mpr hlam
        linarith
      rw [le_antisymm hle_j₀ hj₀_le]; change ‖A.landweberIter y₀ yδ x₀ j₀ - x_min‖ < ε; rw [← hx_j₀]
      calc ‖A.landweberIter y₀ yδ x₀ j₀ - x_ex j₀‖
          ≤ Real.sqrt j₀ * δ := (A.norm_landweberIter_sub_landweberIter_le hA y₀ yδ
            (y₀ + A x_star) x₀ j₀).trans (mul_le_mul_of_nonneg_left hyδ (Real.sqrt_nonneg _))
        _ < Real.sqrt j₀ * (ε / (Real.sqrt j₀ + 1)) :=
            mul_lt_mul_of_pos_left hδ2 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj0_pos))
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg j₀]
  · push Not at hzero
    obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp (A.tendsto_landweberIter hA y₀ x₀ x_star)
      (ε / 2) (half_pos hε)
    have hsum := A.summable_norm_apply_landweberIter_sub_sq hA y₀ x₀ x_star
    obtain ⟨k_tail, hk_tail⟩ := Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat
      (((lam - 1) ^ 2 / 8) * ε ^ 2) (by positivity)
    let k₁ := max k₀ (max k_tail 1)
    have hr_pos : 0 < r_ex (2 * k₁) := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hzero (2 * k₁)))
    refine ⟨r_ex (2 * k₁) / (lam + 1), div_pos hr_pos (by linarith), fun δ hδ hδ_lt yδ hyδ ↦ ?_⟩
    have hδ_mul : (lam + 1) * δ < r_ex (2 * k₁) := by
      rw [mul_comm]; exact (lt_div_iff₀ (by linarith : 0 < lam + 1)).mp hδ_lt
    set k_stop := A.morozovStop y₀ yδ x₀ (lam * δ)
    have hk_ge : 2 * k₁ ≤ k_stop :=
      Nat.le_of_succ_le (A.succ_le_morozovStop_of_lt_exact_residual hA hyδ hlam hδ hδ_mul)
    have hk₁_le : k₁ ≤ k_stop := le_trans (by omega) hk_ge
    have happrox : ‖x_ex k_stop - x_min‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hk₀ k_stop ((le_max_left _ _).trans hk₁_le)
    have htail_sum : ∑ j ∈ Finset.Ico k₁ k_stop, r_ex j ^ 2 < ((lam - 1) ^ 2 / 8) * ε ^ 2 := by
      have hS := hk_tail k₁ ((le_max_left _ _).trans (le_max_right _ _))
      have hsum_eq : ∑ j ∈ Finset.Ico k₁ k_stop, r_ex j ^ 2 =
          (∑ j ∈ Finset.range k_stop, r_ex j ^ 2) - ∑ j ∈ Finset.range k₁, r_ex j ^ 2 := by
        rw [← Finset.sum_range_add_sum_Ico _ hk₁_le, add_sub_cancel_left]
      have h1 := hsum.sum_le_tsum (Finset.range k_stop) (fun _ _ ↦ sq_nonneg _)
      have h2 := hsum.sum_le_tsum (Finset.range k₁) (fun _ _ ↦ sq_nonneg _)
      rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hS; linarith
    have hlow_sum : ((k_stop - k₁ : ℕ) : ℝ) * ((lam - 1) * δ) ^ 2 ≤
        ∑ j ∈ Finset.Ico k₁ k_stop, r_ex j ^ 2 := by
      calc ((k_stop - k₁ : ℕ) : ℝ) * ((lam - 1) * δ) ^ 2
          = ∑ _j ∈ Finset.Ico k₁ k_stop, ((lam - 1) * δ) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Ico k₁ k_stop, r_ex j ^ 2 := Finset.sum_le_sum fun j hj ↦ by
            have hres_j := A.le_norm_affineResidual_landweberIter_of_lt_morozovStop
              (Finset.mem_Ico.mp hj).2
            have habs_j := abs_le.mp (A.abs_sub_norm_affineResidual_le hA x₀ hyδ j)
            exact (sq_le_sq₀ (mul_nonneg (sub_pos.mpr hlam).le hδ.le) (norm_nonneg _)).mpr
              (by change _ ≤ r_ex j; linarith)
    have hnoise : ‖A.landweberIter y₀ yδ x₀ k_stop - x_ex k_stop‖ < ε / 2 := by
      have hk_le2 : (k_stop : ℝ) ≤ 2 * ((k_stop - k₁ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k_stop ≤ 2 * (k_stop - k₁))
      have h1 : ((k_stop - k₁ : ℕ) : ℝ) * (lam - 1) ^ 2 * δ ^ 2 < ((lam - 1) ^ 2 / 8) * ε ^ 2 := by
        linarith [hlow_sum.trans_lt htail_sum,
          show ((k_stop - k₁ : ℕ) : ℝ) * ((lam - 1) * δ) ^ 2 =
            ((k_stop - k₁ : ℕ) : ℝ) * (lam - 1) ^ 2 * δ ^ 2 by ring]
      have h2 : ((k_stop - k₁ : ℕ) : ℝ) * δ ^ 2 < ε ^ 2 / 8 := by
        nlinarith [mul_inv_cancel₀ (sq_pos_of_pos (sub_pos.mpr hlam)).ne']
      have hk_delta_sq : (k_stop : ℝ) * δ ^ 2 < (ε / 2) ^ 2 :=
        (mul_le_mul_of_nonneg_right hk_le2 (sq_nonneg δ)).trans_lt (by linarith)
      have hrt : Real.sqrt k_stop * δ < ε / 2 := by
        rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hδ.le), ← Real.sqrt_sq (half_pos hε).le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)])
      exact ((A.norm_landweberIter_sub_landweberIter_le hA y₀ yδ (y₀ + A x_star) x₀ k_stop).trans
        (mul_le_mul_of_nonneg_left hyδ (Real.sqrt_nonneg _))).trans_lt hrt
    calc ‖A.landweberIter y₀ yδ x₀ k_stop - x_min‖
        ≤ ‖A.landweberIter y₀ yδ x₀ k_stop - x_ex k_stop‖ + ‖x_ex k_stop - x_min‖ := by
          simpa only [sub_add_sub_cancel] using
            norm_add_le (A.landweberIter y₀ yδ x₀ k_stop - x_ex k_stop) (x_ex k_stop - x_min)
      _ < ε / 2 + ε / 2 := add_lt_add hnoise happrox
      _ = ε := add_halves ε

/-- Regularization convergence of Morozov's discrepancy principle along `𝓝[>] 0` for every
`λ > 1` when `‖A‖ ≤ 1`. -/
theorem tendsto_landweberIter_morozovStop (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    (y₀ : H₂) (x₀ x_star : H₁) {lam : ℝ} (hlam : 1 < lam) {yδ : ℝ → H₂}
    (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - (y₀ + A x_star)‖ ≤ δ) :
    Tendsto (fun δ ↦ A.landweberIter y₀ (yδ δ) x₀ (A.morozovStop y₀ (yδ δ) x₀ (lam * δ)))
      (𝓝[>] 0)
      (nhds (x_star + (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)).starProjection (x₀ - x_star))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀, hbound⟩ :=
    A.exists_delta_norm_landweberIter_morozovStop_sub_lt hA y₀ x₀ x_star hlam ε hε
  filter_upwards [hyδ, Ioo_mem_nhdsGT hδ₀] with δ hnoise ⟨hδ_pos, hδ_lt⟩
  rw [dist_eq_norm]; exact hbound δ hδ_pos hδ_lt (yδ δ) hnoise

end Morozov

/-! ### 4. Spectral Interpolation and Hölder Convergence Rates -/

section HolderRates

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private theorem one_sub_pow_mul_rpow_le {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs : 0 < s) (m : ℕ) :
    (1 - t) ^ m * t ^ s ≤ (s + 1) ^ s * ((m : ℝ) + 1) ^ (-s) := by
  have h1mt0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using (Real.rpow_le_one ht0 ht1 hs.le).trans (Real.one_le_rpow (by linarith) hs.le)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let u := (m : ℝ) * t
  have hu0 : 0 ≤ u := mul_nonneg hm_pos.le ht0
  have hexp_1mt : (1 - t) ^ m ≤ Real.exp (-u) :=
    (pow_le_pow_left₀ h1mt0 (show 1 - t ≤ Real.exp (-t) by linarith [Real.add_one_le_exp (-t)])
      m).trans_eq (by rw [← Real.exp_natCast_mul]; congr 1; simp only [u]; ring)
  have hlin : u / s ≤ Real.exp (u / s - 1) := by linarith [Real.add_one_le_exp (u / s - 1)]
  have hrpow : (u / s) ^ s ≤ Real.exp (u - s) :=
    (Real.rpow_le_rpow (div_nonneg hu0 hs.le) hlin hs.le).trans_eq
      (by rw [← Real.exp_mul, show (u / s - 1) * s = u - s by field_simp])
  rw [Real.div_rpow hu0 hs.le, Real.exp_sub,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hs s) (Real.exp_pos s)] at hrpow
  have hu : u ^ s * Real.exp (-u) ≤ (s / Real.exp 1) ^ s := by
    rw [Real.exp_neg, Real.div_rpow hs.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) (Real.exp_pos s)]
    exact hrpow.trans_eq (mul_comm _ _)
  have h2e : (2 : ℝ) * s / Real.exp 1 ≤ s + 1 := by
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    linarith [div_le_of_le_mul₀ (Real.exp_pos 1).le hs.le (by nlinarith : 2 * s ≤ s * Real.exp 1)]
  have hm_rpow : (2 * (m : ℝ)) ^ (-s) ≤ ((m : ℝ) + 1) ^ (-s) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity) s)
      (Real.rpow_pos_of_pos (by positivity) s)).mpr
      (Real.rpow_le_rpow (by positivity) (by linarith) hs.le)
  calc (1 - t) ^ m * t ^ s
      ≤ Real.exp (-u) * t ^ s := mul_le_mul_of_nonneg_right hexp_1mt (Real.rpow_nonneg ht0 s)
    _ = u ^ s * Real.exp (-u) * (m : ℝ) ^ (-s) := by
        rw [show u = (m : ℝ) * t from rfl, Real.mul_rpow hm_pos.le ht0, Real.rpow_neg hm_pos.le]
        have hms : (m : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hm_pos s).ne'; field_simp
    _ ≤ (s / Real.exp 1) ^ s * (m : ℝ) ^ (-s) := by gcongr
    _ = (2 * s / Real.exp 1) ^ s * (2 * (m : ℝ)) ^ (-s) := by
        rw [show (2 * s / Real.exp 1 : ℝ) = 2 * (s / Real.exp 1) by ring,
          Real.mul_rpow zero_le_two (div_nonneg hs.le (Real.exp_pos 1).le),
          Real.mul_rpow zero_le_two hm_pos.le, Real.rpow_neg zero_le_two]
        have h2s : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two s).ne'; field_simp
    _ ≤ (s + 1) ^ s * ((m : ℝ) + 1) ^ (-s) := by gcongr

private theorem gramOp_rpow_add (A : H₁ →L[ℝ] H₂) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    A.gramOp ^ s₁ * A.gramOp ^ s₂ = A.gramOp ^ (s₁ + s₂) := by
  have hT := A.nonneg_gramOp
  have hc₁ : ContinuousOn (fun t : ℝ ↦ t ^ s₁) (spectrum ℝ A.gramOp) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hs₁.le
  have hc₂ : ContinuousOn (fun t : ℝ ↦ t ^ s₂) (spectrum ℝ A.gramOp) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hs₂.le
  rw [CFC.rpow_eq_cfc_real hT, CFC.rpow_eq_cfc_real hT, CFC.rpow_eq_cfc_real hT,
    ← cfc_mul _ _ A.gramOp hc₁ hc₂]
  exact cfc_congr fun t ht ↦ (Real.rpow_add' (spectrum_nonneg_of_nonneg hT ht) (by positivity)).symm

/-- Spectral operator-norm bound `‖(1 - A^* A)^k ∘L (A^* A)^s‖ ≤ (s + 1)^s (k + 1)^(-s)` for
`‖A‖ ≤ 1` and `s > 0`. -/
theorem opNorm_landweberErrorOp_pow_comp_gramOp_rpow_le (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ‖(A.landweberErrorOp ^ k) ∘L (A.gramOp ^ s)‖ ≤ (s + 1) ^ s * ((k : ℝ) + 1) ^ (-s) := by
  have hT := A.nonneg_gramOp
  have hcs : ContinuousOn (fun t : ℝ ↦ t ^ s) (spectrum ℝ A.gramOp) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hs.le
  have hcomp : (A.landweberErrorOp ^ k) ∘L (A.gramOp ^ s) =
      cfc (fun t : ℝ ↦ (1 - t) ^ k * t ^ s) A.gramOp := by
    change (A.landweberErrorOp ^ k) * (A.gramOp ^ s) = _
    rw [A.landweberErrorOp_pow_eq_cfc k, CFC.rpow_eq_cfc_real hT, ← cfc_mul _ _ A.gramOp
      (by fun_prop) hcs]
  rw [hcomp]
  refine norm_cfc_le (by positivity) fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hT ht
  have ht1 : t ≤ 1 := (CFC.le_one_iff (R := ℝ) A.gramOp A.isSelfAdjoint_gramOp).mp
    (A.gramOp_le_one_of_opNorm_le_one hA) t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht1) k)
    (Real.rpow_nonneg ht0 s))]
  exact one_sub_pow_mul_rpow_le ht0 ht1 hs k

private theorem norm_apply_eq_norm_gramOp_rpow_half (A : H₁ →L[ℝ] H₂) (v : H₁) :
    ‖A v‖ = ‖(A.gramOp ^ (1 / 2 : ℝ)) v‖ := by
  have hsa : IsSelfAdjoint (A.gramOp ^ (1 / 2 : ℝ)) :=
    (nonneg_iff_isPositive.mp (CFC.rpow_nonneg (a := A.gramOp) (y := 1 / 2))).isSelfAdjoint
  have hmul : A.gramOp ^ (1 / 2 : ℝ) * A.gramOp ^ (1 / 2 : ℝ) = A.gramOp := by
    rw [A.gramOp_rpow_add (by norm_num) (by norm_num), add_halves,
      CFC.rpow_one A.gramOp A.nonneg_gramOp]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  calc ‖A v‖ ^ 2 = ⟪A v, A v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪v, A.gramOp v⟫_ℝ := by rw [← adjoint_inner_right]; rfl
    _ = ⟪v, (A.gramOp ^ (1 / 2 : ℝ)) ((A.gramOp ^ (1 / 2 : ℝ)) v)⟫_ℝ := by
        rw [← mul_apply_eq_comp, hmul]
    _ = ⟪(A.gramOp ^ (1 / 2 : ℝ)) v, (A.gramOp ^ (1 / 2 : ℝ)) v⟫_ℝ := by
        nth_rw 1 [← hsa.adjoint_eq]; rw [adjoint_inner_right]
    _ = ‖(A.gramOp ^ (1 / 2 : ℝ)) v‖ ^ 2 := real_inner_self_eq_norm_sq _

private theorem landweberErrorOp_pow_comm_gramOp_rpow (A : H₁ →L[ℝ] H₂) (k : ℕ) {s : ℝ}
    (hs : 0 < s) :
    (A.landweberErrorOp ^ k) * (A.gramOp ^ s) = (A.gramOp ^ s) * (A.landweberErrorOp ^ k) := by
  have hcs : ContinuousOn (fun t : ℝ ↦ t ^ s) (spectrum ℝ A.gramOp) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hs.le
  rw [A.landweberErrorOp_pow_eq_cfc k, CFC.rpow_eq_cfc_real A.nonneg_gramOp,
    ← cfc_mul _ _ A.gramOp (by fun_prop) hcs, ← cfc_mul _ _ A.gramOp hcs (by fun_prop)]
  exact cfc_congr fun _ _ ↦ mul_comm _ _

/-- Exact-data Hölder error decay rate `O((k + 1)^(-μ))` under the source condition
`x₀ - x_star = (A.gramOp ^ μ) ω`. -/
theorem norm_landweberIter_sub_le_of_source (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    (y₀ : H₂) {x₀ x_star ω : H₁} {μ : ℝ} (hμ : 0 < μ) (hsrc : x₀ - x_star = (A.gramOp ^ μ) ω)
    (k : ℕ) :
    ‖A.landweberIter y₀ (y₀ + A x_star) x₀ k - x_star‖ ≤
      (μ + 1) ^ μ * ((k : ℝ) + 1) ^ (-μ) * ‖ω‖ := by
  rw [A.landweberIter_sub_exact y₀ x₀ x_star k, hsrc, ← mul_apply_eq_comp]
  exact (((A.landweberErrorOp ^ k) ∘L (A.gramOp ^ μ)).le_opNorm ω).trans
    (mul_le_mul_of_nonneg_right (A.opNorm_landweberErrorOp_pow_comp_gramOp_rpow_le hA hμ k)
      (norm_nonneg ω))

/-- Exact-data Hölder residual decay rate `O((k + 1)^(-(μ + 1/2)))` under the source condition
`x₀ - x_star = (A.gramOp ^ μ) ω`. -/
theorem norm_apply_landweberIter_sub_le_of_source (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    (y₀ : H₂) {x₀ x_star ω : H₁} {μ : ℝ} (hμ : 0 < μ) (hsrc : x₀ - x_star = (A.gramOp ^ μ) ω)
    (k : ℕ) :
    ‖A (A.landweberIter y₀ (y₀ + A x_star) x₀ k - x_star)‖ ≤
      (μ + 3 / 2) ^ (μ + 1 / 2) * ((k : ℝ) + 1) ^ (-(μ + 1 / 2)) * ‖ω‖ := by
  rw [A.landweberIter_sub_exact y₀ x₀ x_star k, hsrc, A.norm_apply_eq_norm_gramOp_rpow_half,
    ← mul_apply_eq_comp,
    ← A.landweberErrorOp_pow_comm_gramOp_rpow k (by norm_num : (0 : ℝ) < 1 / 2),
    ← mul_apply_eq_comp, mul_assoc, A.gramOp_rpow_add (by norm_num) hμ, add_comm (1 / 2 : ℝ) μ,
    mul_apply_eq_comp]
  refine (((A.landweberErrorOp ^ k) ∘L (A.gramOp ^ (μ + 1 / 2))).le_opNorm ω).trans ?_
  simpa only [show μ + 1 / 2 + 1 = μ + 3 / 2 by ring] using mul_le_mul_of_nonneg_right
    (A.opNorm_landweberErrorOp_pow_comp_gramOp_rpow_le hA (by positivity : 0 < μ + 1 / 2) k)
    (norm_nonneg ω)

/-- Hilbert-space spectral interpolation inequality for `A.gramOp ^ μ`:
`‖(A.gramOp ^ μ) u‖ ≤ ‖u‖ ^ (1 / (2μ + 1)) * ‖A ((A.gramOp ^ μ) u)‖ ^ (2μ / (2μ + 1))`. -/
theorem norm_gramOp_rpow_le_interpolation (A : H₁ →L[ℝ] H₂) {μ : ℝ} (hμ : 0 < μ) (u : H₁) :
    ‖(A.gramOp ^ μ) u‖ ≤
      ‖u‖ ^ (1 / (2 * μ + 1)) * ‖A ((A.gramOp ^ μ) u)‖ ^ (2 * μ / (2 * μ + 1)) := by
  let T := A.gramOp; set v := (T ^ μ) u
  have hT := A.nonneg_gramOp; have hsaT := A.isSelfAdjoint_gramOp
  have hsa_μ : IsSelfAdjoint (T ^ μ) :=
    (nonneg_iff_isPositive.mp (CFC.rpow_nonneg (a := T) (y := μ))).isSelfAdjoint
  have hv_sq : ‖v‖ ^ 2 = ⟪u, (T ^ (2 * μ)) u⟫_ℝ := by
    calc ‖v‖ ^ 2 = ⟪(T ^ μ) u, (T ^ μ) u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪u, (T ^ (2 * μ)) u⟫_ℝ := by
          nth_rw 1 [← hsa_μ.adjoint_eq]; rw [adjoint_inner_left, ← mul_apply_eq_comp,
            A.gramOp_rpow_add hμ hμ, two_mul]
  have hAv_sq : ‖A v‖ ^ 2 = ⟪u, (T ^ (2 * μ + 1)) u⟫_ℝ := by
    have hmul : T ^ μ * T * T ^ μ = T ^ (2 * μ + 1) := by
      nth_rw 2 [← CFC.rpow_one T hT]
      rw [A.gramOp_rpow_add hμ zero_lt_one, A.gramOp_rpow_add (by positivity) hμ]
      congr 1; ring
    calc ‖A v‖ ^ 2 = ⟪(T ^ μ) u, T ((T ^ μ) u)⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_right]; rfl
      _ = ⟪u, (T ^ (2 * μ + 1)) u⟫_ℝ := by
          nth_rw 1 [← hsa_μ.adjoint_eq]
          rw [adjoint_inner_left, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hmul]
  have hw : 1 / (2 * μ + 1) + 2 * μ / (2 * μ + 1) = 1 := by field_simp; ring
  have hyoung : ∀ r : ℝ, 0 < r → ‖v‖ ^ 2 ≤
      (1 / (2 * μ + 1)) * r ^ (2 * μ) * ‖u‖ ^ 2 + (2 * μ / (2 * μ + 1)) * r⁻¹ * ‖A v‖ ^ 2 := by
    intro r hr
    have hc2μ : ContinuousOn (fun t : ℝ ↦ t ^ (2 * μ)) (spectrum ℝ T) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)
    have hc2μ1 : ContinuousOn (fun t : ℝ ↦ t ^ (2 * μ + 1)) (spectrum ℝ T) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)
    have hop_cfc : cfc (fun t : ℝ ↦ t ^ (2 * μ)) T ≤
        cfc (fun t : ℝ ↦ (1 / (2 * μ + 1)) * r ^ (2 * μ) +
          ((2 * μ / (2 * μ + 1)) * r⁻¹) * t ^ (2 * μ + 1)) T := by
      refine cfc_mono (fun t ht ↦ ?_) hc2μ (continuousOn_const.add (continuousOn_const.mul hc2μ1))
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hT ht
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
        (Real.rpow_nonneg hr.le (2 * μ))
        (mul_nonneg (inv_nonneg.mpr hr.le) (Real.rpow_nonneg ht0 (2 * μ + 1))) hw
      have hgm_lhs : (r ^ (2 * μ)) ^ (1 / (2 * μ + 1)) *
          (r⁻¹ * t ^ (2 * μ + 1)) ^ (2 * μ / (2 * μ + 1)) = t ^ (2 * μ) := by
        rw [Real.mul_rpow (inv_nonneg.mpr hr.le) (Real.rpow_nonneg ht0 (2 * μ + 1)),
          Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le,
          ← Real.rpow_mul ht0, ← mul_assoc, ← Real.rpow_add hr,
          show 2 * μ * (1 / (2 * μ + 1)) + -(2 * μ / (2 * μ + 1)) = 0 by ring, Real.rpow_zero,
          one_mul, show (2 * μ + 1) * (2 * μ / (2 * μ + 1)) = 2 * μ by field_simp]
      linarith
    have hop_rpow : T ^ (2 * μ) ≤ algebraMap ℝ (H₁ →L[ℝ] H₁) ((1 / (2 * μ + 1)) * r ^ (2 * μ)) +
        ((2 * μ / (2 * μ + 1)) * r⁻¹) • (T ^ (2 * μ + 1)) := by
      rw [CFC.rpow_eq_cfc_real hT, CFC.rpow_eq_cfc_real hT,
        ← cfc_const_mul ((2 * μ / (2 * μ + 1)) * r⁻¹) _ T hc2μ1]
      exact (cfc_const_add ((1 / (2 * μ + 1)) * r ^ (2 * μ)) _ T
        (continuousOn_const.mul hc2μ1) hsaT) ▸ hop_cfc
    rw [hv_sq]; refine (inner_le_inner_of_le hop_rpow u).trans_eq ?_
    simp only [add_apply, smul_apply, Algebra.algebraMap_eq_smul_one, one_apply_eq_self,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hAv_sq]
  by_cases hu : u = 0
  · subst hu; rw [show v = 0 from map_zero _, norm_zero]; positivity
  by_cases hAv : A v = 0
  · have hv0 : v = 0 := by
      by_contra hv_ne
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
      have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
      let r : ℝ := (‖v‖ ^ 2 / (2 * (1 / (2 * μ + 1)) * ‖u‖ ^ 2)) ^ (1 / (2 * μ))
      have hy := hyoung r (Real.rpow_pos_of_pos (by positivity) _)
      have hr_pow : r ^ (2 * μ) = ‖v‖ ^ 2 / (2 * (1 / (2 * μ + 1)) * ‖u‖ ^ 2) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
      rw [hAv, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, hr_pow] at hy
      have h1 : (1 / (2 * μ + 1)) ≠ 0 := by positivity
      have h2 : ‖u‖ ^ 2 ≠ 0 := hu_pos.ne'
      linarith [show (1 / (2 * μ + 1)) * (‖v‖ ^ 2 / (2 * (1 / (2 * μ + 1)) * ‖u‖ ^ 2)) *
        ‖u‖ ^ 2 = ‖v‖ ^ 2 / 2 by field_simp]
    rw [hv0, norm_zero]; positivity
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hAv_pos : 0 < ‖A v‖ := norm_pos_iff.mpr hAv
  let r : ℝ := (‖A v‖ / ‖u‖) ^ (2 / (2 * μ + 1))
  have hy := hyoung r (Real.rpow_pos_of_pos (div_pos hAv_pos hu_pos) _)
  have hr_left : r ^ (2 * μ) * ‖u‖ ^ 2 =
      ‖u‖ ^ (2 / (2 * μ + 1)) * ‖A v‖ ^ (4 * μ / (2 * μ + 1)) := by
    rw [← Real.rpow_mul (div_nonneg hAv_pos.le hu_pos.le), Real.div_rpow hAv_pos.le hu_pos.le,
      show 2 / (2 * μ + 1) * (2 * μ) = 4 * μ / (2 * μ + 1) by ring, div_eq_mul_inv,
      ← Real.rpow_neg hu_pos.le, show ‖u‖ ^ 2 = ‖u‖ ^ (2 : ℝ) by norm_cast]
    calc ‖A v‖ ^ (4 * μ / (2 * μ + 1)) * ‖u‖ ^ (-(4 * μ / (2 * μ + 1))) * ‖u‖ ^ (2 : ℝ)
        = (‖u‖ ^ (-(4 * μ / (2 * μ + 1))) * ‖u‖ ^ (2 : ℝ)) * ‖A v‖ ^ (4 * μ / (2 * μ + 1)) := by
          ring
      _ = ‖u‖ ^ (2 / (2 * μ + 1)) * ‖A v‖ ^ (4 * μ / (2 * μ + 1)) := by
          rw [← Real.rpow_add hu_pos]; congr 2; field_simp; ring
  have hr_right : r⁻¹ * ‖A v‖ ^ 2 =
      ‖u‖ ^ (2 / (2 * μ + 1)) * ‖A v‖ ^ (4 * μ / (2 * μ + 1)) := by
    rw [← Real.inv_rpow (div_nonneg hAv_pos.le hu_pos.le), inv_div,
      Real.div_rpow hu_pos.le hAv_pos.le, div_eq_mul_inv, ← Real.rpow_neg hAv_pos.le,
      show ‖A v‖ ^ 2 = ‖A v‖ ^ (2 : ℝ) by norm_cast, mul_assoc, ← Real.rpow_add hAv_pos,
      show -(2 / (2 * μ + 1)) + 2 = 4 * μ / (2 * μ + 1) by field_simp; ring]
  have hsq_le : ‖v‖ ^ 2 ≤ ‖u‖ ^ (2 / (2 * μ + 1)) * ‖A v‖ ^ (4 * μ / (2 * μ + 1)) := by
    linarith [show (1 / (2 * μ + 1)) * (r ^ (2 * μ) * ‖u‖ ^ 2) +
      (2 * μ / (2 * μ + 1)) * (r⁻¹ * ‖A v‖ ^ 2) =
      ‖u‖ ^ (2 / (2 * μ + 1)) * ‖A v‖ ^ (4 * μ / (2 * μ + 1)) by
      rw [hr_left, hr_right, ← add_mul, hw, one_mul]]
  rw [← Real.sqrt_sq (norm_nonneg v),
    ← Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg hAv_pos.le _))]
  refine Real.sqrt_le_sqrt (hsq_le.trans_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast (‖u‖ ^ _), ← Real.rpow_natCast (‖A v‖ ^ _),
    ← Real.rpow_mul hu_pos.le, ← Real.rpow_mul hAv_pos.le]
  congr 2 <;> push_cast <;> ring

/-- Optimal Hölder convergence rate `O(δ^(2μ/(2μ+1)))` for Landweber iteration stopped by
Morozov's discrepancy principle under `x₀ - x_star = (A.gramOp ^ μ) ω` (`μ > 0`) for every
`λ > 1`. -/
theorem norm_landweberIter_morozovStop_sub_le_of_source (A : H₁ →L[ℝ] H₂) (hA : ‖A‖ ≤ 1)
    {y₀ yδ : H₂} {x₀ x_star ω : H₁} {μ δ lam : ℝ} (hμ : 0 < μ)
    (hsrc : x₀ - x_star = (A.gramOp ^ μ) ω) (hlam : 1 < lam) (hδ : 0 < δ)
    (hyδ : ‖yδ - (y₀ + A x_star)‖ ≤ δ) :
    ‖A.landweberIter y₀ yδ x₀ (A.morozovStop y₀ yδ x₀ (lam * δ)) - x_star‖ ≤
      ((lam + 1) ^ (2 * μ / (2 * μ + 1)) +
          Real.sqrt (μ + 3 / 2) / (lam - 1) ^ (1 / (2 * μ + 1))) *
        ‖ω‖ ^ (1 / (2 * μ + 1)) * δ ^ (2 * μ / (2 * μ + 1)) := by
  set k_stop := A.morozovStop y₀ yδ x₀ (lam * δ)
  let x_ex := A.landweberIter y₀ (y₀ + A x_star) x₀
  have happrox : ‖x_ex k_stop - x_star‖ ≤
      (lam + 1) ^ (2 * μ / (2 * μ + 1)) * ‖ω‖ ^ (1 / (2 * μ + 1)) *
        δ ^ (2 * μ / (2 * μ + 1)) := by
    let u := (A.landweberErrorOp ^ k_stop) ω
    have hex_eq : x_ex k_stop - x_star = (A.gramOp ^ μ) u := by
      simp only [x_ex, u, A.landweberIter_sub_exact y₀ x₀ x_star k_stop, hsrc, ← mul_apply_eq_comp,
        A.landweberErrorOp_pow_comm_gramOp_rpow k_stop hμ]
    have hu_le : ‖u‖ ≤ ‖ω‖ := ((A.landweberErrorOp ^ k_stop).le_opNorm ω).trans
      (mul_le_of_le_one_left (norm_nonneg ω) (A.opNorm_landweberErrorOp_pow_le_one hA _))
    have hres_le : ‖A (x_ex k_stop - x_star)‖ ≤ (lam + 1) * δ := by
      have habs := abs_le.mp (A.abs_sub_norm_affineResidual_le hA x₀ hyδ k_stop)
      have h2 := A.norm_affineResidual_landweberIter_morozovStop_lt_of_le hA x₀ hyδ hlam hδ
      change ‖yδ - (y₀ + A (A.landweberIter y₀ yδ x₀ k_stop))‖ < lam * δ at h2; linarith
    have hinterp := A.norm_gramOp_rpow_le_interpolation hμ u
    rw [← hex_eq] at hinterp
    calc ‖x_ex k_stop - x_star‖
        ≤ ‖u‖ ^ (1 / (2 * μ + 1)) * ‖A (x_ex k_stop - x_star)‖ ^ (2 * μ / (2 * μ + 1)) := hinterp
      _ ≤ ‖ω‖ ^ (1 / (2 * μ + 1)) * ((lam + 1) * δ) ^ (2 * μ / (2 * μ + 1)) := by gcongr
      _ = (lam + 1) ^ (2 * μ / (2 * μ + 1)) * ‖ω‖ ^ (1 / (2 * μ + 1)) *
            δ ^ (2 * μ / (2 * μ + 1)) := by rw [Real.mul_rpow (by linarith) hδ.le]; ring
  have hnoise : ‖A.landweberIter y₀ yδ x₀ k_stop - x_ex k_stop‖ ≤
      (Real.sqrt (μ + 3 / 2) / (lam - 1) ^ (1 / (2 * μ + 1))) *
        ‖ω‖ ^ (1 / (2 * μ + 1)) * δ ^ (2 * μ / (2 * μ + 1)) := by
    have hstab := (A.norm_landweberIter_sub_landweberIter_le hA y₀ yδ (y₀ + A x_star) x₀
      k_stop).trans (mul_le_mul_of_nonneg_left hyδ (Real.sqrt_nonneg _))
    have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam
    rcases Nat.eq_zero_or_pos k_stop with hk0 | hk_pos
    · exact hstab.trans (by simpa only [hk0, Nat.cast_zero, Real.sqrt_zero, zero_mul] using
        (by positivity : (0 : ℝ) ≤ (Real.sqrt (μ + 3 / 2) / (lam - 1) ^ (1 / (2 * μ + 1))) *
          ‖ω‖ ^ (1 / (2 * μ + 1)) * δ ^ (2 * μ / (2 * μ + 1))))
    have hmor := A.le_norm_affineResidual_landweberIter_of_lt_morozovStop
      (Nat.sub_lt hk_pos zero_lt_one)
    have habs := abs_le.mp (A.abs_sub_norm_affineResidual_le hA x₀ hyδ (k_stop - 1))
    have hdecay := A.norm_apply_landweberIter_sub_le_of_source hA y₀ hμ hsrc (k_stop - 1)
    rw [show ((k_stop - 1 : ℕ) : ℝ) + 1 = k_stop by exact_mod_cast Nat.sub_add_cancel hk_pos]
      at hdecay
    have hk_r : (0 : ℝ) < k_stop := Nat.cast_pos.mpr hk_pos
    have hkpow_pos : 0 < (k_stop : ℝ) ^ (μ + 1 / 2) := Real.rpow_pos_of_pos hk_r _
    have hlow : (lam - 1) * δ ≤ (μ + 3 / 2) ^ (μ + 1 / 2) * (k_stop : ℝ) ^ (-(μ + 1 / 2)) *
        ‖ω‖ := by change ‖A (x_ex (k_stop - 1) - x_star)‖ ≤ _ at hdecay; linarith
    have hpow_k : (k_stop : ℝ) ^ (μ + 1 / 2) ≤
        ((μ + 3 / 2) ^ (μ + 1 / 2) / (lam - 1)) * (‖ω‖ / δ) := by
      rw [Real.rpow_neg hk_r.le, mul_assoc, mul_comm ((k_stop : ℝ) ^ _)⁻¹ ‖ω‖, ← mul_assoc,
        ← div_eq_mul_inv, le_div_iff₀ hkpow_pos] at hlow
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos hlam1 hδ)]; linarith
    have hsqrt_k : Real.sqrt k_stop ≤
        (Real.sqrt (μ + 3 / 2) / (lam - 1) ^ (1 / (2 * μ + 1))) *
          (‖ω‖ / δ) ^ (1 / (2 * μ + 1)) := by
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hk_r.le _) hpow_k
        (by positivity : (0 : ℝ) ≤ 1 / (2 * μ + 1))
      rw [← Real.rpow_mul hk_r.le, show (μ + 1 / 2) * (1 / (2 * μ + 1)) = 1 / 2 by field_simp,
        ← Real.sqrt_eq_rpow] at hrpow
      refine hrpow.trans_eq ?_
      rw [Real.mul_rpow (div_nonneg (Real.rpow_nonneg (by positivity) _) hlam1.le)
          (div_nonneg (norm_nonneg _) hδ.le),
        Real.div_rpow (Real.rpow_nonneg (by positivity) _) hlam1.le,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ μ + 3 / 2),
        show (μ + 1 / 2) * (1 / (2 * μ + 1)) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow]
    have hδ_pow : δ ^ (-(1 / (2 * μ + 1))) * δ = δ ^ (2 * μ / (2 * μ + 1)) := by
      conv_lhs => rhs; rw [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ]; congr 1; field_simp; ring
    refine hstab.trans ((mul_le_mul_of_nonneg_right hsqrt_k hδ.le).trans_eq ?_)
    rw [Real.div_rpow (norm_nonneg _) hδ.le, div_eq_mul_inv (‖ω‖ ^ _), ← Real.rpow_neg hδ.le,
      mul_assoc (Real.sqrt _ / _), mul_assoc (Real.sqrt _ / _), mul_assoc (‖ω‖ ^ _), hδ_pow]
  calc ‖A.landweberIter y₀ yδ x₀ k_stop - x_star‖
      ≤ ‖A.landweberIter y₀ yδ x₀ k_stop - x_ex k_stop‖ + ‖x_ex k_stop - x_star‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le (A.landweberIter y₀ yδ x₀ k_stop - x_ex k_stop) (x_ex k_stop - x_star)
    _ ≤ ((lam + 1) ^ (2 * μ / (2 * μ + 1)) +
          Real.sqrt (μ + 3 / 2) / (lam - 1) ^ (1 / (2 * μ + 1))) *
        ‖ω‖ ^ (1 / (2 * μ + 1)) * δ ^ (2 * μ / (2 * μ + 1)) := by
        linarith [add_le_add hnoise happrox]

/-- Every vector in the range of `A.gramOp ^ μ` (`μ > 0`) is orthogonal to `ker A`, so its
orthogonal projection onto `ker A` vanishes. -/
theorem starProjection_ker_gramOp_rpow_eq_zero (A : H₁ →L[ℝ] H₂) {μ : ℝ} (hμ : 0 < μ) (ω : H₁) :
    (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)).starProjection ((A.gramOp ^ μ) ω) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]; intro w hw
  have hTw : A.gramOp w = 0 := by
    have hAw : A w = 0 := hw; change A.adjoint (A w) = 0; rw [hAw, map_zero]
  have hsa : IsSelfAdjoint (A.gramOp ^ μ) :=
    (nonneg_iff_isPositive.mp (CFC.rpow_nonneg (a := A.gramOp) (y := μ))).isSelfAdjoint
  have hT := A.nonneg_gramOp; have hsaT := A.isSelfAdjoint_gramOp
  have hnorm_sq : ‖(A.gramOp ^ μ) w‖ ^ 2 = ⟪w, (A.gramOp ^ (2 * μ)) w⟫_ℝ := by
    calc ‖(A.gramOp ^ μ) w‖ ^ 2 = ⟪(A.gramOp ^ μ) w, (A.gramOp ^ μ) w⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
      _ = ⟪w, (A.gramOp ^ (2 * μ)) w⟫_ℝ := by
          nth_rw 1 [← hsa.adjoint_eq]
          rw [adjoint_inner_left, ← mul_apply_eq_comp, A.gramOp_rpow_add hμ hμ, two_mul]
  have hδ_le : ∀ η > 0, ‖(A.gramOp ^ μ) w‖ ^ 2 ≤ η := fun η hη ↦ by
    let ε : ℝ := (η / (‖w‖ ^ 2 + 1)) ^ (1 / (2 * μ)); let M : ℝ := ‖A.gramOp‖ + 1
    have hε : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
    have hop_cfc : cfc (fun t : ℝ ↦ t ^ (2 * μ)) A.gramOp ≤
        cfc (fun t : ℝ ↦ ε ^ (2 * μ) + (M ^ (2 * μ) / ε) * t) A.gramOp := by
      refine cfc_mono (fun t ht ↦ ?_) (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hT ht
      have htM : t ≤ M := ((Real.le_norm_self t).trans
        (IsometricContinuousFunctionalCalculus.norm_spectrum_le A.gramOp ht hsaT)).trans
        (by linarith [norm_nonneg A.gramOp])
      by_cases hte : t ≤ ε
      · linarith [Real.rpow_le_rpow ht0 hte (by positivity : 0 ≤ 2 * μ),
          show 0 ≤ (M ^ (2 * μ) / ε) * t by positivity]
      · have h1 := Real.rpow_le_rpow ht0 htM (by positivity : 0 ≤ 2 * μ)
        have hMeps : 0 ≤ M ^ (2 * μ) / ε := div_nonneg (Real.rpow_nonneg (by positivity) _) hε.le
        have h2 : M ^ (2 * μ) ≤ (M ^ (2 * μ) / ε) * t :=
          (show M ^ (2 * μ) = (M ^ (2 * μ) / ε) * ε by field_simp).trans_le
            (mul_le_mul_of_nonneg_left (not_le.mp hte).le hMeps)
        linarith [Real.rpow_nonneg hε.le (2 * μ)]
    have hop_lin : (M ^ (2 * μ) / ε) • A.gramOp =
        cfc (fun t : ℝ ↦ (M ^ (2 * μ) / ε) * t) A.gramOp := by
      nth_rw 1 [← cfc_id' ℝ A.gramOp hsaT]
      exact (cfc_const_mul (M ^ (2 * μ) / ε) _ A.gramOp continuousOn_id).symm
    have hop_rpow : A.gramOp ^ (2 * μ) ≤
        algebraMap ℝ (H₁ →L[ℝ] H₁) (ε ^ (2 * μ)) + (M ^ (2 * μ) / ε) • A.gramOp := by
      rw [CFC.rpow_eq_cfc_real hT, hop_lin]
      exact (cfc_const_add (ε ^ (2 * μ)) _ A.gramOp
        (continuousOn_const.mul continuousOn_id) hsaT) ▸ hop_cfc
    have h1 : ‖(A.gramOp ^ μ) w‖ ^ 2 ≤ ε ^ (2 * μ) * ‖w‖ ^ 2 := by
      rw [hnorm_sq]; refine (inner_le_inner_of_le hop_rpow w).trans_eq ?_
      simp [Algebra.algebraMap_eq_smul_one, real_inner_smul_right, hTw]
    rw [show ε ^ (2 * μ) = η / (‖w‖ ^ 2 + 1) by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]] at h1
    exact h1.trans (calc (η / (‖w‖ ^ 2 + 1)) * ‖w‖ ^ 2
        ≤ (η / (‖w‖ ^ 2 + 1)) * (‖w‖ ^ 2 + 1) := by gcongr; linarith
      _ = η := div_mul_cancel₀ _ (by positivity))
  have hpow : (A.gramOp ^ μ) w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (le_of_forall_pos_le_add fun η hη ↦ by linarith [hδ_le η hη]) (sq_nonneg _)))
  rw [← hsa.adjoint_eq, adjoint_inner_right, hpow, inner_zero_left]

end HolderRates

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `ℝ` -/

section Witnesses

/-- Closed-form geometric error formula for `c • ContinuousLinearMap.id ℝ ℝ`. -/
theorem landweberIter_smul_id_real (c y₀ x_star x₀ : ℝ) (k : ℕ) :
    ((c • ContinuousLinearMap.id ℝ ℝ).landweberIter y₀ (y₀ + c * x_star) x₀ k) =
      x_star + (1 - c ^ 2) ^ k * (x₀ - x_star) := by
  have hadj : (c • ContinuousLinearMap.id ℝ ℝ).adjoint = c • ContinuousLinearMap.id ℝ ℝ :=
    ((eq_adjoint_iff _ _).mpr fun x y ↦ by simp; ring).symm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [landweberIter_succ, landweberStep_def, ih, hadj]
    simp only [smul_apply, id_apply, smul_eq_mul]; ring

/-- Positive convergence and Morozov discrepancy witness on `ℝ` (`A = (1/2) • id`, `‖A‖ ≤ 1`). -/
theorem real_half_id_landweber_witness :
    let A : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    ‖A‖ ≤ 1 ∧ A.IsNormalSolution 0 (1 / 2 : ℝ) 1 ∧
      (∀ k : ℕ, A.landweberIter 0 (1 / 2 : ℝ) 0 k = 1 - (3 / 4 : ℝ) ^ k) ∧
      Tendsto (A.landweberIter 0 (1 / 2 : ℝ) 0) atTop (nhds 1) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
        ‖(1 / 2 : ℝ) - A (A.landweberIter 0 (1 / 2 : ℝ) 0
          (A.morozovStop 0 (1 / 2 : ℝ) 0 (2 * δ)))‖ < 2 * δ) := by
  intro A
  have hnorm_le : ‖A‖ ≤ 1 := by
    rw [show A = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ from rfl, norm_smul, norm_id]; norm_num
  have hadj : A.adjoint = A := ((eq_adjoint_iff _ _).mpr fun x y ↦ by simp [A]; ring).symm
  have hnormal : A.IsNormalSolution 0 (1 / 2 : ℝ) 1 := by rw [isNormalSolution_iff, hadj]; simp [A]
  have hiter : ∀ k : ℕ, A.landweberIter 0 (1 / 2 : ℝ) 0 k = 1 - (3 / 4 : ℝ) ^ k := fun k ↦ by
    have h := landweberIter_smul_id_real (1 / 2) 0 1 0 k
    norm_num at h; simpa [A, sub_eq_add_neg] using h
  refine ⟨hnorm_le, hnormal, hiter, ?_, fun δ hδ _ ↦ ?_⟩
  · rw [show A.landweberIter 0 (1 / 2 : ℝ) 0 = fun k ↦ 1 - (3 / 4 : ℝ) ^ k from funext hiter]
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num))
  · simpa only [zero_add] using A.norm_affineResidual_landweberIter_morozovStop_lt_of_le hnorm_le 0
      (y₀ := 0) (yδ := (1 / 2 : ℝ)) (x_star := 1) (by simpa [A] using hδ.le) (by norm_num) hδ

/-- Sharpness separation witness: when `‖A‖ > 1` (`A = (2 : ℝ) • id`), Landweber iteration
is non-monotone and diverges (`‖x_k‖ = 3 ^ k → ∞`). -/
theorem real_two_id_landweber_diverges :
    let A : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    1 < ‖A‖ ∧ (∀ k : ℕ, A.landweberIter 0 0 1 k = (-3 : ℝ) ^ k) ∧
      ‖A.landweberIter 0 0 1 0‖ < ‖A.landweberIter 0 0 1 1‖ ∧
      Tendsto (fun k ↦ ‖A.landweberIter 0 0 1 k‖) atTop atTop := by
  intro A
  have hnorm : 1 < ‖A‖ := by
    rw [show A = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ from rfl, norm_smul, norm_id]; norm_num
  have hiter : ∀ k : ℕ, A.landweberIter 0 0 1 k = (-3 : ℝ) ^ k := fun k ↦ by
    have h := landweberIter_smul_id_real 2 0 0 1 k; norm_num at h; simpa [A] using h
  refine ⟨hnorm, hiter,
    by simp only [hiter, pow_zero, pow_one, Real.norm_eq_abs, abs_one, abs_neg]; norm_num, ?_⟩
  rw [show (fun k ↦ ‖A.landweberIter 0 0 1 k‖) = fun k ↦ (3 : ℝ) ^ k by
    ext k; rw [hiter, Real.norm_eq_abs, abs_pow]; norm_num]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

end Witnesses

end ContinuousLinearMap

end
