module

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.NumericalAnalysis.Approximation.Kernel

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel

/-!
# Strict Positive Definiteness and Local Fill-Distance Consistency of Gaussian RBFs

This module develops strict positive definiteness of Gaussian and scaled squared-exponential radial
basis function (RBF) kernels on arbitrary real inner-product spaces, local fill distance on
pseudometric spaces, Tikhonov-regularized and exact nodal RKHS interpolants with variational
power-function bounds, and Wu--Schaback linear local fill-distance consistency bounds:

1. **Strict positive definiteness (`MeasureTheory`, `Matrix`, `RadialBasis`)**:
   finite-dimensional span
   restriction, Bochner integrability, and Wendland's $L^1$ criterion yield strict positive
   definiteness of $(a, b) \mapsto \exp(-c \|a - b\|^2)$ ($c > 0$) and `RadialBasis.sqExpKernel`
   ($\sigma_{\mathrm{out}}^2, \sigma_{\mathrm{in}}^2 > 0$) on any real inner-product space $V$,
   nodal invertibility/positive determinant, Hadamard permanence, and sharp parameter `iff`s.
2. **Local fill distance (`Metric.localFillDistance`)**: localized fill distance on
   $\Omega \cap \overline{B}(z, \delta)$ in pseudometric spaces, boundary simplifications,
   radius/domain monotonicity, node-set anti-monotonicity, and `infDist`/triangle bounds.
3. **RKHS nodal Gram and Tikhonov interpolant (`RKHS`)**: `RKHS.nodalGramMatrix`,
   `RKHS.crossKernelVec`,
   and `RKHS.regNodalInterpolant`, dual evaluation formulas, exact nodal interpolation at
   $\lambda = 0$, and the completing-the-square regularized power-function inequality.
4. **Gaussian RBF local fill-distance consistency (`RKHS`, `RadialBasis`)**: kernel-section
   Lipschitz bound, linear `powerFunction` bounds via `infDist` and `localFillDistance`, noiseless
   ($\lambda = 0$) and regularized ($\lambda \ge 0$) error bounds (on $\Omega$, $V$, and
   $\mathcal{U} \subseteq V$), a two-node witness, and sharpness of the $\sqrt{\lambda}$ bias term.

## Main declarations

* `MeasureTheory.isStrictlyPositiveDefiniteSub_cexp_neg_mul_sq_norm`,
  `Matrix.isStrictlyPosDef_rexp_neg_mul_sq_norm`, `Matrix.isStrictlyPosDef_rexp_neg_mul_sq_norm_iff`
* `RadialBasis.sqExpKernel`, `RadialBasis.posSemidef_sqExpKernel`,
  `RadialBasis.isStrictlyPosDef_sqExpKernel`, `RadialBasis.isStrictlyPosDef_sqExpKernel_iff`,
  `RadialBasis.posDef_sqExpKernel_submatrix`, `RadialBasis.isUnit_sqExpKernel_submatrix`,
  `RadialBasis.det_sqExpKernel_submatrix_pos`,
  `RadialBasis.isStrictlyPosDef_sqExpKernel_mul_posSemidef`
* `Metric.localFillDistance`, `Metric.localFillDistance_mono_radius`,
  `Metric.localFillDistance_anti_left`, `Metric.infDist_le_localFillDistance`,
  `Metric.localFillDistance_le_add_dist`, `Metric.localFillDistance_le_add_infDist`
* `RKHS.nodalGramMatrix`, `RKHS.crossKernelVec`, `RKHS.regNodalInterpolant`,
  `RKHS.regNodalInterpolant_mem_nodalSubspace`, `RKHS.regNodalInterpolant_apply`,
  `RKHS.regNodalInterpolant_zero_apply_node`, `RKHS.abs_sub_regNodalInterpolant_zero_le`,
  `RKHS.sq_abs_sub_regNodalInterpolant_le`
* `RKHS.norm_kerFun_sub_le_of_sqExpKernel`, `RKHS.powerFunction_le_infDist_of_sqExpKernel`,
  `RKHS.powerFunction_le_localFillDistance_of_sqExpKernel`,
  `RKHS.abs_sub_regNodalInterpolant_zero_le_of_sqExpKernel`,
  `RKHS.abs_sub_regNodalInterpolant_le_of_sqExpKernel`,
  `RadialBasis.sqExpKernel_twoNode_interp_witness`,
  `RadialBasis.sqExpKernel_reg_error_pos_of_lam_pos`

## References

* Guglielmo Gattiglio, Lyudmila Grigoryeva, Massimiliano Tamborrino, *Nearest Neighbors
  GParareal: Improving Scalability of Gaussian Processes for Parallel-in-Time Solvers*,
  arXiv:2405.12182 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Function Matrix
open scoped InnerProductSpace Topology MatrixOrder ComplexOrder

/-! ### 1. Strict Positive Definiteness of Gaussian and Squared-Exponential RBF Kernels -/

namespace MeasureTheory
open TauCeti
section GaussianStrictPosDef

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Strict difference-positive-definiteness of the complex Gaussian**: for every `c > 0`,
`a ↦ Complex.exp (-(c * ‖a‖ ^ 2))` is strictly difference-positive-definite on any real
inner-product space `V`. -/
theorem isStrictlyPositiveDefiniteSub_cexp_neg_mul_sq_norm {c : ℝ} (hc : 0 < c) :
    IsStrictlyPositiveDefiniteSub fun a : V ↦ Complex.exp (-(c * ‖a‖ ^ 2 : ℝ)) := by
  rw [isStrictlyPositiveDefiniteSub_iff, Matrix.isStrictlyPosDef_iff]
  refine ⟨(posSemidef_cexp_neg_mul_sq_norm (V := V) hc.le).1, fun n x hx ↦ ?_⟩
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range x)
  have : FiniteDimensional ℝ W := .span_of_finite ℝ (Set.finite_range x)
  let _ : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  let F : W → ℂ := fun w ↦ Complex.exp (-(c * ‖w‖ ^ 2 : ℝ))
  have hF_pd : IsPositiveDefiniteSub F :=
    IsPositiveDefiniteSub.of_posSemidef (posSemidef_cexp_neg_mul_sq_norm (V := W) hc.le)
  have hF_strict : IsStrictlyPositiveDefiniteSub F :=
    hF_pd.isStrictlyPositiveDefiniteSub_of_integrable
      (continuous_cexp_neg_mul_sq_norm c) (integrable_cexp_neg_mul_sq_norm hc) ⟨0, by simp [F]⟩
  let w : Fin n → W := fun i ↦ ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hw : Function.Injective w := fun i j hij ↦ hx (congrArg Subtype.val hij)
  have hpd := (isStrictlyPositiveDefiniteSub_iff.mp hF_strict).posDef_submatrix hw
  have heq : (Matrix.of fun i j : Fin n ↦ F (w i - w j)) =
      Matrix.of fun i j : Fin n ↦ Complex.exp (-(c * ‖x i - x j‖ ^ 2 : ℝ)) := by
    ext i j; simp [F, w]
  exact heq ▸ hpd

end GaussianStrictPosDef
end MeasureTheory

namespace Matrix
section RealGaussianStrictPosDef

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Strict positive definiteness of the real Gaussian kernel**: for every `c > 0`,
`(a, b) ↦ Real.exp (-(c * ‖a - b‖ ^ 2))` is strictly positive definite on any real inner-product
space `V` (without finite-dimensionality assumptions). -/
theorem isStrictlyPosDef_rexp_neg_mul_sq_norm {c : ℝ} (hc : 0 < c) :
    Matrix.IsStrictlyPosDef fun a b : V ↦ Real.exp (-(c * ‖a - b‖ ^ 2)) := by
  have hre := Matrix.IsStrictlyPosDef.re
    (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp
      (MeasureTheory.isStrictlyPositiveDefiniteSub_cexp_neg_mul_sq_norm (V := V) hc))
  have heq : (fun a b : V ↦ (Complex.exp (-(c * ‖a - b‖ ^ 2 : ℝ))).re) =
      fun a b : V ↦ Real.exp (-(c * ‖a - b‖ ^ 2)) := by
    ext a b; rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact heq ▸ hre

/-- **Strict positive definiteness of the unscaled real Gaussian kernel** on any `V`. -/
theorem isStrictlyPosDef_rexp_neg_sq_norm :
    Matrix.IsStrictlyPosDef fun a b : V ↦ Real.exp (-(‖a - b‖ ^ 2)) := by
  simpa only [one_mul] using isStrictlyPosDef_rexp_neg_mul_sq_norm (V := V) zero_lt_one

/-- On any nontrivial real seminormed space, the real Gaussian kernel at `c = 0` is constant `1`
and fails strict positive definiteness. -/
theorem not_isStrictlyPosDef_rexp_neg_zero_mul_sq_norm {E : Type*} [SeminormedAddCommGroup E]
    [Nontrivial E] :
    ¬ Matrix.IsStrictlyPosDef fun a b : E ↦ Real.exp (-((0 : ℝ) * ‖a - b‖ ^ 2)) := by
  simpa using Matrix.not_isStrictlyPosDef_const (X := E) (1 : ℝ)

/-- On any nontrivial real normed space, `(a, b) ↦ Real.exp (-(c * ‖a - b‖ ^ 2))` fails strict
positive definiteness whenever `c ≤ 0`. -/
theorem not_isStrictlyPosDef_rexp_neg_mul_sq_norm_of_nonpos {E : Type*} [NormedAddCommGroup E]
    [Nontrivial E] {c : ℝ} (hc : c ≤ 0) :
    ¬ Matrix.IsStrictlyPosDef fun a b : E ↦ Real.exp (-(c * ‖a - b‖ ^ 2)) := by
  rcases hc.eq_or_lt with rfl | hneg
  · exact not_isStrictlyPosDef_rexp_neg_zero_mul_sq_norm
  · exact fun h ↦ not_posSemidef_rexp_neg_mul_sq_norm_of_neg hneg h.posSemidef

/-- **Exact parameter characterization of Gaussian strict positive definiteness** on nontrivial
`V`. -/
theorem isStrictlyPosDef_rexp_neg_mul_sq_norm_iff [Nontrivial V] {c : ℝ} :
    (Matrix.IsStrictlyPosDef fun a b : V ↦ Real.exp (-(c * ‖a - b‖ ^ 2))) ↔ 0 < c := by
  refine ⟨fun h ↦ ?_, isStrictlyPosDef_rexp_neg_mul_sq_norm⟩
  by_contra hle; exact not_isStrictlyPosDef_rexp_neg_mul_sq_norm_of_nonpos (not_lt.mp hle) h

end RealGaussianStrictPosDef
end Matrix

namespace RadialBasis
section Defs

variable {V : Type*} [SeminormedAddCommGroup V]

/-- The scaled squared-exponential (Gaussian RBF) kernel
$K_{\sigma_{\mathrm{out}}^2, \sigma_{\mathrm{in}}^2}(a, b) =
\sigma_{\mathrm{out}}^2 \exp(-\|a - b\|^2 / \sigma_{\mathrm{in}}^2)$ on a seminormed group. -/
noncomputable def sqExpKernel (σOutSq σInSq : ℝ) (a b : V) : ℝ :=
  σOutSq * Real.exp (-(‖a - b‖ ^ 2 / σInSq))

theorem sqExpKernel_def (σOutSq σInSq : ℝ) (a b : V) :
    sqExpKernel σOutSq σInSq a b = σOutSq * Real.exp (-(‖a - b‖ ^ 2 / σInSq)) := by rfl

/-- Diagonal evaluation `sqExpKernel σOutSq σInSq a a = σOutSq`. -/
@[simp, grind =] theorem sqExpKernel_self (σOutSq σInSq : ℝ) (a : V) :
    sqExpKernel σOutSq σInSq a a = σOutSq := by simp [sqExpKernel]

@[simp, grind =] theorem sqExpKernel_zero_left (σInSq : ℝ) (a b : V) :
    sqExpKernel 0 σInSq a b = 0 := by simp [sqExpKernel]

@[simp, grind =] theorem sqExpKernel_zero_right (σOutSq : ℝ) (a b : V) :
    sqExpKernel σOutSq 0 a b = σOutSq := by simp [sqExpKernel]

/-- Symmetry of `RadialBasis.sqExpKernel`. -/
theorem sqExpKernel_symm (σOutSq σInSq : ℝ) (a b : V) :
    sqExpKernel σOutSq σInSq a b = sqExpKernel σOutSq σInSq b a := by
  rw [sqExpKernel, sqExpKernel, norm_sub_rev]

/-- Nonnegativity of `RadialBasis.sqExpKernel` when `0 ≤ σOutSq`. -/
theorem sqExpKernel_nonneg {σOutSq : ℝ} (hOut : 0 ≤ σOutSq) (σInSq : ℝ) (a b : V) :
    0 ≤ sqExpKernel σOutSq σInSq a b := mul_nonneg hOut (Real.exp_pos _).le

/-- Strict pointwise positivity of `RadialBasis.sqExpKernel` when `0 < σOutSq`. -/
theorem sqExpKernel_pos {σOutSq : ℝ} (hOut : 0 < σOutSq) (σInSq : ℝ) (a b : V) :
    0 < sqExpKernel σOutSq σInSq a b := mul_pos hOut (Real.exp_pos _)

/-- Diagonal upper bound `sqExpKernel σOutSq σInSq a b ≤ σOutSq` for `0 ≤ σOutSq, σInSq`. -/
theorem sqExpKernel_le_self {σOutSq σInSq : ℝ} (hOut : 0 ≤ σOutSq) (hIn : 0 ≤ σInSq) (a b : V) :
    sqExpKernel σOutSq σInSq a b ≤ σOutSq :=
  mul_le_of_le_one_right hOut
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) hIn)))

private theorem sqExpKernel_eq_smul (σOutSq σInSq : ℝ) :
    sqExpKernel (V := V) σOutSq σInSq =
      σOutSq • fun a b : V ↦ Real.exp (-(σInSq⁻¹ * ‖a - b‖ ^ 2)) := by
  ext a b; simp [sqExpKernel, div_eq_inv_mul]

/-- At `σOutSq = 0`, `sqExpKernel` vanishes and fails strict positive definiteness on nonempty
`V`. -/
theorem not_isStrictlyPosDef_sqExpKernel_zero_left [Nonempty V] (σInSq : ℝ) :
    ¬ Matrix.IsStrictlyPosDef (sqExpKernel (V := V) 0 σInSq) := by
  intro h; obtain ⟨a⟩ := ‹Nonempty V›; have hpos := h.diag_pos a; simp at hpos

/-- At `σInSq = 0`, `sqExpKernel` is constant and fails strict positive definiteness on nontrivial
`V`. -/
theorem not_isStrictlyPosDef_sqExpKernel_zero_right [Nontrivial V] (σOutSq : ℝ) :
    ¬ Matrix.IsStrictlyPosDef (sqExpKernel (V := V) σOutSq 0) := by
  have heq : sqExpKernel (V := V) σOutSq 0 = fun _ _ ↦ σOutSq := by ext a b; simp
  exact heq ▸ Matrix.not_isStrictlyPosDef_const σOutSq

end Defs

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Positive semidefiniteness of `RadialBasis.sqExpKernel`** for `0 ≤ σOutSq` and `0 < σInSq`. -/
theorem posSemidef_sqExpKernel {σOutSq σInSq : ℝ} (hOut : 0 ≤ σOutSq) (hIn : 0 < σInSq) :
    Matrix.PosSemidef (sqExpKernel (V := V) σOutSq σInSq) := by
  rw [sqExpKernel_eq_smul]
  exact (Matrix.posSemidef_rexp_neg_mul_sq_norm (V := V) (inv_nonneg.mpr hIn.le)).smul hOut

/-- **Strict positive definiteness of `RadialBasis.sqExpKernel`** for `0 < σOutSq, σInSq`. -/
theorem isStrictlyPosDef_sqExpKernel {σOutSq σInSq : ℝ} (hOut : 0 < σOutSq) (hIn : 0 < σInSq) :
    Matrix.IsStrictlyPosDef (sqExpKernel (V := V) σOutSq σInSq) := by
  rw [sqExpKernel_eq_smul]
  exact (Matrix.isStrictlyPosDef_rexp_neg_mul_sq_norm (V := V) (inv_pos.mpr hIn)).smul_of_pos hOut

/-- Positive definiteness of injective `sqExpKernel` nodal matrices (`0 < σOutSq, σInSq`). -/
theorem posDef_sqExpKernel_submatrix {I : Type*} [Finite I] {σOutSq σInSq : ℝ}
    (hOut : 0 < σOutSq) (hIn : 0 < σInSq) {x : I → V} (hx : Function.Injective x) :
    (Matrix.of fun i j : I ↦ sqExpKernel σOutSq σInSq (x i) (x j)).PosDef :=
  (isStrictlyPosDef_sqExpKernel hOut hIn).posDef_submatrix hx

/-- Invertibility of finite injective `sqExpKernel` nodal matrices (`0 < σOutSq, σInSq`). -/
theorem isUnit_sqExpKernel_submatrix {I : Type*} [Fintype I] [DecidableEq I] {σOutSq σInSq : ℝ}
    (hOut : 0 < σOutSq) (hIn : 0 < σInSq) {x : I → V} (hx : Function.Injective x) :
    IsUnit (Matrix.of fun i j : I ↦ sqExpKernel σOutSq σInSq (x i) (x j)) :=
  (isStrictlyPosDef_sqExpKernel hOut hIn).isUnit_submatrix hx

/-- Strictly positive determinant of finite injective `sqExpKernel` nodal matrices
(`0 < σOutSq, σInSq`). -/
theorem det_sqExpKernel_submatrix_pos {I : Type*} [Fintype I] [DecidableEq I] {σOutSq σInSq : ℝ}
    (hOut : 0 < σOutSq) (hIn : 0 < σInSq) {x : I → V} (hx : Function.Injective x) :
    0 < (Matrix.of fun i j : I ↦ sqExpKernel σOutSq σInSq (x i) (x j)).det :=
  (isStrictlyPosDef_sqExpKernel hOut hIn).det_submatrix_pos hx

/-- **Schur--Oppenheim Hadamard strictness for `RadialBasis.sqExpKernel`** (`0 < σOutSq, σInSq`). -/
theorem isStrictlyPosDef_sqExpKernel_mul_posSemidef {σOutSq σInSq : ℝ}
    (hOut : 0 < σOutSq) (hIn : 0 < σInSq) {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hdiag : ∀ a : V, 0 < K a a) :
    Matrix.IsStrictlyPosDef fun a b : V ↦ sqExpKernel σOutSq σInSq a b * K a b :=
  (isStrictlyPosDef_sqExpKernel hOut hIn).hadamard_posSemidef hK hdiag

/-- **Exact parameter characterization for `RadialBasis.sqExpKernel`** on nontrivial `V`. -/
theorem isStrictlyPosDef_sqExpKernel_iff [Nontrivial V] {σOutSq σInSq : ℝ} :
    Matrix.IsStrictlyPosDef (sqExpKernel (V := V) σOutSq σInSq) ↔ 0 < σOutSq ∧ 0 < σInSq := by
  refine ⟨fun h ↦ ?_, fun ⟨hOut, hIn⟩ ↦ isStrictlyPosDef_sqExpKernel hOut hIn⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty V)
  have hOut : 0 < σOutSq := by simpa using h.diag_pos x₀
  refine ⟨hOut, ?_⟩
  by_contra hIn_le
  rcases (not_lt.mp hIn_le).eq_or_lt with rfl | hIn_neg
  · exact not_isStrictlyPosDef_sqExpKernel_zero_right σOutSq h
  · have hscale :
        (σOutSq⁻¹ • Matrix.of (sqExpKernel (V := V) σOutSq σInSq)) =
          Matrix.of fun a b : V ↦ Real.exp (-(σInSq⁻¹ * ‖a - b‖ ^ 2)) := by
      ext a b; simp [sqExpKernel, div_eq_inv_mul, inv_mul_cancel_left₀ hOut.ne']
    have hpsd : (σOutSq⁻¹ • Matrix.of (sqExpKernel (V := V) σOutSq σInSq)).PosSemidef :=
      h.posSemidef.smul (inv_nonneg.mpr hOut.le)
    rw [hscale] at hpsd
    exact Matrix.not_posSemidef_rexp_neg_mul_sq_norm_of_neg (inv_lt_zero.mpr hIn_neg) hpsd

end InnerProduct
end RadialBasis

/-! ### 2. Local Fill Distance on Pseudometric Spaces -/

namespace Metric
section LocalFillDistance

variable {E : Type*} [PseudoMetricSpace E]

/-- The local fill distance $h_{X, \Omega, \delta}(z) = h_{X, \Omega \cap \overline{B}(z, \delta)}$
of $X \subseteq E$ within $\Omega \cap \overline{B}(z, \delta)$ in a pseudometric space. -/
noncomputable def localFillDistance (X Ω : Set E) (δ : ℝ) (z : E) : ℝ :=
  fillDistance X (Ω ∩ closedBall z δ)

theorem localFillDistance_def (X Ω : Set E) (δ : ℝ) (z : E) :
    localFillDistance X Ω δ z = fillDistance X (Ω ∩ closedBall z δ) := by rfl

@[simp, grind =] theorem localFillDistance_empty_left (Ω : Set E) (δ : ℝ) (z : E) :
    localFillDistance ∅ Ω δ z = 0 := by simp [localFillDistance]

@[simp, grind =] theorem localFillDistance_empty_right (X : Set E) (δ : ℝ) (z : E) :
    localFillDistance X ∅ δ z = 0 := by simp [localFillDistance]

@[simp, grind =] theorem localFillDistance_of_neg (X Ω : Set E) {δ : ℝ} (hδ : δ < 0) (z : E) :
    localFillDistance X Ω δ z = 0 := by
  rw [localFillDistance, closedBall_eq_empty.mpr hδ, Set.inter_empty, fillDistance_empty_right]

private theorem isBounded_inter_closedBall (Ω : Set E) (δ : ℝ) (z : E) :
    Bornology.IsBounded (Ω ∩ closedBall z δ) := isBounded_closedBall.subset Set.inter_subset_right

/-- The local fill distance is everywhere nonnegative. -/
theorem localFillDistance_nonneg (X Ω : Set E) (δ : ℝ) (z : E) : 0 ≤ localFillDistance X Ω δ z :=
  fillDistance_nonneg X (Ω ∩ closedBall z δ)

/-- At radius `δ = 0`, the local fill distance at `z ∈ Ω` coincides with `Metric.infDist z X`. -/
theorem localFillDistance_zero_of_mem (X : Set E) {Ω : Set E} {z : E} (hz : z ∈ Ω) :
    localFillDistance X Ω 0 z = infDist z X := by
  have hz_mem : z ∈ Ω ∩ closedBall z 0 := ⟨hz, mem_closedBall_self le_rfl⟩
  refine le_antisymm ?_ (le_fillDistance_of_mem (isBounded_inter_closedBall Ω 0 z) hz_mem)
  rw [localFillDistance, fillDistance_le_iff ⟨z, hz_mem⟩ (isBounded_inter_closedBall Ω 0 z)]
  intro y hy
  have hdist : dist y z = 0 := le_antisymm (mem_closedBall.mp hy.2) dist_nonneg
  linarith [infDist_le_infDist_add_dist (x := y) (y := z) (s := X)]

/-- Monotonicity of `Metric.localFillDistance` in the localization radius `δ₁ ≤ δ₂`. -/
theorem localFillDistance_mono_radius (X Ω : Set E) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (z : E) :
    localFillDistance X Ω δ₁ z ≤ localFillDistance X Ω δ₂ z := by
  rcases (Ω ∩ closedBall z δ₁).eq_empty_or_nonempty with hemp | hne
  · simp [localFillDistance_def, hemp, fillDistance_nonneg]
  · rw [localFillDistance_def, fillDistance_le_iff hne (isBounded_inter_closedBall Ω δ₁ z)]
    exact fun y hy ↦ le_fillDistance_of_mem (isBounded_inter_closedBall Ω δ₂ z)
      ⟨hy.1, closedBall_subset_closedBall hδ hy.2⟩

/-- Monotonicity of `Metric.localFillDistance` in the ambient domain `Ω₁ ⊆ Ω₂`. -/
theorem localFillDistance_mono_domain (X : Set E) {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂) (δ : ℝ) (z : E) :
    localFillDistance X Ω₁ δ z ≤ localFillDistance X Ω₂ δ z := by
  rcases (Ω₁ ∩ closedBall z δ).eq_empty_or_nonempty with hemp | hne
  · simp [localFillDistance_def, hemp, fillDistance_nonneg]
  · rw [localFillDistance_def, fillDistance_le_iff hne (isBounded_inter_closedBall Ω₁ δ z)]
    exact fun y hy ↦ le_fillDistance_of_mem (isBounded_inter_closedBall Ω₂ δ z) ⟨hΩ hy.1, hy.2⟩

/-- On a bounded domain `Ω`, the local fill distance never exceeds the global fill distance. -/
theorem localFillDistance_le_fillDistance (X : Set E) {Ω : Set E} (hb : Bornology.IsBounded Ω)
    (δ : ℝ) (z : E) : localFillDistance X Ω δ z ≤ fillDistance X Ω := by
  rcases (Ω ∩ closedBall z δ).eq_empty_or_nonempty with hemp | hne
  · simp [localFillDistance_def, hemp, fillDistance_nonneg]
  · rw [localFillDistance_def, fillDistance_le_iff hne (isBounded_inter_closedBall Ω δ z)]
    exact fun y hy ↦ le_fillDistance_of_mem hb hy.1

/-- Anti-monotonicity of `Metric.localFillDistance` under enlarging a nonempty node set
`X₁ ⊆ X₂`. -/
theorem localFillDistance_anti_left {X₁ X₂ : Set E} (hX₁ : X₁.Nonempty) (hX : X₁ ⊆ X₂)
    (Ω : Set E) (δ : ℝ) (z : E) : localFillDistance X₂ Ω δ z ≤ localFillDistance X₁ Ω δ z :=
  fillDistance_anti_left hX₁ hX (isBounded_inter_closedBall Ω δ z)

/-- Point-to-set lower bound `infDist z X ≤ localFillDistance X Ω δ z` for `z ∈ Ω` and `0 ≤ δ`. -/
theorem infDist_le_localFillDistance (X : Set E) {Ω : Set E} {δ : ℝ} {z : E} (hz : z ∈ Ω)
    (hδ : 0 ≤ δ) : infDist z X ≤ localFillDistance X Ω δ z :=
  le_fillDistance_of_mem (isBounded_inter_closedBall Ω δ z) ⟨hz, mem_closedBall_self hδ⟩

/-- Triangle upper bound `localFillDistance X Ω δ z ≤ δ + dist z x₀` for `x₀ ∈ X` and `0 ≤ δ`. -/
theorem localFillDistance_le_add_dist {X : Set E} (Ω : Set E) {δ : ℝ} (z : E) {x₀ : E}
    (hx₀ : x₀ ∈ X) (hδ : 0 ≤ δ) : localFillDistance X Ω δ z ≤ δ + dist z x₀ := by
  rcases (Ω ∩ closedBall z δ).eq_empty_or_nonempty with hemp | hne
  · simp [localFillDistance_def, hemp, add_nonneg hδ dist_nonneg]
  · rw [localFillDistance_def, fillDistance_le_iff hne (isBounded_inter_closedBall Ω δ z)]
    intro y hy
    have hyz : dist y z ≤ δ := mem_closedBall.mp hy.2
    exact (infDist_le_dist_of_mem hx₀).trans ((dist_triangle y z x₀).trans (by linarith))

/-- Infimum-distance triangle upper bound `localFillDistance X Ω δ z ≤ δ + infDist z X`. -/
theorem localFillDistance_le_add_infDist {X : Set E} (hX : X.Nonempty) (Ω : Set E) {δ : ℝ}
    (z : E) (hδ : 0 ≤ δ) : localFillDistance X Ω δ z ≤ δ + infDist z X := by
  have hsub : localFillDistance X Ω δ z - δ ≤ infDist z X :=
    (le_infDist hX).mpr fun x₀ hx₀ ↦ sub_le_iff_le_add'.mpr
      (localFillDistance_le_add_dist Ω z hx₀ hδ)
  linarith

end LocalFillDistance
end Metric

/-! ### 3. RKHS Nodal Gram Matrix, Tikhonov Interpolant, and Regularized Power-Function Bound -/

namespace RKHS
section NodalRegularization

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- In a real scalar RKHS, `RKHS.kernel H a b 1 = ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ`. -/
theorem kernel_one_eq_inner (a b : Ω) :
    RKHS.kernel H a b 1 = ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ := by
  have h : ⟪RKHS.kerFun H b 1, RKHS.kerFun H a 1⟫_ℝ = RKHS.kernel H a b 1 := by
    rw [RKHS.inner_kerFun, RKHS.kerFun_apply]; simp
  rw [real_inner_comm] at h; exact h.symm

/-- Symmetry of the scalar reproducing kernel `RKHS.kernel H a b 1 = RKHS.kernel H b a 1`. -/
private theorem kernel_one_symm (a b : Ω) : RKHS.kernel H a b 1 = RKHS.kernel H b a 1 := by
  rw [kernel_one_eq_inner, kernel_one_eq_inner, real_inner_comm]

/-- Single-node upper bound `powerFunction H x z ≤ ‖kerFun H z 1 - kerFun H (x j₀) 1‖`. -/
theorem powerFunction_le_norm_kerFun_sub {J : Type*} [Fintype J] (x : J → Ω) (z : Ω) (j₀ : J) :
    powerFunction H x z ≤ ‖RKHS.kerFun H z 1 - RKHS.kerFun H (x j₀) 1‖ := by
  classical
  rw [powerFunction_def]
  refine csInf_le ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨Pi.single j₀ 1, ?_⟩
  simp [Pi.single_apply]

variable (H) in
/-- The nodal Gram matrix `K_X = [k(x_i, x_j)]_{i,j ∈ J}` associated to nodes `x : J → Ω` in `H`. -/
noncomputable def nodalGramMatrix {J : Type*} (x : J → Ω) : Matrix J J ℝ :=
  Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1

theorem nodalGramMatrix_def {J : Type*} (x : J → Ω) :
    nodalGramMatrix H x = Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1 := by rfl

@[simp, grind =] theorem nodalGramMatrix_apply {J : Type*} (x : J → Ω) (i j : J) :
    nodalGramMatrix H x i j = RKHS.kernel H (x i) (x j) 1 := by rfl

/-- Symmetry of `RKHS.nodalGramMatrix`. -/
theorem isHermitian_nodalGramMatrix {J : Type*} (x : J → Ω) :
    (nodalGramMatrix H x).IsHermitian := by
  ext i j; simp [nodalGramMatrix_apply, kernel_one_symm]

/-- Positive semidefiniteness of `RKHS.nodalGramMatrix H x` for any node family `x : J → Ω`. -/
theorem posSemidef_nodalGramMatrix {J : Type*} (x : J → Ω) : (nodalGramMatrix H x).PosSemidef := by
  refine ⟨isHermitian_nodalGramMatrix x, fun v ↦ ?_⟩
  have hnorm : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * nodalGramMatrix H x i j * vj) =
      ‖v.sum fun i vi ↦ vi • RKHS.kerFun H (x i) 1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      nodalGramMatrix_apply, kernel_one_eq_inner, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (RKHS.kerFun H (x i) 1)]; ring
  rw [hnorm]; exact sq_nonneg _

/-- Positive definiteness of `nodalGramMatrix H x + lam • 1` for `0 < lam` without injectivity
of `x`. -/
theorem posDef_nodalGramMatrix_add_smul_one {J : Type*} [DecidableEq J] (x : J → Ω) {lam : ℝ}
    (hlam : 0 < lam) : (nodalGramMatrix H x + lam • (1 : Matrix J J ℝ)).PosDef :=
  Matrix.posDef_add_smul_one_of_posSemidef (posSemidef_nodalGramMatrix x) hlam

variable (H) in
/-- The cross-kernel evaluation vector `k_X(z) = (k(x_j, z))_{j ∈ J}` at `z : Ω`. -/
noncomputable def crossKernelVec {J : Type*} (x : J → Ω) (z : Ω) : J → ℝ :=
  fun j ↦ RKHS.kernel H (x j) z 1

theorem crossKernelVec_def {J : Type*} (x : J → Ω) (z : Ω) :
    crossKernelVec H x z = fun j ↦ RKHS.kernel H (x j) z 1 := by rfl

@[simp, grind =] theorem crossKernelVec_apply {J : Type*} (x : J → Ω) (z : Ω) (j : J) :
    crossKernelVec H x z j = RKHS.kernel H (x j) z 1 := by rfl

/-- At a node `z = x i`, `crossKernelVec H x (x i)` equals the `i`-th row of
`nodalGramMatrix H x`. -/
theorem crossKernelVec_node {J : Type*} (x : J → Ω) (i : J) :
    crossKernelVec H x (x i) = nodalGramMatrix H x i := by
  ext j; simp [crossKernelVec_apply, nodalGramMatrix_apply, kernel_one_symm]

variable (H) in
/-- The Tikhonov-regularized (and at `lam = 0`, exact) RKHS nodal interpolant
$s_{X, \lambda, y} = \sum_{j \in J} ((K_X + \lambda I)^{-1} y)_j \, k_{x_j} \in V_X$. -/
noncomputable def regNodalInterpolant {J : Type*} [Fintype J] [DecidableEq J] (x : J → Ω)
    (lam : ℝ) (y : J → ℝ) : H :=
  ∑ j : J, (((nodalGramMatrix H x + lam • 1)⁻¹ *ᵥ y) j) • RKHS.kerFun H (x j) 1

theorem regNodalInterpolant_def {J : Type*} [Fintype J] [DecidableEq J] (x : J → Ω) (lam : ℝ)
    (y : J → ℝ) : regNodalInterpolant H x lam y =
      ∑ j : J, (((nodalGramMatrix H x + lam • 1)⁻¹ *ᵥ y) j) • RKHS.kerFun H (x j) 1 := by rfl

/-- Every regularized nodal interpolant belongs to `RKHS.nodalSubspace H x`. -/
theorem regNodalInterpolant_mem_nodalSubspace {J : Type*} [Fintype J] [DecidableEq J]
    (x : J → Ω) (lam : ℝ) (y : J → ℝ) : regNodalInterpolant H x lam y ∈ nodalSubspace H x :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (kerFun_mem_nodalSubspace x j)

/-- Pointwise evaluation formula for `RKHS.regNodalInterpolant` via `crossKernelVec`. -/
@[simp, grind =] theorem regNodalInterpolant_apply {J : Type*} [Fintype J] [DecidableEq J]
    (x : J → Ω) (lam : ℝ) (y : J → ℝ) (z : Ω) :
    regNodalInterpolant H x lam y z =
      crossKernelVec H x z ⬝ᵥ ((nodalGramMatrix H x + lam • 1)⁻¹ *ᵥ y) := by
  have hmap := map_sum (RKHS.eval H z)
    (fun j : J ↦ (((nodalGramMatrix H x + lam • 1)⁻¹ *ᵥ y) j) • RKHS.kerFun H (x j) 1) Finset.univ
  simp only [RKHS.eval_apply, map_smul, smul_eq_mul] at hmap
  rw [regNodalInterpolant_def, hmap]
  simp only [dotProduct, crossKernelVec_apply, RKHS.kerFun_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [kernel_one_symm, mul_comm]

/-- Dual kriging-weight evaluation formula for `RKHS.regNodalInterpolant`. -/
theorem regNodalInterpolant_apply_symm {J : Type*} [Fintype J] [DecidableEq J] (x : J → Ω)
    (lam : ℝ) (y : J → ℝ) (z : Ω) :
    regNodalInterpolant H x lam y z =
      ((nodalGramMatrix H x + lam • 1)⁻¹ *ᵥ crossKernelVec H x z) ⬝ᵥ y := by
  let A : Matrix J J ℝ := nodalGramMatrix H x + lam • 1
  have hAt : A.transpose = A := by
    ext i j; simp [A, nodalGramMatrix_apply, Matrix.one_apply, eq_comm, kernel_one_symm]
  have hinvt : A⁻¹.transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAt]
  rw [regNodalInterpolant_apply]
  change crossKernelVec H x z ⬝ᵥ (A⁻¹ *ᵥ y) = (A⁻¹ *ᵥ crossKernelVec H x z) ⬝ᵥ y
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinvt]

/-- Exact nodal interpolation of data `y : J → ℝ` at `lam = 0` when
`(nodalGramMatrix H x).PosDef`. -/
theorem regNodalInterpolant_zero_apply_node_of_data {J : Type*} [Fintype J] [DecidableEq J]
    {x : J → Ω} (hK : (nodalGramMatrix H x).PosDef) (y : J → ℝ) (i : J) :
    regNodalInterpolant H x 0 y (x i) = y i := by
  rw [regNodalInterpolant_apply, zero_smul, add_zero, crossKernelVec_node]
  change (nodalGramMatrix H x *ᵥ ((nodalGramMatrix H x)⁻¹ *ᵥ y)) i = y i
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit), Matrix.one_mulVec]

/-- Exact nodal interpolation of `f : H` at `lam = 0` when `(nodalGramMatrix H x).PosDef`. -/
theorem regNodalInterpolant_zero_apply_node {J : Type*} [Fintype J] [DecidableEq J]
    {x : J → Ω} (hK : (nodalGramMatrix H x).PosDef) (f : H) (i : J) :
    regNodalInterpolant H x 0 (fun j ↦ f (x j)) (x i) = f (x i) :=
  regNodalInterpolant_zero_apply_node_of_data hK (fun j ↦ f (x j)) i

/-- Pointwise native-space error bound at `lam = 0` when `(nodalGramMatrix H x).PosDef`. -/
theorem abs_sub_regNodalInterpolant_zero_le {J : Type*} [Fintype J] [DecidableEq J]
    {x : J → Ω} (hK : (nodalGramMatrix H x).PosDef) (f : H) (z : Ω) :
    |f z - regNodalInterpolant H x 0 (fun j ↦ f (x j)) z| ≤ powerFunction H x z * ‖f‖ :=
  abs_sub_apply_le_powerFunction_mul_norm (regNodalInterpolant_mem_nodalSubspace x 0 _)
    (regNodalInterpolant_zero_apply_node hK f) z

/-- **Variational regularized power-function bound**: for `0 ≤ lam` with
`(nodalGramMatrix H x + lam • 1).PosDef`, every `f : H`, `z : Ω`, and weight vector
`u : J → ℝ` satisfy
`|f z - regNodalInterpolant H x lam (fun j ↦ f (x j)) z| ^ 2 ≤
  ‖f‖ ^ 2 * (‖kerFun H z 1 - ∑ j, u j • kerFun H (x j) 1‖ ^ 2 + lam * ∑ j, (u j) ^ 2)`. -/
theorem sq_abs_sub_regNodalInterpolant_le {J : Type*} [Fintype J] [DecidableEq J]
    {x : J → Ω} {lam : ℝ} (hlam : 0 ≤ lam) (hA : (nodalGramMatrix H x + lam • 1).PosDef)
    (f : H) (z : Ω) (u : J → ℝ) :
    |f z - regNodalInterpolant H x lam (fun j ↦ f (x j)) z| ^ 2 ≤
      ‖f‖ ^ 2 * (‖RKHS.kerFun H z 1 - ∑ j, u j • RKHS.kerFun H (x j) 1‖ ^ 2 +
        lam * ∑ j, u j ^ 2) := by
  let K : Matrix J J ℝ := nodalGramMatrix H x
  let A : Matrix J J ℝ := K + lam • 1
  let kz : J → ℝ := crossKernelVec H x z
  let w : J → ℝ := A⁻¹ *ᵥ kz
  have hAw : A *ᵥ w = kz := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), Matrix.one_mulVec]
  have hAt : A.transpose = A := by
    ext i j; simp [A, K, nodalGramMatrix_apply, Matrix.one_apply, eq_comm, kernel_one_symm]
  have hres : f z - regNodalInterpolant H x lam (fun j ↦ f (x j)) z =
      ⟪f, RKHS.kerFun H z 1 - ∑ j, w j • RKHS.kerFun H (x j) 1⟫_ℝ := by
    rw [regNodalInterpolant_apply_symm]; change f z - w ⬝ᵥ (fun j ↦ f (x j)) = _
    simp [dotProduct, inner_sub_right, inner_sum, real_inner_smul_right]
  have hcs : |f z - regNodalInterpolant H x lam (fun j ↦ f (x j)) z| ^ 2 ≤
      ‖f‖ ^ 2 * ‖RKHS.kerFun H z 1 - ∑ j, w j • RKHS.kerFun H (x j) 1‖ ^ 2 := by
    rw [hres, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  let Q : (J → ℝ) → ℝ := fun v ↦
    ‖RKHS.kerFun H z 1 - ∑ j, v j • RKHS.kerFun H (x j) 1‖ ^ 2 + lam * ∑ j, v j ^ 2
  have hQ_eq : ∀ v : J → ℝ, Q v = RKHS.kernel H z z 1 - 2 * (v ⬝ᵥ kz) + v ⬝ᵥ (A *ᵥ v) := by
    intro v; dsimp [Q]
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (RKHS.kerFun H z 1), ← kernel_one_eq_inner]
    have hcross : ⟪RKHS.kerFun H z 1, ∑ j, v j • RKHS.kerFun H (x j) 1⟫_ℝ = v ⬝ᵥ kz := by
      simp only [inner_sum, real_inner_smul_right, dotProduct, kz, crossKernelVec_apply,
        kernel_one_eq_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
    have hquadK : ‖∑ j, v j • RKHS.kerFun H (x j) 1‖ ^ 2 = v ⬝ᵥ (K *ᵥ v) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct,
        Matrix.mulVec, K, nodalGramMatrix_apply, kernel_one_eq_inner, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hquadI : lam * (∑ j, v j ^ 2) = v ⬝ᵥ ((lam • (1 : Matrix J J ℝ)) *ᵥ v) := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hquadA : v ⬝ᵥ (K *ᵥ v) + lam * (∑ j, v j ^ 2) = v ⬝ᵥ (A *ᵥ v) := by
      rw [hquadI, ← dotProduct_add, ← Matrix.add_mulVec]
    linarith
  have hQ_min : Q w ≤ Q u := by
    let d : J → ℝ := u - w
    have hu_eq : u = w + d := (add_sub_cancel w u).symm
    have hsym_dw : w ⬝ᵥ (A *ᵥ d) = d ⬝ᵥ (A *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt, dotProduct_comm]
    have hdiff : Q u - Q w = d ⬝ᵥ (A *ᵥ d) := by
      rw [hQ_eq u, hQ_eq w, hu_eq, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
        add_dotProduct, add_dotProduct, hsym_dw, hAw]; ring
    have hnn : 0 ≤ d ⬝ᵥ (A *ᵥ d) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg d
    linarith
  have hw_le_Qw : ‖RKHS.kerFun H z 1 - ∑ j, w j • RKHS.kerFun H (x j) 1‖ ^ 2 ≤ Q w := by
    dsimp [Q]
    linarith [mul_nonneg hlam (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (w j))]
  exact hcs.trans (mul_le_mul_of_nonneg_left (hw_le_Qw.trans hQ_min) (sq_nonneg ‖f‖))

end NodalRegularization

/-! ### 4. Gaussian RBF Power-Function and Local Fill-Distance Consistency Bounds -/

section SqExpConsistency

variable {Ω V H : Type*} [SeminormedAddCommGroup V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- Exact squared-norm identity for differences of reproducing kernel sections pulled back from
`RadialBasis.sqExpKernel σOutSq σInSq` along `ι : Ω → V`. -/
theorem norm_kerFun_sub_sq_of_sqExpKernel {ι : Ω → V} {σOutSq σInSq : ℝ}
    (hK : ∀ a b : Ω, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq (ι a) (ι b))
    (z w : Ω) : ‖RKHS.kerFun H z 1 - RKHS.kerFun H w 1‖ ^ 2 =
      2 * σOutSq * (1 - Real.exp (-(‖ι z - ι w‖ ^ 2 / σInSq))) := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (RKHS.kerFun H z 1),
    ← real_inner_self_eq_norm_sq (RKHS.kerFun H w 1), ← kernel_one_eq_inner,
    ← kernel_one_eq_inner, ← kernel_one_eq_inner, hK z z, hK z w, hK w w,
    RadialBasis.sqExpKernel_self, RadialBasis.sqExpKernel_self, RadialBasis.sqExpKernel_def]
  ring

/-- **Lipschitz continuity of Gaussian RBF kernel sections**: for `0 ≤ σOutSq` and `0 < σInSq`,
`‖kerFun H z 1 - kerFun H w 1‖ ≤ √(2 * σOutSq / σInSq) * ‖ι z - ι w‖`. -/
theorem norm_kerFun_sub_le_of_sqExpKernel {ι : Ω → V} {σOutSq σInSq : ℝ}
    (hOut : 0 ≤ σOutSq) (hIn : 0 < σInSq)
    (hK : ∀ a b : Ω, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq (ι a) (ι b))
    (z w : Ω) :
    ‖RKHS.kerFun H z 1 - RKHS.kerFun H w 1‖ ≤ Real.sqrt (2 * σOutSq / σInSq) * ‖ι z - ι w‖ := by
  have hcoef : 0 ≤ 2 * σOutSq / σInSq := div_nonneg (by positivity) hIn.le
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_kerFun_sub_sq_of_sqExpKernel hK z w, mul_pow, Real.sq_sqrt hcoef]
  have hexp : 1 - Real.exp (-(‖ι z - ι w‖ ^ 2 / σInSq)) ≤ ‖ι z - ι w‖ ^ 2 / σInSq := by
    linarith [Real.add_one_le_exp (-(‖ι z - ι w‖ ^ 2 / σInSq))]
  calc
    2 * σOutSq * (1 - Real.exp (-(‖ι z - ι w‖ ^ 2 / σInSq)))
      ≤ 2 * σOutSq * (‖ι z - ι w‖ ^ 2 / σInSq) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2 * σOutSq / σInSq * ‖ι z - ι w‖ ^ 2 := by ring

/-- **Linear point-to-set distance bound on `RKHS.powerFunction`** along `ι : Ω → V`. -/
theorem powerFunction_le_infDist_of_sqExpKernel {J : Type*} [Fintype J] [Nonempty J]
    {ι : Ω → V} {σOutSq σInSq : ℝ} (hOut : 0 ≤ σOutSq) (hIn : 0 < σInSq)
    (hK : ∀ a b : Ω, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq (ι a) (ι b))
    (x : J → Ω) (z : Ω) : powerFunction H x z ≤
      Real.sqrt (2 * σOutSq / σInSq) * Metric.infDist (ι z) (Set.range (ι ∘ x)) := by
  set L : ℝ := Real.sqrt (2 * σOutSq / σInSq)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hpt : ∀ j₀ : J, powerFunction H x z ≤ L * dist (ι z) (ι (x j₀)) := fun j₀ ↦ by
    rw [dist_eq_norm]
    exact (powerFunction_le_norm_kerFun_sub x z j₀).trans
      (norm_kerFun_sub_le_of_sqExpKernel hOut hIn hK z (x j₀))
  rcases hL.eq_or_lt with hL0 | hLpos
  · obtain ⟨j₀⟩ := ‹Nonempty J›; have h0 := hpt j₀; rw [← hL0] at h0 ⊢; simpa using h0
  · rw [← div_le_iff₀' hLpos]
    refine (Metric.le_infDist (Set.range_nonempty (ι ∘ x))).mpr ?_
    rintro _ ⟨j₀, rfl⟩; exact (div_le_iff₀' hLpos).mpr (hpt j₀)

/-- **Wu--Schaback linear local fill-distance bound on `RKHS.powerFunction`** along `ι : Ω → V`. -/
theorem powerFunction_le_localFillDistance_of_sqExpKernel {J : Type*} [Fintype J] [Nonempty J]
    {ι : Ω → V} {σOutSq σInSq : ℝ} (hOut : 0 ≤ σOutSq) (hIn : 0 < σInSq)
    (hK : ∀ a b : Ω, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq (ι a) (ι b))
    (x : J → Ω) {Ω_set : Set V} {δ : ℝ} {z : Ω} (hz : ι z ∈ Ω_set) (hδ : 0 ≤ δ) :
    powerFunction H x z ≤ Real.sqrt (2 * σOutSq / σInSq) *
      Metric.localFillDistance (Set.range (ι ∘ x)) Ω_set δ (ι z) :=
  (powerFunction_le_infDist_of_sqExpKernel hOut hIn hK x z).trans
    (mul_le_mul_of_nonneg_left (Metric.infDist_le_localFillDistance _ hz hδ) (Real.sqrt_nonneg _))

/-- **Regularized (`0 ≤ lam`) Gaussian RBF local fill-distance error bound** along `ι : Ω → V`. -/
theorem abs_sub_regNodalInterpolant_le_of_sqExpKernel {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] {ι : Ω → V} {x : J → Ω} {σOutSq σInSq lam : ℝ} (hOut : 0 ≤ σOutSq)
    (hIn : 0 < σInSq) (hlam : 0 ≤ lam) (hA : (nodalGramMatrix H x + lam • 1).PosDef)
    (hK : ∀ a b : Ω, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq (ι a) (ι b))
    {Ω_set : Set V} {δ : ℝ} {z : Ω} (hz : ι z ∈ Ω_set) (hδ : 0 ≤ δ) (f : H) :
    |f z - regNodalInterpolant H x lam (fun j ↦ f (x j)) z| ≤
      (Real.sqrt (2 * σOutSq / σInSq) *
        Metric.localFillDistance (Set.range (ι ∘ x)) Ω_set δ (ι z) + Real.sqrt lam) * ‖f‖ := by
  set L : ℝ := Real.sqrt (2 * σOutSq / σInSq)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  set err : ℝ := |f z - regNodalInterpolant H x lam (fun j ↦ f (x j)) z|
  have hpt : ∀ j₀ : J, err ≤ (L * dist (ι z) (ι (x j₀)) + Real.sqrt lam) * ‖f‖ := by
    intro j₀
    let u : J → ℝ := Pi.single j₀ 1
    have hvar := sq_abs_sub_regNodalInterpolant_le hlam hA f z u
    have hsum1 : ∑ j : J, u j • RKHS.kerFun H (x j) 1 = RKHS.kerFun H (x j₀) 1 := by
      simp [u, Pi.single_apply]
    have hsum2 : ∑ j : J, u j ^ 2 = 1 := by simp [u, Pi.single_apply]
    rw [hsum1, hsum2, mul_one] at hvar
    have hlip : ‖RKHS.kerFun H z 1 - RKHS.kerFun H (x j₀) 1‖ ≤ L * dist (ι z) (ι (x j₀)) := by
      rw [dist_eq_norm]; exact norm_kerFun_sub_le_of_sqExpKernel hOut hIn hK z (x j₀)
    have hsq_le : ‖RKHS.kerFun H z 1 - RKHS.kerFun H (x j₀) 1‖ ^ 2 + lam ≤
        (L * dist (ι z) (ι (x j₀)) + Real.sqrt lam) ^ 2 := by
      have ha : 0 ≤ L * dist (ι z) (ι (x j₀)) := mul_nonneg hL dist_nonneg
      have hb : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg lam
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      have h2 : lam = (Real.sqrt lam) ^ 2 := (Real.sq_sqrt hlam).symm
      nlinarith
    have htot : err ^ 2 ≤ ((L * dist (ι z) (ι (x j₀)) + Real.sqrt lam) * ‖f‖) ^ 2 := by
      rw [mul_pow, mul_comm _ (‖f‖ ^ 2)]
      exact hvar.trans (mul_le_mul_of_nonneg_left hsq_le (sq_nonneg ‖f‖))
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp htot
  have hinf : err ≤ (L * Metric.infDist (ι z) (Set.range (ι ∘ x)) + Real.sqrt lam) * ‖f‖ := by
    rcases (norm_nonneg f).eq_or_lt with hf0 | hf_pos
    · obtain rfl : f = 0 := norm_eq_zero.mp hf0.symm
      simp [err, show (fun _ : J ↦ (0 : ℝ)) = 0 from rfl]
    · rcases hL.eq_or_lt with hL0 | hL_pos
      · obtain ⟨j₀⟩ := ‹Nonempty J›; have h0 := hpt j₀; rw [← hL0] at h0 ⊢; simpa using h0
      · have hdiv : (err / ‖f‖ - Real.sqrt lam) / L ≤
            Metric.infDist (ι z) (Set.range (ι ∘ x)) := by
          refine (Metric.le_infDist (Set.range_nonempty (ι ∘ x))).mpr ?_
          rintro _ ⟨j₀, rfl⟩
          rw [div_le_iff₀' hL_pos, sub_le_iff_le_add, div_le_iff₀ hf_pos]; exact hpt j₀
        rw [div_le_iff₀' hL_pos, sub_le_iff_le_add, div_le_iff₀ hf_pos] at hdiv; exact hdiv
  exact hinf.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left
      (Metric.infDist_le_localFillDistance _ hz hδ) hL) _) (norm_nonneg f))

/-- Strictly positive Tikhonov parameter specialization (`0 < lam`), without injectivity of `x`. -/
theorem abs_sub_regNodalInterpolant_le_of_sqExpKernel_pos {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] {ι : Ω → V} {σOutSq σInSq lam : ℝ} (hOut : 0 ≤ σOutSq) (hIn : 0 < σInSq)
    (hlam : 0 < lam)
    (hK : ∀ a b : Ω, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq (ι a) (ι b))
    (x : J → Ω) {Ω_set : Set V} {δ : ℝ} {z : Ω} (hz : ι z ∈ Ω_set) (hδ : 0 ≤ δ) (f : H) :
    |f z - regNodalInterpolant H x lam (fun j ↦ f (x j)) z| ≤
      (Real.sqrt (2 * σOutSq / σInSq) *
        Metric.localFillDistance (Set.range (ι ∘ x)) Ω_set δ (ι z) + Real.sqrt lam) * ‖f‖ :=
  abs_sub_regNodalInterpolant_le_of_sqExpKernel hOut hIn hlam.le
    (posDef_nodalGramMatrix_add_smul_one x hlam) hK hz hδ f

end SqExpConsistency

section SqExpZeroRegularization

variable {Ω V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- Strictly positive-definite nodal Gram matrix for `RadialBasis.sqExpKernel` (`0 < σOutSq, σInSq`)
under `Function.Injective (ι ∘ x)`. -/
theorem posDef_nodalGramMatrix_of_sqExpKernel {J : Type*} [Finite J] {ι : Ω → V} {σOutSq σInSq : ℝ}
    (hOut : 0 < σOutSq) (hIn : 0 < σInSq)
    (hK : ∀ a b : Ω, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq (ι a) (ι b))
    {x : J → Ω} (hx : Function.Injective (ι ∘ x)) : (nodalGramMatrix H x).PosDef := by
  have heq : nodalGramMatrix H x =
      Matrix.of fun i j : J ↦ RadialBasis.sqExpKernel σOutSq σInSq (ι (x i)) (ι (x j)) := by
    ext i j; exact hK (x i) (x j)
  exact heq ▸ RadialBasis.posDef_sqExpKernel_submatrix hOut hIn hx

/-- **Noiseless (`lam = 0`) Gaussian RBF local fill-distance error bound** along `ι : Ω → V`. -/
theorem abs_sub_regNodalInterpolant_zero_le_of_sqExpKernel {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] {ι : Ω → V} {σOutSq σInSq : ℝ} (hOut : 0 < σOutSq) (hIn : 0 < σInSq)
    (hK : ∀ a b : Ω, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq (ι a) (ι b))
    {x : J → Ω} (hx : Function.Injective (ι ∘ x)) {Ω_set : Set V} {δ : ℝ} {z : Ω}
    (hz : ι z ∈ Ω_set) (hδ : 0 ≤ δ) (f : H) :
    |f z - regNodalInterpolant H x 0 (fun j ↦ f (x j)) z| ≤ Real.sqrt (2 * σOutSq / σInSq) *
      Metric.localFillDistance (Set.range (ι ∘ x)) Ω_set δ (ι z) * ‖f‖ :=
  (abs_sub_regNodalInterpolant_zero_le
    (posDef_nodalGramMatrix_of_sqExpKernel hOut hIn hK hx) f z).trans
    (mul_le_mul_of_nonneg_right
      (powerFunction_le_localFillDistance_of_sqExpKernel hOut.le hIn hK x hz hδ) (norm_nonneg f))

end SqExpZeroRegularization

section SqExpId

variable {V H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Specialization of `powerFunction_le_infDist_of_sqExpKernel` on `V` (`ι = id`). -/
theorem powerFunction_le_infDist_of_sqExpKernel_id [SeminormedAddCommGroup V] [RKHS ℝ H V ℝ]
    {J : Type*} [Fintype J] [Nonempty J] {σOutSq σInSq : ℝ} (hOut : 0 ≤ σOutSq) (hIn : 0 < σInSq)
    (hK : ∀ a b : V, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq a b)
    (x : J → V) (z : V) :
    powerFunction H x z ≤ Real.sqrt (2 * σOutSq / σInSq) * Metric.infDist z (Set.range x) :=
  powerFunction_le_infDist_of_sqExpKernel (ι := id) hOut hIn hK x z

/-- Specialization of `powerFunction_le_localFillDistance_of_sqExpKernel` on `V` (`ι = id`). -/
theorem powerFunction_le_localFillDistance_of_sqExpKernel_id [SeminormedAddCommGroup V]
    [RKHS ℝ H V ℝ] {J : Type*} [Fintype J] [Nonempty J] {σOutSq σInSq : ℝ} (hOut : 0 ≤ σOutSq)
    (hIn : 0 < σInSq)
    (hK : ∀ a b : V, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq a b)
    (x : J → V) {Ω_set : Set V} {δ : ℝ} {z : V} (hz : z ∈ Ω_set) (hδ : 0 ≤ δ) :
    powerFunction H x z ≤
      Real.sqrt (2 * σOutSq / σInSq) * Metric.localFillDistance (Set.range x) Ω_set δ z :=
  powerFunction_le_localFillDistance_of_sqExpKernel (ι := id) hOut hIn hK x hz hδ

/-- Specialization of `abs_sub_regNodalInterpolant_le_of_sqExpKernel` on `V` (`ι = id`). -/
theorem abs_sub_regNodalInterpolant_le_of_sqExpKernel_id [SeminormedAddCommGroup V] [RKHS ℝ H V ℝ]
    {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] {x : J → V} {σOutSq σInSq lam : ℝ}
    (hOut : 0 ≤ σOutSq) (hIn : 0 < σInSq) (hlam : 0 ≤ lam)
    (hA : (nodalGramMatrix H x + lam • 1).PosDef)
    (hK : ∀ a b : V, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq a b)
    {Ω_set : Set V} {δ : ℝ} {z : V} (hz : z ∈ Ω_set) (hδ : 0 ≤ δ) (f : H) :
    |f z - regNodalInterpolant H x lam (fun j ↦ f (x j)) z| ≤ (Real.sqrt (2 * σOutSq / σInSq) *
      Metric.localFillDistance (Set.range x) Ω_set δ z + Real.sqrt lam) * ‖f‖ :=
  abs_sub_regNodalInterpolant_le_of_sqExpKernel (ι := id) hOut hIn hlam hA hK hz hδ f

/-- Specialization of `abs_sub_regNodalInterpolant_zero_le_of_sqExpKernel` on `V` (`ι = id`). -/
theorem abs_sub_regNodalInterpolant_zero_le_of_sqExpKernel_id [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [RKHS ℝ H V ℝ] {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {σOutSq σInSq : ℝ} (hOut : 0 < σOutSq) (hIn : 0 < σInSq)
    (hK : ∀ a b : V, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq a b)
    {x : J → V} (hx : Function.Injective x) {Ω_set : Set V} {δ : ℝ} {z : V} (hz : z ∈ Ω_set)
    (hδ : 0 ≤ δ) (f : H) : |f z - regNodalInterpolant H x 0 (fun j ↦ f (x j)) z| ≤
      Real.sqrt (2 * σOutSq / σInSq) * Metric.localFillDistance (Set.range x) Ω_set δ z * ‖f‖ :=
  abs_sub_regNodalInterpolant_zero_le_of_sqExpKernel (ι := id) hOut hIn hK hx hz hδ f

end SqExpId

section SqExpSubtype

variable {V H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Specialization of `powerFunction_le_localFillDistance_of_sqExpKernel` on `𝒰 : Set V`. -/
theorem powerFunction_le_localFillDistance_of_sqExpKernel_subtype [SeminormedAddCommGroup V]
    {𝒰 : Set V} [RKHS ℝ H 𝒰 ℝ] {J : Type*} [Fintype J] [Nonempty J] {σOutSq σInSq : ℝ}
    (hOut : 0 ≤ σOutSq) (hIn : 0 < σInSq)
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq a.val b.val)
    (x : J → 𝒰) {δ : ℝ} (z : 𝒰) (hδ : 0 ≤ δ) : powerFunction H x z ≤
      Real.sqrt (2 * σOutSq / σInSq) *
        Metric.localFillDistance (Set.range fun j ↦ (x j : V)) 𝒰 δ z.val :=
  powerFunction_le_localFillDistance_of_sqExpKernel (ι := Subtype.val) hOut hIn hK x z.property hδ

/-- Specialization of `abs_sub_regNodalInterpolant_le_of_sqExpKernel` on `𝒰 : Set V`. -/
theorem abs_sub_regNodalInterpolant_le_of_sqExpKernel_subtype [SeminormedAddCommGroup V]
    {𝒰 : Set V} [RKHS ℝ H 𝒰 ℝ] {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {x : J → 𝒰} {σOutSq σInSq lam : ℝ} (hOut : 0 ≤ σOutSq) (hIn : 0 < σInSq) (hlam : 0 ≤ lam)
    (hA : (nodalGramMatrix H x + lam • 1).PosDef)
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq a.val b.val)
    {δ : ℝ} (z : 𝒰) (hδ : 0 ≤ δ) (f : H) :
    |f z - regNodalInterpolant H x lam (fun j ↦ f (x j)) z| ≤ (Real.sqrt (2 * σOutSq / σInSq) *
      Metric.localFillDistance (Set.range fun j ↦ (x j : V)) 𝒰 δ z.val + Real.sqrt lam) * ‖f‖ :=
  abs_sub_regNodalInterpolant_le_of_sqExpKernel (ι :=
      Subtype.val) hOut hIn hlam hA hK z.property hδ f

/-- Specialization of `abs_sub_regNodalInterpolant_zero_le_of_sqExpKernel` on `𝒰 : Set V`. -/
theorem abs_sub_regNodalInterpolant_zero_le_of_sqExpKernel_subtype [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {𝒰 : Set V} [RKHS ℝ H 𝒰 ℝ] {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] {σOutSq σInSq : ℝ} (hOut : 0 < σOutSq) (hIn : 0 < σInSq)
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = RadialBasis.sqExpKernel σOutSq σInSq a.val b.val)
    {x : J → 𝒰} (hx : Function.Injective x) {δ : ℝ} (z : 𝒰) (hδ : 0 ≤ δ) (f : H) :
    |f z - regNodalInterpolant H x 0 (fun j ↦ f (x j)) z| ≤ Real.sqrt (2 * σOutSq / σInSq) *
      Metric.localFillDistance (Set.range fun j ↦ (x j : V)) 𝒰 δ z.val * ‖f‖ :=
  abs_sub_regNodalInterpolant_zero_le_of_sqExpKernel (ι := Subtype.val) hOut hIn hK
    (Subtype.val_injective.comp hx) z.property hδ f

end SqExpSubtype
end RKHS

/-! ### 5. Active Witnesses and Sharpness of Regularization Bias (`0 < lam`) -/

namespace RadialBasis
section Witnesses

/-- **Active two-node interpolation witness on `ℝ`**: in the Kolmogorov RKHS of `sqExpKernel 1 1`
on `ℝ` with distinct nodes `![0, 1] : Fin 2 → ℝ`, the `2 × 2` Gram matrix is strictly positive
definite and `regNodalInterpolant` at `lam = 0` reproduces every `f` at `0` and `1`. -/
theorem sqExpKernel_twoNode_interp_witness :
    let hk := posSemidef_sqExpKernel (V := ℝ) (σOutSq := 1) (σInSq := 1) zero_le_one zero_lt_one
    let _ : RKHS ℝ hk.KolmogorovSpace ℝ ℝ := hk.rkhs
    let x : Fin 2 → ℝ := ![0, 1]
    (RKHS.nodalGramMatrix hk.KolmogorovSpace x).PosDef ∧
      ∀ (f : hk.KolmogorovSpace) (i : Fin 2),
        RKHS.regNodalInterpolant hk.KolmogorovSpace x 0 (fun j ↦ f (x j)) (x i) = f (x i) := by
  intro hk _ x
  have hx : Function.Injective x := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [x]
  have hK : (RKHS.nodalGramMatrix hk.KolmogorovSpace x).PosDef :=
    RKHS.posDef_nodalGramMatrix_of_sqExpKernel (ι := id) zero_lt_one zero_lt_one
      (fun a b ↦ hk.rkhs_kernel_one a b) hx
  exact ⟨hK, fun f i ↦ RKHS.regNodalInterpolant_zero_apply_node hK f i⟩

/-- **Exact Tikhonov bias formula on `ℝ`**: in the Kolmogorov RKHS of `sqExpKernel 1 1` on `ℝ`
with single node `x = fun _ : Fin 1 ↦ 0` and `f = kerFun H 0 1`, for `0 ≤ lam` the error at `0`
equals `lam / (1 + lam)`. -/
theorem sqExpKernel_reg_error_eq_div {lam : ℝ} (hlam : 0 ≤ lam) :
    let hk := posSemidef_sqExpKernel (V := ℝ) (σOutSq := 1) (σInSq := 1) zero_le_one zero_lt_one
    let _ : RKHS ℝ hk.KolmogorovSpace ℝ ℝ := hk.rkhs
    let x : Fin 1 → ℝ := fun _ ↦ 0
    let f : hk.KolmogorovSpace := RKHS.kerFun hk.KolmogorovSpace 0 1
    |f 0 - RKHS.regNodalInterpolant hk.KolmogorovSpace x lam (fun j ↦ f (x j)) 0| =
      lam / (1 + lam) := by
  intro hk _ x f
  have hf0 : f 0 = 1 := by
    change RKHS.kerFun hk.KolmogorovSpace 0 1 0 = 1
    rw [RKHS.kerFun_apply, hk.rkhs_kernel_one, sqExpKernel_self]
  have hG : RKHS.nodalGramMatrix hk.KolmogorovSpace x = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [x]
  have hA : RKHS.nodalGramMatrix hk.KolmogorovSpace x + lam • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (1 + lam) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rw [hG, add_smul, one_smul]
  have hpos : 0 < 1 + lam := by linarith
  have hinv : ((1 + lam) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (1 + lam)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hpos.ne', one_smul]
  have hs0 : RKHS.regNodalInterpolant hk.KolmogorovSpace x lam (fun j ↦ f (x j)) 0 =
      (1 + lam)⁻¹ := by
    rw [RKHS.regNodalInterpolant_apply, hA, hinv]
    simp [x, hf0, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hf0, hs0]
  have hsub : 1 - (1 + lam)⁻¹ = lam / (1 + lam) := by field_simp [hpos.ne']; ring
  rw [hsub, abs_of_nonneg (div_nonneg hlam hpos.le)]

/-- **Sharpness of `lam = 0` (`0 < lam` regularization bias)**: on `V = ℝ` with `Ω_set = {0}` and
`x = fun _ : Fin 1 ↦ 0`, `localFillDistance (range x) {0} δ 0 = 0` for every `δ : ℝ`, yet for
every `0 < lam` the Tikhonov-regularized interpolant incurs strictly positive error at `0`. -/
theorem sqExpKernel_reg_error_pos_of_lam_pos {lam : ℝ} (hlam : 0 < lam) (δ : ℝ) :
    let hk := posSemidef_sqExpKernel (V := ℝ) (σOutSq := 1) (σInSq := 1) zero_le_one zero_lt_one
    let _ : RKHS ℝ hk.KolmogorovSpace ℝ ℝ := hk.rkhs
    let x : Fin 1 → ℝ := fun _ ↦ 0
    let f : hk.KolmogorovSpace := RKHS.kerFun hk.KolmogorovSpace 0 1
    Metric.localFillDistance (Set.range x) {(0 : ℝ)} δ 0 = 0 ∧
      0 < |f 0 - RKHS.regNodalInterpolant hk.KolmogorovSpace x lam (fun j ↦ f (x j)) 0| := by
  intro hk _ x f
  have hrange : Set.range x = {(0 : ℝ)} := by ext t; simp [x]
  refine ⟨?_, ?_⟩
  · rw [hrange]
    refine le_antisymm ?_ (Metric.localFillDistance_nonneg {(0 : ℝ)} {(0 : ℝ)} δ 0)
    rcases ({(0 : ℝ)} ∩ Metric.closedBall (0 : ℝ) δ).eq_empty_or_nonempty with hemp | hne
    · simp [Metric.localFillDistance_def, hemp]
    · have hb : Bornology.IsBounded ({(0 : ℝ)} ∩ Metric.closedBall (0 : ℝ) δ) :=
        Metric.isBounded_closedBall.subset Set.inter_subset_right
      rw [Metric.localFillDistance_def, Metric.fillDistance_le_iff hne hb]
      rintro y ⟨rfl, -⟩; simp
  · rw [sqExpKernel_reg_error_eq_div hlam.le]
    exact div_pos hlam (by linarith)

end Witnesses
end RadialBasis
