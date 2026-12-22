module

public import PaperLib.Optimization.TrustRegion.MoreSorensen
public import PaperLib.Optimization.TrustRegion.SubspaceUpdate
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef

/-!
# Levenberg–Marquardt Damped Normal Equations and Regularized Gauss–Newton Minimization

Finite-dimensional formalization of Levenberg–Marquardt (LM) damped normal equations
`Jᵀ * J + lam • 1`, regularized Gauss–Newton quadratic subproblem minimization, strict descent and
quantitative coercivity bounds, local objective and MSE decrease for differentiable nonlinear
residual maps, Gauss–Newton (`lam → 0⁺`) and steepest-descent (`lam → ∞`) limits, and subsampled
stochastic LM updates with Loewner dominance.

## Main declarations

- **Damped normal & LM step**: `PaperLib.Optimization.lmMatrix`, `PaperLib.Optimization.lmGrad`,
  `PaperLib.Optimization.lmStep`, `PaperLib.Optimization.lmMatrix_isHermitian`,
  `PaperLib.Optimization.lmMatrix_posSemidef`, `PaperLib.Optimization.lmMatrix_posDef`,
  `PaperLib.Optimization.lmMatrix_isUnit`, `PaperLib.Optimization.lmMatrix_mulVec_lmStep`,
  `PaperLib.Optimization.lmStep_eq_zero_iff`.
- **Gauss–Newton subproblem**: `PaperLib.Optimization.lmQuadModel`,
  `PaperLib.Optimization.lmQuadModel_eq_add_trQuadModel`,
  `PaperLib.Optimization.lmQuadModel_sub_lmStep`,
  `PaperLib.Optimization.isMinOn_lmQuadModel_iff`,
  `PaperLib.Optimization.existsUnique_isMinOn_lmQuadModel`,
  `PaperLib.Optimization.lmQuadModel_lmStep_lt_zero`.
- **Descent, coercivity & calculus**: `PaperLib.Optimization.dotProduct_lmGrad_lmStep_neg`,
  `PaperLib.Optimization.lam_mul_dotProduct_lmStep_le`,
  `PaperLib.Optimization.neg_dotProduct_lmGrad_lmStep_le`,
  `PaperLib.Optimization.hasGradientAt_half_norm_sq`,
  `PaperLib.Optimization.hasDerivAt_half_norm_sq_ray`,
  `PaperLib.Optimization.half_norm_sq_lmStep_lt`, `PaperLib.Optimization.mse_lmStep_lt`.
- **Asymptotics**: `PaperLib.Optimization.tendsto_lmStep_nhds_zero`,
  `PaperLib.Optimization.tendsto_lmStep_nhdsGT_zero`,
  `PaperLib.Optimization.tendsto_lmStep_atTop`,
  `PaperLib.Optimization.tendsto_smul_lmStep_atTop`.
- **Subsampled stochastic LM**: `PaperLib.Optimization.subsampledMatrix`,
  `PaperLib.Optimization.subsampledVec`, `PaperLib.Optimization.transpose_mul_eq_sum_rows`,
  `PaperLib.Optimization.stochasticLMMatrix`, `PaperLib.Optimization.stochasticLMMatrix_posDef`,
  `PaperLib.Optimization.stochasticLMMatrix_loewner`, `PaperLib.Optimization.stochasticLMStep`,
  `PaperLib.Optimization.existsUnique_isMinOn_stochasticLMQuadModel`,
  `PaperLib.Optimization.dotProduct_subsampledGrad_stochasticLMStep_neg`,
  `PaperLib.Optimization.half_norm_sq_subsampled_stochasticLMStep_lt`.

## References

- K. Levenberg, *A method for the solution of certain non-linear problems in least squares*,
  Quarterly of Applied Mathematics 2 (1944), 164–168, `doi:10.1090/qam/10666`.
- D. W. Marquardt, *An algorithm for least-squares estimation of nonlinear parameters*,
  J. Soc. Indust. Appl. Math. 11 (1963), 431–441, `doi:10.1137/0111030`.
- J. J. Moré, *The Levenberg–Marquardt algorithm: Implementation and theory*,
  Lecture Notes in Mathematics 630, Springer (1978), 105–116, `doi:10.1007/bfb0067700`.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed.,
  Springer (2006), `doi:10.1007/978-0-387-40065-5`.
* Muhammad Luthfi Shahab, Fidya Almira Suheri, Rudy Kusdiantara, Hadi Susanto, *Physics-informed
  neural networks for high-dimensional solutions and snaking bifurcations in nonlinear
  lattices*, arXiv:2507.09782 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Optimization Set
open scoped Topology

namespace PaperLib.Optimization

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa only [star_trivial] using dotProduct_self_star_nonneg v

/-! ### Damped Normal Equations and Levenberg–Marquardt Step -/

section DampedNormal

variable {m n : Type*}

section

variable [Fintype m]

/-- Least-squares gradient vector `Jᵀ *ᵥ r`. -/
@[expose] def lmGrad (J : Matrix m n ℝ) (r : m → ℝ) : n → ℝ := Jᵀ *ᵥ r

lemma lmGrad_def (J : Matrix m n ℝ) (r : m → ℝ) : lmGrad J r = Jᵀ *ᵥ r := rfl

@[simp, grind =] lemma lmGrad_apply (J : Matrix m n ℝ) (r : m → ℝ) (j : n) :
    lmGrad J r j = ∑ i : m, J i j * r i := by simp [lmGrad, Matrix.mulVec, dotProduct]

@[simp, grind =] lemma lmGrad_zero_right (J : Matrix m n ℝ) : lmGrad J 0 = 0 := by simp [lmGrad]

@[simp, grind =] lemma lmGrad_zero_left (r : m → ℝ) : lmGrad (0 : Matrix m n ℝ) r = 0 := by
  simp [lmGrad]

variable [DecidableEq n]

/-- Levenberg–Marquardt damped normal matrix `Jᵀ * J + lam • 1`, via `ambientCurvature`. -/
@[expose] def lmMatrix (J : Matrix m n ℝ) (lam : ℝ) : Matrix n n ℝ := ambientCurvature J lam

lemma lmMatrix_eq_ambientCurvature (J : Matrix m n ℝ) (lam : ℝ) :
    lmMatrix J lam = ambientCurvature J lam := rfl

lemma lmMatrix_def (J : Matrix m n ℝ) (lam : ℝ) :
    lmMatrix J lam = Jᵀ * J + lam • (1 : Matrix n n ℝ) := ambientCurvature_def J lam

@[simp, grind =] lemma lmMatrix_apply (J : Matrix m n ℝ) (lam : ℝ) (i j : n) :
    lmMatrix J lam i j = (∑ k : m, J k i * J k j) + if i = j then lam else 0 := by
  rw [lmMatrix_def]; simp [Matrix.mul_apply, Matrix.one_apply]

/-- The Levenberg–Marquardt damped normal matrix `lmMatrix J lam` is real symmetric. -/
theorem lmMatrix_isHermitian (J : Matrix m n ℝ) (lam : ℝ) : (lmMatrix J lam).IsHermitian :=
  ambientCurvature_isHermitian J lam

/-- Quadratic-form expansion of `lmMatrix J lam`. -/
theorem lmMatrix_dotProduct_mulVec [Fintype n] (J : Matrix m n ℝ) (lam : ℝ) (x : n → ℝ) :
    x ⬝ᵥ (lmMatrix J lam *ᵥ x) = (J *ᵥ x) ⬝ᵥ (J *ᵥ x) + lam * (x ⬝ᵥ x) :=
  ambientCurvature_dotProduct_mulVec J lam x

/-- For every `0 ≤ lam`, `lmMatrix J lam` is positive semidefinite. -/
theorem lmMatrix_posSemidef [Finite n] (J : Matrix m n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (lmMatrix J lam).PosSemidef := by
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (lmMatrix_isHermitian J lam) fun x ↦ ?_
  simp only [star_trivial, lmMatrix_dotProduct_mulVec]
  exact add_nonneg (dotProduct_self_nonneg (J *ᵥ x)) (mul_nonneg hlam (dotProduct_self_nonneg x))

/-- For every `0 < lam`, `lmMatrix J lam` is positive definite. -/
theorem lmMatrix_posDef [Finite n] (J : Matrix m n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (lmMatrix J lam).PosDef := ambientCurvature_posDef J hlam

end

section

variable [Fintype m] [Fintype n] [DecidableEq n]

/-- For every `0 < lam`, `lmMatrix J lam` is invertible. -/
theorem lmMatrix_isUnit (J : Matrix m n ℝ) {lam : ℝ} (hlam : 0 < lam) : IsUnit (lmMatrix J lam) :=
  (lmMatrix_posDef J hlam).isUnit

/-- For every `0 < lam`, `det (lmMatrix J lam) > 0`. -/
theorem lmMatrix_det_pos (J : Matrix m n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    0 < (lmMatrix J lam).det := (lmMatrix_posDef J hlam).det_pos

/-- For every `0 < lam`, `det (lmMatrix J lam) ≠ 0`. -/
theorem lmMatrix_det_ne_zero (J : Matrix m n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (lmMatrix J lam).det ≠ 0 := ne_of_gt (lmMatrix_det_pos J hlam)

/-- The Levenberg–Marquardt step `-(lmMatrix J lam)⁻¹ *ᵥ (Jᵀ *ᵥ r)`. -/
@[expose] noncomputable def lmStep (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) : n → ℝ :=
  -(lmMatrix J lam)⁻¹ *ᵥ (Jᵀ *ᵥ r)

lemma lmStep_def (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) :
    lmStep J r lam = -(lmMatrix J lam)⁻¹ *ᵥ (Jᵀ *ᵥ r) := rfl

/-- For `0 < lam`, `lmStep J r lam` solves `lmMatrix J lam *ᵥ d = -(Jᵀ *ᵥ r)`. -/
theorem lmMatrix_mulVec_lmStep (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    lmMatrix J lam *ᵥ lmStep J r lam = -(Jᵀ *ᵥ r) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (lmMatrix_isUnit J hlam)
  rw [lmStep_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Uniqueness of the damped normal equation solution for `0 < lam`. -/
theorem lmStep_eq_of_mulVec {J : Matrix m n ℝ} {r : m → ℝ} {lam : ℝ} {d : n → ℝ} (hlam : 0 < lam)
    (hd : lmMatrix J lam *ᵥ d = -(Jᵀ *ᵥ r)) : d = lmStep J r lam := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (lmMatrix_isUnit J hlam)
  rw [← Matrix.one_mulVec d, ← Matrix.nonsing_inv_mul _ hdet, ← Matrix.mulVec_mulVec, hd,
    lmStep_def, Matrix.neg_mulVec, Matrix.mulVec_neg]

/-- Whenever `Jᵀ *ᵥ r = 0`, `lmStep J r lam = 0`. -/
theorem lmStep_zero_grad {J : Matrix m n ℝ} {r : m → ℝ} (lam : ℝ) (hgrad : Jᵀ *ᵥ r = 0) :
    lmStep J r lam = 0 := by rw [lmStep_def, hgrad, Matrix.mulVec_zero]

@[simp, grind =] lemma lmStep_zero_res (J : Matrix m n ℝ) (lam : ℝ) : lmStep J 0 lam = 0 := by
  rw [lmStep_def, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- For `0 < lam`, `lmStep J r lam = 0` iff `Jᵀ *ᵥ r = 0`. -/
theorem lmStep_eq_zero_iff (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    lmStep J r lam = 0 ↔ Jᵀ *ᵥ r = 0 := by
  refine ⟨fun h ↦ ?_, lmStep_zero_grad lam⟩
  have hmul := lmMatrix_mulVec_lmStep J r hlam; rw [h, Matrix.mulVec_zero] at hmul
  exact neg_eq_zero.mp hmul.symm

end

end DampedNormal

/-! ### Regularized Gauss–Newton Quadratic Subproblem -/

section QuadSubproblem

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Regularized Gauss–Newton quadratic subproblem objective:
`(1 / 2) * ((r + J *ᵥ d) ⬝ᵥ (r + J *ᵥ d)) + (lam / 2) * (d ⬝ᵥ d)`. -/
@[expose] noncomputable def lmQuadModel (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) (d : n → ℝ) :
    ℝ :=
  (1 / 2) * ((r + J *ᵥ d) ⬝ᵥ (r + J *ᵥ d)) + (lam / 2) * (d ⬝ᵥ d)

lemma lmQuadModel_def (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) (d : n → ℝ) :
    lmQuadModel J r lam d = (1 / 2) * ((r + J *ᵥ d) ⬝ᵥ (r + J *ᵥ d)) + (lam / 2) * (d ⬝ᵥ d) := rfl

@[simp, grind =] lemma lmQuadModel_zero (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) :
    lmQuadModel J r lam 0 = (1 / 2) * (r ⬝ᵥ r) := by simp [lmQuadModel]

/-- For `0 ≤ lam`, `lmQuadModel J r lam d` is nonnegative. -/
theorem lmQuadModel_nonneg (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (d : n → ℝ) :
    0 ≤ lmQuadModel J r lam d :=
  add_nonneg (mul_nonneg (by norm_num) (dotProduct_self_nonneg _))
    (mul_nonneg (div_nonneg hlam (by norm_num)) (dotProduct_self_nonneg _))

section

variable [DecidableEq n]

/-- Exact translation linking `lmQuadModel` to `Optimization.trQuadModel`. -/
theorem lmQuadModel_eq_add_trQuadModel (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) (d : n → ℝ) :
    lmQuadModel J r lam d = (1 / 2) * (r ⬝ᵥ r) + trQuadModel (lmMatrix J lam) (lmGrad J r) d := by
  have hcross : r ⬝ᵥ (J *ᵥ d) = (Jᵀ *ᵥ r) ⬝ᵥ d := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [lmQuadModel_def, trQuadModel_def, lmGrad_def, lmMatrix_dotProduct_mulVec, add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_comm (J *ᵥ d) r, hcross]
  ring

/-- Exact second-order difference expansion for `lmQuadModel J r lam`. -/
theorem lmQuadModel_sub_eq (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) (z w : n → ℝ) :
    lmQuadModel J r lam w - lmQuadModel J r lam z =
      (lmMatrix J lam *ᵥ z + Jᵀ *ᵥ r) ⬝ᵥ (w - z) +
        (1 / 2) * ((w - z) ⬝ᵥ (lmMatrix J lam *ᵥ (w - z))) := by
  rw [lmQuadModel_eq_add_trQuadModel, lmQuadModel_eq_add_trQuadModel, add_sub_add_left_eq_sub,
    trQuadModel_sub_eq_of_isHermitian (lmMatrix_isHermitian J lam) (lmGrad J r) z w, lmGrad_def]

/-- Exact quadratic excess around `lmStep J r lam` when `0 < lam`. -/
theorem lmQuadModel_sub_lmStep (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (d : n → ℝ) : lmQuadModel J r lam d - lmQuadModel J r lam (lmStep J r lam) =
      (1 / 2) * ((d - lmStep J r lam) ⬝ᵥ (lmMatrix J lam *ᵥ (d - lmStep J r lam))) := by
  rw [lmQuadModel_sub_eq, lmMatrix_mulVec_lmStep J r hlam, neg_add_cancel, zero_dotProduct,
    zero_add]

/-- Global optimality inequality: `lmStep J r lam` minimizes `lmQuadModel J r lam` on `ℝⁿ`. -/
theorem lmQuadModel_lmStep_le (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (d : n → ℝ) : lmQuadModel J r lam (lmStep J r lam) ≤ lmQuadModel J r lam d := by
  have hsub := lmQuadModel_sub_lmStep J r hlam d
  have hpos : 0 ≤ (d - lmStep J r lam) ⬝ᵥ (lmMatrix J lam *ᵥ (d - lmStep J r lam)) := by
    simpa only [star_trivial] using
      (lmMatrix_posDef J hlam).posSemidef.dotProduct_mulVec_nonneg (d - lmStep J r lam)
  linarith

/-- Strict global optimality for every `d ≠ lmStep J r lam` when `0 < lam`. -/
theorem lmQuadModel_lmStep_lt_of_ne (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {d : n → ℝ} (hd : d ≠ lmStep J r lam) :
    lmQuadModel J r lam (lmStep J r lam) < lmQuadModel J r lam d := by
  have hsub := lmQuadModel_sub_lmStep J r hlam d
  have hpos : 0 < (d - lmStep J r lam) ⬝ᵥ (lmMatrix J lam *ᵥ (d - lmStep J r lam)) := by
    simpa only [star_trivial] using
      (lmMatrix_posDef J hlam).dotProduct_mulVec_pos (sub_ne_zero.mpr hd)
  linarith

/-- Characterization of global minimizers of `lmQuadModel J r lam` for `0 < lam`. -/
theorem isMinOn_lmQuadModel_iff (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (d : n → ℝ) : IsMinOn (lmQuadModel J r lam) univ d ↔ d = lmStep J r lam := by
  refine ⟨fun hmin ↦ ?_, fun hd w _ ↦ hd ▸ lmQuadModel_lmStep_le J r hlam w⟩
  by_contra hne
  have hlt := lmQuadModel_lmStep_lt_of_ne J r hlam hne
  have hle : lmQuadModel J r lam d ≤ lmQuadModel J r lam (lmStep J r lam) := hmin (mem_univ _)
  linarith

/-- Exact predicted model decrease achieved by `lmStep J r lam` relative to `0`. -/
theorem lmQuadModel_zero_sub_lmStep (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    lmQuadModel J r lam 0 - lmQuadModel J r lam (lmStep J r lam) =
      (1 / 2) * (lmStep J r lam ⬝ᵥ (lmMatrix J lam *ᵥ lmStep J r lam)) := by
  rw [lmQuadModel_sub_lmStep J r hlam 0, zero_sub, Matrix.mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg]

/-- Strict model decrease at `lmStep` relative to `0` holds iff `Jᵀ *ᵥ r ≠ 0`. -/
theorem lmQuadModel_lmStep_lt_zero (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    lmQuadModel J r lam (lmStep J r lam) < lmQuadModel J r lam 0 ↔ Jᵀ *ᵥ r ≠ 0 := by
  rw [← sub_pos, lmQuadModel_zero_sub_lmStep J r hlam]
  refine ⟨fun hpos hgrad ↦ ?_, fun hgrad ↦ ?_⟩
  · rw [lmStep_zero_grad lam hgrad, Matrix.mulVec_zero, dotProduct_zero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · have hquad : 0 < lmStep J r lam ⬝ᵥ (lmMatrix J lam *ᵥ lmStep J r lam) := by
      simpa only [star_trivial] using
        (lmMatrix_posDef J hlam).dotProduct_mulVec_pos (mt (lmStep_eq_zero_iff J r hlam).mp hgrad)
    linarith

end

/-- Existence and uniqueness of the global minimizer of `lmQuadModel J r lam` for `0 < lam`. -/
theorem existsUnique_isMinOn_lmQuadModel (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃! d, IsMinOn (lmQuadModel J r lam) univ d := by
  classical
  exact ⟨lmStep J r lam, (isMinOn_lmQuadModel_iff J r hlam _).mpr rfl,
    fun d hd ↦ (isMinOn_lmQuadModel_iff J r hlam d).mp hd⟩

end QuadSubproblem

/-! ### Strict Descent, Coercivity Bounds, and Nonlinear Least Squares -/

section DescentAndCalculus

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Exact directional-derivative identity for the LM step when `0 < lam`. -/
theorem dotProduct_lmGrad_lmStep_eq (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    -((Jᵀ *ᵥ r) ⬝ᵥ lmStep J r lam) =
      (J *ᵥ lmStep J r lam) ⬝ᵥ (J *ᵥ lmStep J r lam) +
        lam * (lmStep J r lam ⬝ᵥ lmStep J r lam) := by
  have hdot : lmStep J r lam ⬝ᵥ (lmMatrix J lam *ᵥ lmStep J r lam) =
      -((Jᵀ *ᵥ r) ⬝ᵥ lmStep J r lam) := by
    rw [lmMatrix_mulVec_lmStep J r hlam, dotProduct_neg, dotProduct_comm]
  rw [← hdot, lmMatrix_dotProduct_mulVec]

/-- Strict descent property: for `0 < lam` and `Jᵀ *ᵥ r ≠ 0`, `(Jᵀ *ᵥ r) ⬝ᵥ lmStep J r lam < 0`. -/
theorem dotProduct_lmGrad_lmStep_neg
    (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam) (hgrad : Jᵀ *ᵥ r ≠ 0) :
    (Jᵀ *ᵥ r) ⬝ᵥ lmStep J r lam < 0 := by
  have hquad : 0 < lmStep J r lam ⬝ᵥ (lmMatrix J lam *ᵥ lmStep J r lam) := by
    simpa only [star_trivial] using
      (lmMatrix_posDef J hlam).dotProduct_mulVec_pos (mt (lmStep_eq_zero_iff J r hlam).mp hgrad)
  rw [lmMatrix_dotProduct_mulVec, ← dotProduct_lmGrad_lmStep_eq J r hlam] at hquad
  linarith

/-- Coercivity lower bound: `lam * (d ⬝ᵥ d) ≤ -((Jᵀ *ᵥ r) ⬝ᵥ d)` for `d = lmStep J r lam`. -/
theorem lam_mul_dotProduct_lmStep_le (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    lam * (lmStep J r lam ⬝ᵥ lmStep J r lam) ≤ -((Jᵀ *ᵥ r) ⬝ᵥ lmStep J r lam) := by
  rw [dotProduct_lmGrad_lmStep_eq J r hlam]
  linarith [dotProduct_self_nonneg (J *ᵥ lmStep J r lam)]

/-- Dual coercivity upper bound:
`-((Jᵀ *ᵥ r) ⬝ᵥ lmStep J r lam) ≤ lam⁻¹ * ((Jᵀ *ᵥ r) ⬝ᵥ (Jᵀ *ᵥ r))` for `0 < lam`. -/
theorem neg_dotProduct_lmGrad_lmStep_le (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    -((Jᵀ *ᵥ r) ⬝ᵥ lmStep J r lam) ≤ lam⁻¹ * ((Jᵀ *ᵥ r) ⬝ᵥ (Jᵀ *ᵥ r)) := by
  let g : n → ℝ := Jᵀ *ᵥ r
  let d : n → ℝ := lmStep J r lam
  have hcoerc := lam_mul_dotProduct_lmStep_le J r hlam
  have hsq : 0 ≤ (g + lam • d) ⬝ᵥ (g + lam • d) := dotProduct_self_nonneg _
  have hexp : (g + lam • d) ⬝ᵥ (g + lam • d) =
      g ⬝ᵥ g + 2 * lam * (g ⬝ᵥ d) + lam ^ 2 * (d ⬝ᵥ d) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm d g]; ring
  have hmul : lam ^ 2 * (d ⬝ᵥ d) ≤ -lam * (g ⬝ᵥ d) := by nlinarith
  have hbound : lam * (-(g ⬝ᵥ d)) ≤ g ⬝ᵥ g := by nlinarith
  calc -(g ⬝ᵥ d) = lam⁻¹ * (lam * (-(g ⬝ᵥ d))) := by field_simp [ne_of_gt hlam]
    _ ≤ lam⁻¹ * (g ⬝ᵥ g) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (le_of_lt hlam))

section NonlinearCalc

variable {F : EuclideanSpace ℝ n → EuclideanSpace ℝ m}
  {f' : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m} {w : EuclideanSpace ℝ n} {J : Matrix m n ℝ}

private lemma hasFDerivAt_half_norm_sq_aux (hf : HasFDerivAt F f' w)
    (hJ : J = LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
      (EuclideanSpace.basisFun m ℝ).toBasis f'.toLinearMap) :
    HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ‖F x‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (WithLp.toLp 2 (Jᵀ *ᵥ (F w).ofLp))) w := by
  have hlin : ((1 / 2 : ℝ) • (2 • (innerSL ℝ (F w)).comp f')) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (WithLp.toLp 2 (Jᵀ *ᵥ (F w).ofLp)) := by
    ext u
    have hJu : f' u = WithLp.toLp 2 (J *ᵥ u.ofLp) := by
      have htoLin : Matrix.toEuclideanLin J = f'.toLinearMap := by
        rw [hJ, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
      exact (congrArg (fun L ↦ L u) htoLin).symm.trans (Matrix.toLpLin_apply 2 2 J u)
    change (1 / 2 : ℝ) * (2 • inner ℝ (F w) (f' u)) =
      inner ℝ (WithLp.toLp 2 (Jᵀ *ᵥ (F w).ofLp)) u
    rw [hJu, nsmul_eq_mul, Nat.cast_ofNat, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial,
      dotProduct_comm _ (F w).ofLp, dotProduct_comm _ (Jᵀ *ᵥ _), Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    ring
  simpa only [hlin] using (hf.norm_sq).const_mul (1 / 2 : ℝ)

/-- Gradient of `x ↦ (1 / 2) * ‖F x‖ ^ 2` at `w` in terms of the Jacobian matrix `J`. -/
theorem hasGradientAt_half_norm_sq (hf : HasFDerivAt F f' w)
    (hJ : J = LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
      (EuclideanSpace.basisFun m ℝ).toBasis f'.toLinearMap) :
    HasGradientAt (fun x ↦ (1 / 2 : ℝ) * ‖F x‖ ^ 2) (WithLp.toLp 2 (Jᵀ *ᵥ (F w).ofLp)) w := by
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (hasFDerivAt_half_norm_sq_aux hf hJ).hasGradientAt

/-- Directional derivative along a ray `t ↦ w + t • WithLp.toLp 2 d` at `t = 0`. -/
theorem hasDerivAt_half_norm_sq_ray (hf : HasFDerivAt F f' w)
    (hJ : J = LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
      (EuclideanSpace.basisFun m ℝ).toBasis f'.toLinearMap) (d : n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖F (w + t • WithLp.toLp 2 d)‖ ^ 2)
      ((Jᵀ *ᵥ (F w).ofLp) ⬝ᵥ d) 0 := by
  have hray : HasDerivAt (fun t : ℝ ↦ w + t • WithLp.toLp 2 d) (WithLp.toLp 2 d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 d)).const_add w
  have hf_at : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ‖F x‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (WithLp.toLp 2 (Jᵀ *ᵥ (F w).ofLp)))
      (w + (0 : ℝ) • WithLp.toLp 2 d) := by
    simpa only [zero_smul, add_zero] using hasFDerivAt_half_norm_sq_aux hf hJ
  have hval : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)
      (WithLp.toLp 2 (Jᵀ *ᵥ (F w).ofLp))) (WithLp.toLp 2 d) = (Jᵀ *ᵥ (F w).ofLp) ⬝ᵥ d := by
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_toLp_toLp, star_trivial,
      dotProduct_comm]
  simpa only [Function.comp_def, hval] using hf_at.comp_hasDerivAt 0 hray

private lemma exists_pos_Ioo_lt_of_hasDerivAt_neg {g : ℝ → ℝ} {c : ℝ}
    (hg : HasDerivAt g c 0) (hc : c < 0) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, g t < g 0 := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioi (0 : ℝ) → slope g 0 t < 0 := eventually_nhdsWithin_iff.mp
    (((hasDerivAt_iff_tendsto_slope.mp hg).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).eventually (gt_mem_nhds hc))
  obtain ⟨t₀, ht₀_pos, ht₀⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨t₀, ht₀_pos, fun t ht ↦ ?_⟩
  have hlt := ht₀ (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2) ht.1
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht.1, zero_mul] at hlt; linarith

/-- Local strict decrease of `(1 / 2) * ‖F x‖ ^ 2` along the LM step direction. -/
theorem half_norm_sq_lmStep_lt (hf : HasFDerivAt F f' w)
    (hJ : J = LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
      (EuclideanSpace.basisFun m ℝ).toBasis f'.toLinearMap)
    {lam : ℝ} (hlam : 0 < lam) (hgrad : Jᵀ *ᵥ (F w).ofLp ≠ 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀,
      (1 / 2 : ℝ) * ‖F (w + t • WithLp.toLp 2 (lmStep J (F w).ofLp lam))‖ ^ 2 <
        (1 / 2 : ℝ) * ‖F w‖ ^ 2 := by
  simpa using exists_pos_Ioo_lt_of_hasDerivAt_neg
    (hasDerivAt_half_norm_sq_ray hf hJ (lmStep J (F w).ofLp lam))
    (dotProduct_lmGrad_lmStep_neg J (F w).ofLp hlam hgrad)

/-- Local strict decrease of the MSE `‖F x‖ ^ 2 / Fintype.card m` along the LM step. -/
theorem mse_lmStep_lt [Nonempty m] (hf : HasFDerivAt F f' w)
    (hJ : J = LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
      (EuclideanSpace.basisFun m ℝ).toBasis f'.toLinearMap)
    {lam : ℝ} (hlam : 0 < lam) (hgrad : Jᵀ *ᵥ (F w).ofLp ≠ 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀,
      ‖F (w + t • WithLp.toLp 2 (lmStep J (F w).ofLp lam))‖ ^ 2 / (Fintype.card m : ℝ) <
        ‖F w‖ ^ 2 / (Fintype.card m : ℝ) := by
  obtain ⟨t₀, ht₀_pos, ht₀⟩ := half_norm_sq_lmStep_lt hf hJ hlam hgrad
  exact ⟨t₀, ht₀_pos, fun t ht ↦ by
    have hlt := ht₀ t ht
    rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)]; linarith⟩

end NonlinearCalc

end DescentAndCalculus

/-! ### Gauss–Newton and Steepest-Descent Asymptotic Limits -/

section AsymptoticLimits

/-- When `J : Matrix n n ℝ` is invertible, `lmStep J r lam → -J⁻¹ *ᵥ r` as `lam → 0`. -/
theorem tendsto_lmStep_nhds_zero {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} (hJ : IsUnit J) (r : n → ℝ) :
    Tendsto (fun lam ↦ lmStep J r lam) (𝓝 0) (𝓝 (-J⁻¹ *ᵥ r)) := by
  have hJtJ : IsUnit (Jᵀ * J) := ((Matrix.isUnit_transpose (A := J)).mpr hJ).mul hJ
  have hdetJ := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  have hdetJtJ := (Matrix.isUnit_iff_isUnit_det (Jᵀ * J)).mp hJtJ
  have hcont_inv : ContinuousAt Inv.inv (Jᵀ * J) := continuousAt_matrix_inv (Jᵀ * J)
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdetJtJ.ne_zero)
  have hcont_mat : Continuous (lmMatrix J) := by
    rw [show lmMatrix J = fun lam : ℝ ↦ Jᵀ * J + lam • (1 : Matrix n n ℝ)
      from funext (lmMatrix_def J)]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hmat0 : lmMatrix J 0 = Jᵀ * J := by rw [lmMatrix_def, zero_smul, add_zero]
  have htend_step : Tendsto (fun lam ↦ -(lmMatrix J lam)⁻¹ *ᵥ (Jᵀ *ᵥ r))
      (𝓝 0) (𝓝 (-(Jᵀ * J)⁻¹ *ᵥ (Jᵀ *ᵥ r))) :=
    (continuous_id.neg.matrix_mulVec continuous_const).continuousAt.tendsto.comp
      (hcont_inv.tendsto.comp (hmat0 ▸ hcont_mat.continuousAt.tendsto))
  have hsolve : (Jᵀ * J) *ᵥ (J⁻¹ *ᵥ r) = Jᵀ *ᵥ r := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetJ, Matrix.mul_one]
  have hgn : (Jᵀ * J)⁻¹ *ᵥ (Jᵀ *ᵥ r) = J⁻¹ *ᵥ r := by
    rw [← hsolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetJtJ, Matrix.one_mulVec]
  simpa only [lmStep_def, Matrix.neg_mulVec, hgn] using htend_step

/-- When `J : Matrix n n ℝ` is invertible, `lmStep J r lam → -J⁻¹ *ᵥ r` as `lam → 0⁺`. -/
theorem tendsto_lmStep_nhdsGT_zero {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} (hJ : IsUnit J) (r : n → ℝ) :
    Tendsto (fun lam ↦ lmStep J r lam) (𝓝[>] 0) (𝓝 (-J⁻¹ *ᵥ r)) :=
  (tendsto_lmStep_nhds_zero hJ r).mono_left nhdsWithin_le_nhds

/-- For arbitrary `J : Matrix m n ℝ` and `r : m → ℝ`, `lmStep J r lam → 0` as `lam → +∞`. -/
theorem tendsto_lmStep_atTop {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) (r : m → ℝ) : Tendsto (fun lam ↦ lmStep J r lam) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]; intro i
  set C : ℝ := (Jᵀ *ᵥ r) ⬝ᵥ (Jᵀ *ᵥ r)
  have hsq_tend : Tendsto (fun lam : ℝ ↦ C / lam ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hle_ev : ∀ᶠ lam in atTop, (lmStep J r lam i) ^ 2 ≤ C / lam ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hcomb := le_trans (lam_mul_dotProduct_lmStep_le J r hlam)
      (neg_dotProduct_lmGrad_lmStep_le J r hlam)
    have hdot_le : lmStep J r lam ⬝ᵥ lmStep J r lam ≤ C / lam ^ 2 := by
      calc lmStep J r lam ⬝ᵥ lmStep J r lam
          = lam⁻¹ * (lam * (lmStep J r lam ⬝ᵥ lmStep J r lam)) := by field_simp [ne_of_gt hlam]
        _ ≤ lam⁻¹ * (lam⁻¹ * C) := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (le_of_lt hlam))
        _ = C / lam ^ 2 := by ring
    exact le_trans (by simpa only [dotProduct, ← pow_two] using
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (lmStep J r lam j)) (Finset.mem_univ i)) hdot_le
  have hzero_sq := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq_tend
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hle_ev
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hzero_sq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨M, fun lam hlam ↦ ?_⟩
  have hlt := hM lam hlam
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
  rw [Pi.zero_apply, Real.dist_eq, sub_zero]
  nlinarith [abs_nonneg (lmStep J r lam i), sq_abs (lmStep J r lam i)]

/-- Steepest-descent limit: `lam • lmStep J r lam → -(Jᵀ *ᵥ r)` as `lam → +∞`. -/
theorem tendsto_smul_lmStep_atTop {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) (r : m → ℝ) :
    Tendsto (fun lam ↦ lam • lmStep J r lam) atTop (𝓝 (-(Jᵀ *ᵥ r))) := by
  have hev : (fun lam ↦ lam • lmStep J r lam) =ᶠ[atTop]
      fun lam ↦ -(Jᵀ *ᵥ r) - (Jᵀ * J) *ᵥ lmStep J r lam := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hstat := lmMatrix_mulVec_lmStep J r hlam
    rw [lmMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hstat
    ext i; have hi := congrFun hstat i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
    linarith
  have htend : Tendsto (fun lam ↦ -(Jᵀ *ᵥ r) - (Jᵀ * J) *ᵥ lmStep J r lam)
      atTop (𝓝 (-(Jᵀ *ᵥ r) - (Jᵀ * J) *ᵥ 0)) := tendsto_const_nhds.sub
    ((continuous_const.matrix_mulVec continuous_id).continuousAt.tendsto.comp
      (tendsto_lmStep_atTop J r))
  rw [Matrix.mulVec_zero, sub_zero] at htend; exact htend.congr' hev.symm

end AsymptoticLimits

/-! ### Subsampled Stochastic Levenberg–Marquardt Updates -/

section SubsampledLM

variable {m n : Type*}

/-- Row-subsampled Jacobian matrix `J.submatrix Subtype.val id` restricted to `S : Finset m`. -/
@[expose] def subsampledMatrix (J : Matrix m n ℝ) (S : Finset m) : Matrix S n ℝ :=
  J.submatrix Subtype.val id

lemma subsampledMatrix_def (J : Matrix m n ℝ) (S : Finset m) :
    subsampledMatrix J S = J.submatrix Subtype.val id := rfl

@[simp, grind =] lemma subsampledMatrix_apply (J : Matrix m n ℝ) (S : Finset m) (i : S) (j : n) :
    subsampledMatrix J S i j = J i.val j := rfl

/-- Row-subsampled residual vector `r ∘ Subtype.val` restricted to `S : Finset m`. -/
@[expose] def subsampledVec (r : m → ℝ) (S : Finset m) : S → ℝ := r ∘ Subtype.val

lemma subsampledVec_def (r : m → ℝ) (S : Finset m) : subsampledVec r S = r ∘ Subtype.val := rfl

@[simp, grind =] lemma subsampledVec_apply (r : m → ℝ) (S : Finset m) (i : S) :
    subsampledVec r S i = r i.val := rfl

@[simp, grind =] lemma subsampledVec_zero (S : Finset m) : subsampledVec (0 : m → ℝ) S = 0 := rfl

/-- Outer-product decomposition `Jᵀ * J = ∑ i : m, Matrix.vecMulVec (J i) (J i)`. -/
theorem transpose_mul_eq_sum_rows [Fintype m] (J : Matrix m n ℝ) :
    Jᵀ * J = ∑ i : m, Matrix.vecMulVec (J i) (J i) := by
  ext a b; simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.sum_apply]

/-- Outer-product decomposition of the subsampled normal matrix over `S : Finset m`. -/
theorem subsampledMatrix_transpose_mul (J : Matrix m n ℝ) (S : Finset m) :
    (subsampledMatrix J S)ᵀ * subsampledMatrix J S = ∑ i ∈ S, Matrix.vecMulVec (J i) (J i) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, subsampledMatrix_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply]
  exact Finset.sum_coe_sort S fun i ↦ J i a * J i b

/-- Row-sum formula for the subsampled gradient `(subsampledMatrix J S)ᵀ *ᵥ subsampledVec r S`. -/
theorem subsampledMatrix_transpose_mulVec (J : Matrix m n ℝ) (r : m → ℝ) (S : Finset m) :
    (subsampledMatrix J S)ᵀ *ᵥ subsampledVec r S = ∑ i ∈ S, r i • J i := by
  ext a
  simp only [Matrix.mulVec, Matrix.transpose_apply, subsampledMatrix_apply, subsampledVec_apply,
    dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simpa only [mul_comm] using Finset.sum_coe_sort S fun i ↦ J i a * r i

section

variable [DecidableEq n]

/-- Subsampled / mini-batch stochastic Levenberg–Marquardt matrix. -/
@[expose] def stochasticLMMatrix (J : Matrix m n ℝ) (S : Finset m) (lam : ℝ) : Matrix n n ℝ :=
  lmMatrix (subsampledMatrix J S) lam

lemma stochasticLMMatrix_def (J : Matrix m n ℝ) (S : Finset m) (lam : ℝ) :
    stochasticLMMatrix J S lam = lmMatrix (subsampledMatrix J S) lam := rfl

/-- Outer-product sum formula for `stochasticLMMatrix J S lam`. -/
theorem stochasticLMMatrix_eq_sum (J : Matrix m n ℝ) (S : Finset m) (lam : ℝ) :
    stochasticLMMatrix J S lam =
      (∑ i ∈ S, Matrix.vecMulVec (J i) (J i)) + lam • (1 : Matrix n n ℝ) := by
  rw [stochasticLMMatrix_def, lmMatrix_def, subsampledMatrix_transpose_mul]

@[simp, grind =] lemma stochasticLMMatrix_apply (J : Matrix m n ℝ) (S : Finset m) (lam : ℝ)
    (a b : n) : stochasticLMMatrix J S lam a b = (∑ i ∈ S, J i a * J i b) +
      if a = b then lam else 0 := by
  rw [stochasticLMMatrix_eq_sum]; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply]

@[simp, grind =] lemma stochasticLMMatrix_empty (J : Matrix m n ℝ) (lam : ℝ) :
    stochasticLMMatrix J ∅ lam = lam • (1 : Matrix n n ℝ) := by
  rw [stochasticLMMatrix_eq_sum, Finset.sum_empty, zero_add]

@[simp, grind =] lemma stochasticLMMatrix_univ [Fintype m] (J : Matrix m n ℝ) (lam : ℝ) :
    stochasticLMMatrix J Finset.univ lam = lmMatrix J lam := by
  rw [stochasticLMMatrix_eq_sum, lmMatrix_def, transpose_mul_eq_sum_rows]

/-- Symmetry of `stochasticLMMatrix J S lam`. -/
theorem stochasticLMMatrix_isHermitian (J : Matrix m n ℝ) (S : Finset m) (lam : ℝ) :
    (stochasticLMMatrix J S lam).IsHermitian := lmMatrix_isHermitian (subsampledMatrix J S) lam

/-- Positive definiteness of `stochasticLMMatrix J S lam` for any `S` and `0 < lam`. -/
theorem stochasticLMMatrix_posDef [Finite n] (J : Matrix m n ℝ) (S : Finset m) {lam : ℝ}
    (hlam : 0 < lam) : (stochasticLMMatrix J S lam).PosDef :=
  lmMatrix_posDef (subsampledMatrix J S) hlam

/-- Invertibility of `stochasticLMMatrix J S lam` for any `S` and `0 < lam`. -/
theorem stochasticLMMatrix_isUnit [Fintype n] (J : Matrix m n ℝ) (S : Finset m) {lam : ℝ}
    (hlam : 0 < lam) : IsUnit (stochasticLMMatrix J S lam) :=
  lmMatrix_isUnit (subsampledMatrix J S) hlam

/-- Whenever `S ⊆ T`, `stochasticLMMatrix J T lam - stochasticLMMatrix J S lam` is PSD. -/
theorem posSemidef_stochasticLMMatrix_sub (J : Matrix m n ℝ) {S T : Finset m}
    (hST : S ⊆ T) (lam : ℝ) :
    (stochasticLMMatrix J T lam - stochasticLMMatrix J S lam).PosSemidef := by
  classical
  rw [stochasticLMMatrix_eq_sum, stochasticLMMatrix_eq_sum, add_sub_add_right_eq_sub,
    ← Finset.sum_sdiff hST, add_sub_cancel_right]
  exact Matrix.posSemidef_sum (T \ S) fun i _ ↦
    by simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (J i)

/-- Loewner quadratic-form monotonicity across nested mini-batches `S ⊆ T`. -/
theorem stochasticLMMatrix_mono [Fintype n] (J : Matrix m n ℝ) {S T : Finset m} (hST : S ⊆ T)
    (lam : ℝ) (x : n → ℝ) :
    x ⬝ᵥ (stochasticLMMatrix J S lam *ᵥ x) ≤ x ⬝ᵥ (stochasticLMMatrix J T lam *ᵥ x) := by
  have hnn := (posSemidef_stochasticLMMatrix_sub J hST lam).dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn; linarith

/-- Full-batch dominance: `lmMatrix J lam - stochasticLMMatrix J S lam` is positive semidefinite. -/
theorem posSemidef_lmMatrix_sub_stochasticLMMatrix [Fintype m] (J : Matrix m n ℝ)
    (S : Finset m) (lam : ℝ) : (lmMatrix J lam - stochasticLMMatrix J S lam).PosSemidef :=
  stochasticLMMatrix_univ J lam ▸ posSemidef_stochasticLMMatrix_sub J (Finset.subset_univ S) lam

/-- Loewner dominance: `x ⬝ᵥ (stochasticLMMatrix J S lam *ᵥ x) ≤ x ⬝ᵥ (lmMatrix J lam *ᵥ x)`. -/
theorem stochasticLMMatrix_loewner [Fintype m] [Fintype n] (J : Matrix m n ℝ) (S : Finset m)
    (lam : ℝ) (x : n → ℝ) :
    x ⬝ᵥ (stochasticLMMatrix J S lam *ᵥ x) ≤ x ⬝ᵥ (lmMatrix J lam *ᵥ x) :=
  stochasticLMMatrix_univ J lam ▸ stochasticLMMatrix_mono J (Finset.subset_univ S) lam x

end

section

variable [Fintype n] [DecidableEq n]

/-- Subsampled / mini-batch stochastic Levenberg–Marquardt step. -/
@[expose] noncomputable def stochasticLMStep (J : Matrix m n ℝ) (r : m → ℝ) (S : Finset m)
    (lam : ℝ) : n → ℝ := lmStep (subsampledMatrix J S) (subsampledVec r S) lam

lemma stochasticLMStep_def (J : Matrix m n ℝ) (r : m → ℝ) (S : Finset m) (lam : ℝ) :
    stochasticLMStep J r S lam = lmStep (subsampledMatrix J S) (subsampledVec r S) lam := rfl

@[simp, grind =] lemma stochasticLMStep_empty (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) :
    stochasticLMStep J r ∅ lam = 0 :=
  lmStep_zero_grad lam (by ext i; simp [Matrix.mulVec, dotProduct])

@[simp, grind =] lemma stochasticLMStep_univ [Fintype m] (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) :
    stochasticLMStep J r Finset.univ lam = lmStep J r lam := by
  have hgrad : (subsampledMatrix J Finset.univ)ᵀ *ᵥ subsampledVec r Finset.univ = Jᵀ *ᵥ r := by
    rw [subsampledMatrix_transpose_mulVec]; ext a; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [stochasticLMStep_def, lmStep_def, lmStep_def, ← stochasticLMMatrix_def,
    stochasticLMMatrix_univ, hgrad]

/-- For `0 < lam`, `stochasticLMStep J r S lam` solves the subsampled damped normal equation. -/
theorem stochasticLMMatrix_mulVec_stochasticLMStep
    (J : Matrix m n ℝ) (r : m → ℝ) (S : Finset m) {lam : ℝ} (hlam : 0 < lam) :
    stochasticLMMatrix J S lam *ᵥ stochasticLMStep J r S lam =
      -((subsampledMatrix J S)ᵀ *ᵥ subsampledVec r S) :=
  lmMatrix_mulVec_lmStep (subsampledMatrix J S) (subsampledVec r S) hlam

/-- For `0 < lam`, `stochasticLMStep J r S lam = 0` iff the mini-batch gradient vanishes. -/
theorem stochasticLMStep_eq_zero_iff
    (J : Matrix m n ℝ) (r : m → ℝ) (S : Finset m) {lam : ℝ} (hlam : 0 < lam) :
    stochasticLMStep J r S lam = 0 ↔ (subsampledMatrix J S)ᵀ *ᵥ subsampledVec r S = 0 :=
  lmStep_eq_zero_iff (subsampledMatrix J S) (subsampledVec r S) hlam

/-- Characterization of global minimizers of the mini-batch regularized Gauss–Newton model. -/
theorem isMinOn_stochasticLMQuadModel_iff
    (J : Matrix m n ℝ) (r : m → ℝ) (S : Finset m) {lam : ℝ} (hlam : 0 < lam) (d : n → ℝ) :
    IsMinOn (lmQuadModel (subsampledMatrix J S) (subsampledVec r S) lam) univ d ↔
      d = stochasticLMStep J r S lam :=
  isMinOn_lmQuadModel_iff (subsampledMatrix J S) (subsampledVec r S) hlam d

/-- Strict mini-batch descent whenever `0 < lam` and the subsampled gradient is nonzero. -/
theorem dotProduct_subsampledGrad_stochasticLMStep_neg
    (J : Matrix m n ℝ) (r : m → ℝ) (S : Finset m) {lam : ℝ} (hlam : 0 < lam)
    (hgrad : (subsampledMatrix J S)ᵀ *ᵥ subsampledVec r S ≠ 0) :
    ((subsampledMatrix J S)ᵀ *ᵥ subsampledVec r S) ⬝ᵥ stochasticLMStep J r S lam < 0 :=
  dotProduct_lmGrad_lmStep_neg (subsampledMatrix J S) (subsampledVec r S) hlam hgrad

end

/-- Existence and uniqueness of the mini-batch regularized Gauss–Newton model minimizer. -/
theorem existsUnique_isMinOn_stochasticLMQuadModel [Fintype n]
    (J : Matrix m n ℝ) (r : m → ℝ) (S : Finset m) {lam : ℝ} (hlam : 0 < lam) :
    ∃! d, IsMinOn (lmQuadModel (subsampledMatrix J S) (subsampledVec r S) lam) univ d := by
  classical
  exact existsUnique_isMinOn_lmQuadModel (subsampledMatrix J S) (subsampledVec r S) hlam

private noncomputable def subsampledProjCLM [Fintype m] (S : Finset m) :
    EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 (subsampledVec y.ofLp S)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Strict local mini-batch decrease for a differentiable nonlinear residual map `F` on `S`. -/
theorem half_norm_sq_subsampled_stochasticLMStep_lt [Fintype m] [Fintype n] [DecidableEq n]
    {F : EuclideanSpace ℝ n → EuclideanSpace ℝ m} {f' : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m}
    {w : EuclideanSpace ℝ n} (hf : HasFDerivAt F f' w) {J : Matrix m n ℝ}
    (hJ : J = LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
      (EuclideanSpace.basisFun m ℝ).toBasis f'.toLinearMap)
    (S : Finset m) {lam : ℝ} (hlam : 0 < lam)
    (hgrad : (subsampledMatrix J S)ᵀ *ᵥ subsampledVec (F w).ofLp S ≠ 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀,
      (1 / 2 : ℝ) * ∑ i ∈ S, ((F (w + t • WithLp.toLp 2
          (stochasticLMStep J (F w).ofLp S lam))).ofLp i) ^ 2 <
        (1 / 2 : ℝ) * ∑ i ∈ S, ((F w).ofLp i) ^ 2 := by
  let P := subsampledProjCLM S
  have hcomp : HasFDerivAt (fun x ↦ P (F x)) (P.comp f') w := P.hasFDerivAt.comp w hf
  have hJ_sub : subsampledMatrix J S =
      LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
        (EuclideanSpace.basisFun S ℝ).toBasis (P.comp f').toLinearMap := by
    ext i j
    have hf_entry : (f' (EuclideanSpace.basisFun n ℝ j)).ofLp i.val = J i.val j := by
      rw [hJ, LinearMap.toMatrix_apply]; rfl
    rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
    exact hf_entry.symm
  have hp_eq : (P (F w)).ofLp = subsampledVec (F w).ofLp S := rfl
  obtain ⟨t₀, ht₀_pos, ht₀⟩ := half_norm_sq_lmStep_lt hcomp hJ_sub hlam hgrad
  have hsum_eq : ∀ x : EuclideanSpace ℝ n, ‖P (F x)‖ ^ 2 = ∑ i ∈ S, ((F x).ofLp i) ^ 2 :=
    fun x ↦ by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [P, subsampledProjCLM, subsampledVec] using
        Finset.sum_coe_sort S fun i ↦ ((F x).ofLp i) ^ 2
  exact ⟨t₀, ht₀_pos, fun t ht ↦ by
    simpa only [hsum_eq, hp_eq, stochasticLMStep_def] using ht₀ t ht⟩

end SubsampledLM

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Underdetermined rank-deficient `1 × 2` Jacobian witness (`J = [[1, 1]]`, `r = [2]`, `lam = 1`):
`Jᵀ * J` is singular (`det = 0`), yet `lmMatrix J 1` is SPD and `lmStep` gives strict descent. -/
private theorem lm_underdetermined_rank_deficient_witness :
    let J : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let r : Fin 1 → ℝ := ![2]
    let d : Fin 2 → ℝ := ![-2 / 3, -2 / 3]
    (Jᵀ * J).det = 0 ∧ ¬ IsUnit (Jᵀ * J) ∧ ¬ (Jᵀ * J).PosDef ∧ (lmMatrix J 1).PosDef ∧
      IsUnit (lmMatrix J 1) ∧ lmStep J r 1 = d ∧ (Jᵀ *ᵥ r) ⬝ᵥ lmStep J r 1 < 0 ∧
      lmQuadModel J r 1 (lmStep J r 1) < lmQuadModel J r 1 0 := by
  intro J r d
  have hdet0 : (Jᵀ * J).det = 0 := by rw [Matrix.det_fin_two]; simp [J, Matrix.mul_apply]
  have hnot_u : ¬ IsUnit (Jᵀ * J) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet0]; exact not_isUnit_zero
  have hstep : lmStep J r 1 = d := (lmStep_eq_of_mulVec zero_lt_one (by
    ext i; fin_cases i <;> · simp [J, r, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    )).symm
  have hgrad : Jᵀ *ᵥ r ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0; simp [J, r, Matrix.mulVec, dotProduct] at h00
  exact ⟨hdet0, hnot_u, fun h ↦ hnot_u h.isUnit, lmMatrix_posDef J zero_lt_one,
    lmMatrix_isUnit J zero_lt_one, hstep, dotProduct_lmGrad_lmStep_neg J r zero_lt_one hgrad,
    (lmQuadModel_lmStep_lt_zero J r zero_lt_one).mpr hgrad⟩

/-- Stationary nonzero-residual witness (`J = [[1], [0]]`, `r = (0, 3) ≠ 0`):
`Jᵀ *ᵥ r = 0`, `lmStep J r 1 = 0`, `0` minimizes `lmQuadModel J r 1`, and strict decrease fails. -/
private theorem lm_stationary_orthogonal_residual_witness :
    let J : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let r : Fin 2 → ℝ := ![0, 3]
    r ≠ 0 ∧ Jᵀ *ᵥ r = 0 ∧ lmStep J r 1 = 0 ∧ IsMinOn (lmQuadModel J r 1) univ 0 ∧
      lmQuadModel J r 1 (lmStep J r 1) = lmQuadModel J r 1 0 := by
  intro J r
  have hr : r ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 1; simp [r] at h1
  have hgrad : Jᵀ *ᵥ r = 0 := by ext i; fin_cases i; simp [J, r, Matrix.mulVec, dotProduct]
  have hstep : lmStep J r 1 = 0 := lmStep_zero_grad 1 hgrad
  exact ⟨hr, hgrad, hstep, (isMinOn_lmQuadModel_iff J r zero_lt_one 0).mpr hstep.symm,
    by rw [hstep]⟩

/-- Damping-positivity sharpness witness on `Fin 1 × Fin 2` (`J = [[1, 1]]`):
at `lam = 0` and `lam = -2`, `lmMatrix J lam` fails both `PosDef` and `IsUnit`. -/
private theorem lm_damping_positivity_sharpness_witness :
    let J : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    ¬ (lmMatrix J 0).PosDef ∧ ¬ IsUnit (lmMatrix J 0) ∧
      ¬ (lmMatrix J (-2)).PosDef ∧ ¬ IsUnit (lmMatrix J (-2)) := by
  intro J
  have hnot_u0 : ¬ IsUnit (lmMatrix J 0) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [J]
  have hnot_u2 : ¬ IsUnit (lmMatrix J (-2)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    have hdet2 : (lmMatrix J (-2)) 0 0 * (lmMatrix J (-2)) 1 1 -
        (lmMatrix J (-2)) 0 1 * (lmMatrix J (-2)) 1 0 = 0 := by simp [J]; norm_num
    rw [hdet2]; exact not_isUnit_zero
  exact ⟨fun h ↦ hnot_u0 h.isUnit, hnot_u0, fun h ↦ hnot_u2 h.isUnit, hnot_u2⟩

/-- Subsampled stochastic LM witness on `Fin 2 × Fin 2` (`J = 1`, `r = (2, 4)`, `S = {0}`):
`stochasticLMMatrix J S 1` is SPD, `stochasticLMStep J r S 1 = (-1, 0)`, strict Loewner gap and
strict mini-batch descent hold. -/
private theorem stochasticLM_subsampled_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := 1
    let r : Fin 2 → ℝ := ![2, 4]
    let S : Finset (Fin 2) := {0}
    let d : Fin 2 → ℝ := ![-1, 0]
    (stochasticLMMatrix J S 1).PosDef ∧ stochasticLMStep J r S 1 = d ∧
      (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (stochasticLMMatrix J S 1 *ᵥ ![0, 1]) <
        (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (lmMatrix J 1 *ᵥ ![0, 1]) ∧
      ((subsampledMatrix J S)ᵀ *ᵥ subsampledVec r S) ⬝ᵥ stochasticLMStep J r S 1 < 0 := by
  intro J r S d
  have hgrad_eq : (subsampledMatrix J S)ᵀ *ᵥ subsampledVec r S = ![2, 0] := by
    rw [subsampledMatrix_transpose_mulVec]; ext i; fin_cases i <;> simp [J, r, S]
  have hstep : stochasticLMStep J r S 1 = d := (lmStep_eq_of_mulVec zero_lt_one (by
    rw [hgrad_eq, ← stochasticLMMatrix_def, stochasticLMMatrix_eq_sum]
    ext i; fin_cases i
    · simp [J, d, S, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_two]; norm_num
    · simp [J, d, S, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_two])).symm
  have hgrad : (subsampledMatrix J S)ᵀ *ᵥ subsampledVec r S ≠ 0 := by
    rw [hgrad_eq]; intro h0; have h00 := congrFun h0 0; simp at h00
  have hloew : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (stochasticLMMatrix J S 1 *ᵥ ![0, 1]) <
      (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (lmMatrix J 1 *ᵥ ![0, 1]) := by
    simp [J, S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨stochasticLMMatrix_posDef J S zero_lt_one, hstep, hloew,
    dotProduct_subsampledGrad_stochasticLMStep_neg J r S zero_lt_one hgrad⟩

/-- Nonlinear least-squares witness on `EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2)`:
for `F(x) = (x₀, x₀² - 1)` at `w = (1)` with `lam = 1`, `J = [[1], [2]]`, `lmStep` equals `(-1/6)`,
and `F` attains strict local decrease in both `(1 / 2) * ‖F ·‖ ^ 2` and MSE `‖F ·‖ ^ 2 / 2`. -/
private theorem nonlinear_least_squares_descent_witness :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0, (x 0) ^ 2 - 1]
    let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let J : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![2]]
    let f' : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (Matrix.toEuclideanLin J).toContinuousLinearMap
    HasFDerivAt F f' w ∧ Jᵀ *ᵥ (F w).ofLp ≠ 0 ∧ lmStep J (F w).ofLp 1 = ![-1 / 6] ∧
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀,
        (1 / 2 : ℝ) * ‖F (w + t • WithLp.toLp 2 (lmStep J (F w).ofLp 1))‖ ^ 2 <
          (1 / 2 : ℝ) * ‖F w‖ ^ 2) ∧
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀,
        ‖F (w + t • WithLp.toLp 2 (lmStep J (F w).ofLp 1))‖ ^ 2 / 2 < ‖F w‖ ^ 2 / 2) := by
  intro F w J f'
  let L0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toLinearMap).toContinuousLinearMap
  let W2 := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.toContinuousLinearMap
  let df : EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then L0 else (2 * w 0) • L0
  have hx0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) L0 w := L0.hasFDerivAt
  have hF_pi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ ![x 0, (x 0) ^ 2 - 1]) df w := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · exact hx0
    · simpa [pow_two, two_mul] using (hx0.pow 2).sub_const (1 : ℝ)
  have hf_eq : W2.comp df = f' := by
    ext u i; fin_cases i <;> simp [W2, f', df, J, L0, w, Matrix.toLpLin_apply, dotProduct]
  have hf : HasFDerivAt F f' w := hf_eq ▸ W2.hasFDerivAt.comp w hF_pi
  have hJ : J = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis f'.toLinearMap := by
    change J = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Matrix.toEuclideanLin J)
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hgrad : Jᵀ *ᵥ (F w).ofLp ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0; simp [F, w, J, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h00
  have hstep : lmStep J (F w).ofLp 1 = ![-1 / 6] := (lmStep_eq_of_mulVec zero_lt_one (by
    ext i; fin_cases i; simp [F, w, J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num)).symm
  refine ⟨hf, hgrad, hstep, half_norm_sq_lmStep_lt hf hJ zero_lt_one hgrad, ?_⟩
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using mse_lmStep_lt hf hJ zero_lt_one hgrad

end Witnesses

end PaperLib.Optimization
