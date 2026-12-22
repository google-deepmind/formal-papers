module

public import PaperLib.Analysis.PDE.AkhmedievBreather
public import PaperLib.Analysis.PDE.SquaredEigenfunctionsNLS

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# One-Fold Zakharov–Shabat Darboux Transformation for Focusing Cubic NLS

Algebraic and analytic theory of the classical one-fold Darboux transformation for the
background-shifted Zakharov–Shabat Lax pair of the focusing cubic nonlinear Schrödinger (NLS)
equation, monodromy trace preservation under periodic dressing, and explicit construction of the
Akhmediev breather from plane-wave Lax eigenfunctions over the unit constant background.

## Main declarations

- `PDE.zsSpinorNormSq`, `PDE.zsDarbouxProj`, `PDE.zsDarbouxShift`, `PDE.zsDarbouxMatrix`,
  `PDE.zsDarbouxSpinorMat`, `PDE.zsDarbouxPotential`.
- `PDE.det_zsDarbouxSpinorMat`, `PDE.zsDarbouxProj_sq`, `PDE.trace_zsDarbouxProj`,
  `PDE.zsDarbouxProj_mulVec_self`, `PDE.zsDarbouxProj_mulVec_spinorConj`,
  `PDE.zsDarbouxShift_sq`, `PDE.zsDarbouxMatrix_mulVec_self`,
  `PDE.zsDarbouxMatrix_mulVec_spinorConj`, `PDE.det_zsDarbouxMatrix`.
- `PDE.isShiftedZSLaxEigenfunction_darboux`, `PDE.isShiftedNLSSolution_darbouxPotential`.
- `PDE.hasEntryDerivAt_darbouxFundamentalMatrix`, `PDE.darbouxFundamentalMatrix_eq`,
  `PDE.trace_darbouxMonodromy_eq`, `PDE.trace_darbouxMonodromy_eq_of_continuous`.
- `PDE.zsPlaneWavePhase`, `PDE.zsPlaneWaveSeedPlus`, `PDE.zsPlaneWaveSeedMinus`,
  `PDE.isShiftedZSLaxEigenfunction_planeWaveSeedPlus`,
  `PDE.isShiftedZSLaxEigenfunction_planeWaveSeedMinus`, `PDE.akhmedievDarbouxSeed`,
  `PDE.zsSpinorNormSq_akhmedievDarbouxSeed`, `PDE.zsDarbouxPotential_akhmedievDarbouxSeed`,
  `PDE.nlsPhaseGauge_zsDarbouxPotential_akhmedievDarbouxSeed`.

## References

* P. G. Grinevich, P. M. Santini, *The linear and nonlinear instability of the Akhmediev
  breather*, arXiv:2011.11402 (2020) (source licensed under CC0 1.0).
-/

public section
noncomputable section

namespace PDE

open Filter Set PaperLib.PDE
open scoped Matrix Topology

/-! ### 1. Algebraic Darboux projector, matrix, and dressed potential -/

/-- Squared Euclidean norm $|q|^2 = |q_0|^2 + |q_1|^2$ of a two-component complex spinor. -/
def zsSpinorNormSq (q : Fin 2 → ℂ) : ℝ := ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2
/-- Definitional unfolding of `PDE.zsSpinorNormSq`. -/
lemma zsSpinorNormSq_def (q : Fin 2 → ℂ) : zsSpinorNormSq q = ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 := by rfl
/-- The squared norm of the zero spinor vanishes. -/
@[simp, grind =] lemma zsSpinorNormSq_zero : zsSpinorNormSq 0 = 0 := by simp [zsSpinorNormSq_def]
/-- Nonnegativity of `PDE.zsSpinorNormSq`. -/
lemma zsSpinorNormSq_nonneg (q : Fin 2 → ℂ) : 0 ≤ zsSpinorNormSq q := by
  rw [zsSpinorNormSq_def]; positivity
/-- `PDE.zsSpinorNormSq` vanishes if and only if the spinor is zero. -/
@[simp, grind =] lemma zsSpinorNormSq_eq_zero_iff {q : Fin 2 → ℂ} :
    zsSpinorNormSq q = 0 ↔ q = 0 := by
  rw [zsSpinorNormSq_def, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
    fun h ↦ ⟨congrFun h 0, congrFun h 1⟩⟩
/-- Strict positivity of `PDE.zsSpinorNormSq` for nonzero spinors. -/
theorem zsSpinorNormSq_pos {q : Fin 2 → ℂ} (hq : q ≠ 0) : 0 < zsSpinorNormSq q :=
  lt_of_le_of_ne (zsSpinorNormSq_nonneg q) (Ne.symm (zsSpinorNormSq_eq_zero_iff.not.mpr hq))
/-- Nonvanishing of `PDE.zsSpinorNormSq` for nonzero spinors. -/
lemma zsSpinorNormSq_ne_zero {q : Fin 2 → ℂ} (hq : q ≠ 0) : zsSpinorNormSq q ≠ 0 :=
  (zsSpinorNormSq_pos hq).ne'
/-- Symplectic conjugation preserves `PDE.zsSpinorNormSq`. -/
@[simp, grind =] lemma zsSpinorNormSq_spinorConj (q : Fin 2 → ℂ) :
    zsSpinorNormSq (zsSpinorConj q) = zsSpinorNormSq q := by simp [zsSpinorNormSq_def, add_comm]
/-- Complex bilinear expansion $|q|^2 = q_0 \overline{q_0} + q_1 \overline{q_1}$. -/
lemma ofReal_zsSpinorNormSq (q : Fin 2 → ℂ) :
    (zsSpinorNormSq q : ℂ) = q 0 * starRingEnd ℂ (q 0) + q 1 * starRingEnd ℂ (q 1) := by
  simp only [zsSpinorNormSq_def, Complex.ofReal_add]
  congr 1 <;> rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]

/-- Rank-one Hermitian Darboux projector $P(q)$ onto $\mathrm{span}\{q^\sharp\}$. -/
def zsDarbouxProj (q : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((‖q 1‖ ^ 2 : ℝ) : ℂ) / (zsSpinorNormSq q : ℂ),
    -(q 0 * starRingEnd ℂ (q 1)) / (zsSpinorNormSq q : ℂ);
    -(starRingEnd ℂ (q 0) * q 1) / (zsSpinorNormSq q : ℂ),
    ((‖q 0‖ ^ 2 : ℝ) : ℂ) / (zsSpinorNormSq q : ℂ)]
/-- Definitional unfolding of `PDE.zsDarbouxProj`. -/
lemma zsDarbouxProj_def (q : Fin 2 → ℂ) : zsDarbouxProj q =
    !![((‖q 1‖ ^ 2 : ℝ) : ℂ) / (zsSpinorNormSq q : ℂ),
      -(q 0 * starRingEnd ℂ (q 1)) / (zsSpinorNormSq q : ℂ);
      -(starRingEnd ℂ (q 0) * q 1) / (zsSpinorNormSq q : ℂ),
      ((‖q 0‖ ^ 2 : ℝ) : ℂ) / (zsSpinorNormSq q : ℂ)] := by rfl
/-- Entry `(0, 0)` of `PDE.zsDarbouxProj`. -/
@[simp, grind =] lemma zsDarbouxProj_zero_zero (q : Fin 2 → ℂ) :
    zsDarbouxProj q 0 0 = ((‖q 1‖ ^ 2 : ℝ) : ℂ) / (zsSpinorNormSq q : ℂ) := by rfl
/-- Entry `(0, 1)` of `PDE.zsDarbouxProj`. -/
@[simp, grind =] lemma zsDarbouxProj_zero_one (q : Fin 2 → ℂ) :
    zsDarbouxProj q 0 1 = -(q 0 * starRingEnd ℂ (q 1)) / (zsSpinorNormSq q : ℂ) := by rfl
/-- Entry `(1, 0)` of `PDE.zsDarbouxProj`. -/
@[simp, grind =] lemma zsDarbouxProj_one_zero (q : Fin 2 → ℂ) :
    zsDarbouxProj q 1 0 = -(starRingEnd ℂ (q 0) * q 1) / (zsSpinorNormSq q : ℂ) := by rfl
/-- Entry `(1, 1)` of `PDE.zsDarbouxProj`. -/
@[simp, grind =] lemma zsDarbouxProj_one_one (q : Fin 2 → ℂ) :
    zsDarbouxProj q 1 1 = ((‖q 0‖ ^ 2 : ℝ) : ℂ) / (zsSpinorNormSq q : ℂ) := by rfl
/-- `PDE.zsDarbouxProj` vanishes on the zero spinor. -/
@[simp, grind =] lemma zsDarbouxProj_zero : zsDarbouxProj 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Negation invariance $P(-q) = P(q)$ of `PDE.zsDarbouxProj`. -/
@[simp, grind =] lemma zsDarbouxProj_neg (q : Fin 2 → ℂ) :
    zsDarbouxProj (-q) = zsDarbouxProj q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zsSpinorNormSq_def]

/-- Darboux spectral shift matrix $S(\lambda_1, q) = \lambda_1 (I_2 - 2 P(q))$. -/
def zsDarbouxShift (lam1 : ℂ) (q : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![lam1 * (1 - 2 * zsDarbouxProj q 0 0), -2 * lam1 * zsDarbouxProj q 0 1;
    -2 * lam1 * zsDarbouxProj q 1 0, lam1 * (1 - 2 * zsDarbouxProj q 1 1)]
/-- Definitional unfolding of `PDE.zsDarbouxShift`. -/
lemma zsDarbouxShift_def (lam1 : ℂ) (q : Fin 2 → ℂ) : zsDarbouxShift lam1 q =
    !![lam1 * (1 - 2 * zsDarbouxProj q 0 0), -2 * lam1 * zsDarbouxProj q 0 1;
      -2 * lam1 * zsDarbouxProj q 1 0, lam1 * (1 - 2 * zsDarbouxProj q 1 1)] := by rfl
/-- Entry `(0, 0)` of `PDE.zsDarbouxShift`. -/
@[simp, grind =] lemma zsDarbouxShift_zero_zero (lam1 : ℂ) (q : Fin 2 → ℂ) :
    zsDarbouxShift lam1 q 0 0 = lam1 * (1 - 2 * zsDarbouxProj q 0 0) := by rfl
/-- Entry `(0, 1)` of `PDE.zsDarbouxShift`. -/
@[simp, grind =] lemma zsDarbouxShift_zero_one (lam1 : ℂ) (q : Fin 2 → ℂ) :
    zsDarbouxShift lam1 q 0 1 = -2 * lam1 * zsDarbouxProj q 0 1 := by rfl
/-- Entry `(1, 0)` of `PDE.zsDarbouxShift`. -/
@[simp, grind =] lemma zsDarbouxShift_one_zero (lam1 : ℂ) (q : Fin 2 → ℂ) :
    zsDarbouxShift lam1 q 1 0 = -2 * lam1 * zsDarbouxProj q 1 0 := by rfl
/-- Entry `(1, 1)` of `PDE.zsDarbouxShift`. -/
@[simp, grind =] lemma zsDarbouxShift_one_one (lam1 : ℂ) (q : Fin 2 → ℂ) :
    zsDarbouxShift lam1 q 1 1 = lam1 * (1 - 2 * zsDarbouxProj q 1 1) := by rfl
/-- Matrix identity $S(\lambda_1, q) = \lambda_1 (I_2 - 2 P(q))$. -/
lemma zsDarbouxShift_eq_proj (lam1 : ℂ) (q : Fin 2 → ℂ) :
    zsDarbouxShift lam1 q = lam1 • (1 - (2 : ℂ) • zsDarbouxProj q) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- One-fold Zakharov–Shabat Darboux matrix
$\widehat{D}(\lambda; \lambda_1, q) = (\lambda - \lambda_1) I_2 + 2 \lambda_1 P(q)$. -/
def zsDarbouxMatrix (lam lam1 : ℂ) (q : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(lam - lam1) + 2 * lam1 * zsDarbouxProj q 0 0, 2 * lam1 * zsDarbouxProj q 0 1;
    2 * lam1 * zsDarbouxProj q 1 0, (lam - lam1) + 2 * lam1 * zsDarbouxProj q 1 1]
/-- Definitional unfolding of `PDE.zsDarbouxMatrix`. -/
lemma zsDarbouxMatrix_def (lam lam1 : ℂ) (q : Fin 2 → ℂ) : zsDarbouxMatrix lam lam1 q =
    !![(lam - lam1) + 2 * lam1 * zsDarbouxProj q 0 0, 2 * lam1 * zsDarbouxProj q 0 1;
      2 * lam1 * zsDarbouxProj q 1 0, (lam - lam1) + 2 * lam1 * zsDarbouxProj q 1 1] := by rfl
/-- Entry `(0, 0)` of `PDE.zsDarbouxMatrix`. -/
@[simp, grind =] lemma zsDarbouxMatrix_zero_zero (lam lam1 : ℂ) (q : Fin 2 → ℂ) :
    zsDarbouxMatrix lam lam1 q 0 0 = (lam - lam1) + 2 * lam1 * zsDarbouxProj q 0 0 := by rfl
/-- Entry `(0, 1)` of `PDE.zsDarbouxMatrix`. -/
@[simp, grind =] lemma zsDarbouxMatrix_zero_one (lam lam1 : ℂ) (q : Fin 2 → ℂ) :
    zsDarbouxMatrix lam lam1 q 0 1 = 2 * lam1 * zsDarbouxProj q 0 1 := by rfl
/-- Entry `(1, 0)` of `PDE.zsDarbouxMatrix`. -/
@[simp, grind =] lemma zsDarbouxMatrix_one_zero (lam lam1 : ℂ) (q : Fin 2 → ℂ) :
    zsDarbouxMatrix lam lam1 q 1 0 = 2 * lam1 * zsDarbouxProj q 1 0 := by rfl
/-- Entry `(1, 1)` of `PDE.zsDarbouxMatrix`. -/
@[simp, grind =] lemma zsDarbouxMatrix_one_one (lam lam1 : ℂ) (q : Fin 2 → ℂ) :
    zsDarbouxMatrix lam lam1 q 1 1 = (lam - lam1) + 2 * lam1 * zsDarbouxProj q 1 1 := by rfl
/-- Projector decomposition $\widehat{D}(\lambda; \lambda_1, q) =
(\lambda - \lambda_1) I_2 + 2 \lambda_1 P(q)$. -/
lemma zsDarbouxMatrix_eq_proj (lam lam1 : ℂ) (q : Fin 2 → ℂ) :
    zsDarbouxMatrix lam lam1 q = (lam - lam1) • 1 + (2 * lam1) • zsDarbouxProj q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Spectral shift representation $\widehat{D}(\lambda; \lambda_1, q) =
\lambda I_2 - S(\lambda_1, q)$. -/
lemma zsDarbouxMatrix_eq_sub_shift (lam lam1 : ℂ) (q : Fin 2 → ℂ) :
    zsDarbouxMatrix lam lam1 q = lam • 1 - zsDarbouxShift lam1 q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Spectral involution spinor matrix $Q(q) = (q, q^\sharp) \in M_2(\mathbb{C})$. -/
def zsDarbouxSpinorMat (q : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![q 0, -starRingEnd ℂ (q 1); q 1, starRingEnd ℂ (q 0)]
/-- Definitional unfolding of `PDE.zsDarbouxSpinorMat`. -/
lemma zsDarbouxSpinorMat_def (q : Fin 2 → ℂ) :
    zsDarbouxSpinorMat q = !![q 0, -starRingEnd ℂ (q 1); q 1, starRingEnd ℂ (q 0)] := by rfl
/-- Entry `(0, 0)` of `PDE.zsDarbouxSpinorMat`. -/
@[simp, grind =] lemma zsDarbouxSpinorMat_zero_zero (q : Fin 2 → ℂ) :
    zsDarbouxSpinorMat q 0 0 = q 0 := by rfl
/-- Entry `(0, 1)` of `PDE.zsDarbouxSpinorMat`. -/
@[simp, grind =] lemma zsDarbouxSpinorMat_zero_one (q : Fin 2 → ℂ) :
    zsDarbouxSpinorMat q 0 1 = -starRingEnd ℂ (q 1) := by rfl
/-- Entry `(1, 0)` of `PDE.zsDarbouxSpinorMat`. -/
@[simp, grind =] lemma zsDarbouxSpinorMat_one_zero (q : Fin 2 → ℂ) :
    zsDarbouxSpinorMat q 1 0 = q 1 := by rfl
/-- Entry `(1, 1)` of `PDE.zsDarbouxSpinorMat`. -/
@[simp, grind =] lemma zsDarbouxSpinorMat_one_one (q : Fin 2 → ℂ) :
    zsDarbouxSpinorMat q 1 1 = starRingEnd ℂ (q 0) := by rfl

/-- One-fold Darboux-dressed potential
$\mathcal{D}_{\lambda_1}(u, q) = u - \frac{4 \lambda_1 q_0 \overline{q_1}}{|q_0|^2 + |q_1|^2}$. -/
def zsDarbouxPotential (lam1 u : ℂ) (q : Fin 2 → ℂ) : ℂ :=
  u - 4 * lam1 * q 0 * starRingEnd ℂ (q 1) / (zsSpinorNormSq q : ℂ)
/-- Definitional unfolding of `PDE.zsDarbouxPotential`. -/
lemma zsDarbouxPotential_def (lam1 u : ℂ) (q : Fin 2 → ℂ) : zsDarbouxPotential lam1 u q =
    u - 4 * lam1 * q 0 * starRingEnd ℂ (q 1) / (zsSpinorNormSq q : ℂ) := by rfl

private lemma ofReal_norm_sq_eq_mul_conj (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]

private lemma coe_norm_sq_eq_mul_conj (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
  exact_mod_cast ofReal_norm_sq_eq_mul_conj z

/-- Determinant identity $\det Q(q) = |q_0|^2 + |q_1|^2$. -/
@[simp, grind =] theorem det_zsDarbouxSpinorMat (q : Fin 2 → ℂ) :
    (zsDarbouxSpinorMat q).det = (zsSpinorNormSq q : ℂ) := by
  rw [Matrix.det_fin_two, ofReal_zsSpinorNormSq]; simp; ring

/-- Invertibility of $\det Q(q)$ for nonzero spinors. -/
lemma isUnit_det_zsDarbouxSpinorMat {q : Fin 2 → ℂ} (hq : q ≠ 0) :
    IsUnit (zsDarbouxSpinorMat q).det := by
  rw [det_zsDarbouxSpinorMat]
  exact IsUnit.mk0 _ (Complex.ofReal_ne_zero.mpr (zsSpinorNormSq_ne_zero hq))

/-- Idempotence $P(q)^2 = P(q)$ of `PDE.zsDarbouxProj`. -/
@[simp, grind =] theorem zsDarbouxProj_sq (q : Fin 2 → ℂ) :
    zsDarbouxProj q ^ 2 = zsDarbouxProj q := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hne : (zsSpinorNormSq q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zsSpinorNormSq_ne_zero hq)
    ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zsDarbouxProj_zero_zero,
        zsDarbouxProj_zero_one, zsDarbouxProj_one_zero, zsDarbouxProj_one_one,
        ofReal_norm_sq_eq_mul_conj] <;> field_simp [hne] <;> rw [ofReal_zsSpinorNormSq] <;> ring

/-- Unit trace $\mathrm{tr}\,P(q) = 1$ for nonzero spinors. -/
theorem trace_zsDarbouxProj {q : Fin 2 → ℂ} (hq : q ≠ 0) : (zsDarbouxProj q).trace = 1 := by
  have hne : (zsSpinorNormSq q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zsSpinorNormSq_ne_zero hq)
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, zsDarbouxProj_zero_zero,
    zsDarbouxProj_one_one, ofReal_norm_sq_eq_mul_conj]
  field_simp [hne]; rw [ofReal_zsSpinorNormSq]; ring

/-- Kernel property $P(q) q = 0$. -/
@[simp, grind =] theorem zsDarbouxProj_mulVec_self (q : Fin 2 → ℂ) :
    (zsDarbouxProj q).mulVec q = 0 := by
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zsDarbouxProj_zero_zero,
    zsDarbouxProj_zero_one, zsDarbouxProj_one_zero, zsDarbouxProj_one_one,
    ofReal_norm_sq_eq_mul_conj, Pi.zero_apply] <;> ring

/-- Eigen-projection property $P(q) q^\sharp = q^\sharp$. -/
@[simp, grind =] theorem zsDarbouxProj_mulVec_spinorConj (q : Fin 2 → ℂ) :
    (zsDarbouxProj q).mulVec (zsSpinorConj q) = zsSpinorConj q := by
  by_cases hq : q = 0
  · subst hq; ext i; fin_cases i <;> simp
  · have hne : (zsSpinorNormSq q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zsSpinorNormSq_ne_zero hq)
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zsDarbouxProj_zero_zero,
      zsDarbouxProj_zero_one, zsDarbouxProj_one_zero, zsDarbouxProj_one_one,
      zsSpinorConj_apply_zero, zsSpinorConj_apply_one, ofReal_norm_sq_eq_mul_conj] <;>
      field_simp [hne] <;> rw [ofReal_zsSpinorNormSq] <;> ring

/-- Intertwining identity $S(\lambda_1, q) Q(q) = Q(q) (\lambda_1 \sigma_3)$. -/
theorem zsDarbouxShift_mul_spinorMat (lam1 : ℂ) (q : Fin 2 → ℂ) :
    zsDarbouxShift lam1 q * zsDarbouxSpinorMat q = zsDarbouxSpinorMat q * (lam1 • zsPauli3) := by
  by_cases hq : q = 0
  · subst hq; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have hne : (zsSpinorNormSq q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zsSpinorNormSq_ne_zero hq)
    ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul,
        zsDarbouxShift_zero_zero, zsDarbouxShift_zero_one, zsDarbouxShift_one_zero,
        zsDarbouxShift_one_one, zsDarbouxProj_zero_zero, zsDarbouxProj_zero_one,
        zsDarbouxProj_one_zero, zsDarbouxProj_one_one, zsDarbouxSpinorMat_zero_zero,
        zsDarbouxSpinorMat_zero_one, zsDarbouxSpinorMat_one_zero, zsDarbouxSpinorMat_one_one,
        zsPauli3_zero_zero, zsPauli3_zero_one, zsPauli3_one_zero, zsPauli3_one_one,
        ofReal_norm_sq_eq_mul_conj] <;> field_simp [hne] <;> rw [ofReal_zsSpinorNormSq] <;> ring

/-- Similarity diagonalization $S(\lambda_1, q) = Q(q) (\lambda_1 \sigma_3) Q(q)^{-1}$ for
nonzero spinors. -/
theorem zsDarbouxShift_eq_conj (lam1 : ℂ) {q : Fin 2 → ℂ} (hq : q ≠ 0) :
    zsDarbouxShift lam1 q =
      zsDarbouxSpinorMat q * (lam1 • zsPauli3) * (zsDarbouxSpinorMat q)⁻¹ := by
  calc zsDarbouxShift lam1 q
      = zsDarbouxShift lam1 q * (zsDarbouxSpinorMat q * (zsDarbouxSpinorMat q)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_det_zsDarbouxSpinorMat hq), Matrix.mul_one]
    _ = (zsDarbouxShift lam1 q * zsDarbouxSpinorMat q) * (zsDarbouxSpinorMat q)⁻¹ :=
        (Matrix.mul_assoc _ _ _).symm
    _ = zsDarbouxSpinorMat q * (lam1 • zsPauli3) * (zsDarbouxSpinorMat q)⁻¹ := by
        rw [zsDarbouxShift_mul_spinorMat]

/-- Tracelessness $\mathrm{tr}\,S(\lambda_1, q) = 0$ for nonzero spinors. -/
theorem trace_zsDarbouxShift (lam1 : ℂ) {q : Fin 2 → ℂ} (hq : q ≠ 0) :
    (zsDarbouxShift lam1 q).trace = 0 := by
  rw [zsDarbouxShift_eq_proj, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, trace_zsDarbouxProj hq]
  simp

/-- Involution identity $S(\lambda_1, q)^2 = \lambda_1^2 I_2$ for nonzero spinors. -/
theorem zsDarbouxShift_sq (lam1 : ℂ) {q : Fin 2 → ℂ} (hq : q ≠ 0) :
    zsDarbouxShift lam1 q ^ 2 = (lam1 ^ 2) • 1 := by
  rw [sq, zsDarbouxShift_eq_conj lam1 hq]
  have hQ := isUnit_det_zsDarbouxSpinorMat hq
  calc zsDarbouxSpinorMat q * (lam1 • zsPauli3) * (zsDarbouxSpinorMat q)⁻¹ *
        (zsDarbouxSpinorMat q * (lam1 • zsPauli3) * (zsDarbouxSpinorMat q)⁻¹)
      = zsDarbouxSpinorMat q * ((lam1 • zsPauli3) *
          ((zsDarbouxSpinorMat q)⁻¹ * zsDarbouxSpinorMat q) * (lam1 • zsPauli3)) *
          (zsDarbouxSpinorMat q)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (lam1 ^ 2) • (zsDarbouxSpinorMat q * (zsDarbouxSpinorMat q)⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hQ, Matrix.mul_one]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [← sq, ← sq, zsPauli3_sq, Matrix.mul_one]
    _ = (lam1 ^ 2) • 1 := by rw [Matrix.mul_nonsing_inv _ hQ]

/-- Eigenvector action $\widehat{D}(\lambda; \lambda_1, q) q = (\lambda - \lambda_1) q$. -/
theorem zsDarbouxMatrix_mulVec_self (lam lam1 : ℂ) (q : Fin 2 → ℂ) :
    (zsDarbouxMatrix lam lam1 q).mulVec q = (lam - lam1) • q := by
  rw [zsDarbouxMatrix_eq_proj, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, zsDarbouxProj_mulVec_self, smul_zero, add_zero]

/-- Eigenvector action $\widehat{D}(\lambda; \lambda_1, q) q^\sharp =
(\lambda + \lambda_1) q^\sharp$. -/
theorem zsDarbouxMatrix_mulVec_spinorConj (lam lam1 : ℂ) (q : Fin 2 → ℂ) :
    (zsDarbouxMatrix lam lam1 q).mulVec (zsSpinorConj q) = (lam + lam1) • zsSpinorConj q := by
  rw [zsDarbouxMatrix_eq_proj, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, zsDarbouxProj_mulVec_spinorConj, ← add_smul]
  congr 1; ring

/-- Spectral degeneracy $\widehat{D}(\lambda_1; \lambda_1, q) q = 0$. -/
@[simp, grind =] theorem zsDarbouxMatrix_self_mulVec_self (lam1 : ℂ) (q : Fin 2 → ℂ) :
    (zsDarbouxMatrix lam1 lam1 q).mulVec q = 0 := by
  rw [zsDarbouxMatrix_mulVec_self, sub_self, zero_smul]

/-- Spectral eigenvector $\widehat{D}(\lambda_1; \lambda_1, q) q^\sharp =
2 \lambda_1 q^\sharp$. -/
@[simp, grind =] theorem zsDarbouxMatrix_self_mulVec_spinorConj (lam1 : ℂ) (q : Fin 2 → ℂ) :
    (zsDarbouxMatrix lam1 lam1 q).mulVec (zsSpinorConj q) = (2 * lam1) • zsSpinorConj q := by
  rw [zsDarbouxMatrix_mulVec_spinorConj, two_mul]

/-- Multiplicative inverse complement $\widehat{D}(\lambda; \lambda_1, q)
\widehat{D}(\lambda; -\lambda_1, q) = (\lambda^2 - \lambda_1^2) I_2$ for $q \neq 0$. -/
theorem zsDarbouxMatrix_mul_neg (lam lam1 : ℂ) {q : Fin 2 → ℂ} (hq : q ≠ 0) :
    zsDarbouxMatrix lam lam1 q * zsDarbouxMatrix lam (-lam1) q = (lam ^ 2 - lam1 ^ 2) • 1 := by
  have hS : zsDarbouxShift (-lam1) q = -zsDarbouxShift lam1 q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [zsDarbouxMatrix_eq_sub_shift, zsDarbouxMatrix_eq_sub_shift, hS, sub_neg_eq_add,
    Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← sq,
    zsDarbouxShift_sq lam1 hq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq]

/-- Determinant formula $\det \widehat{D}(\lambda; \lambda_1, q) = \lambda^2 - \lambda_1^2$ for
nonzero spinors. -/
theorem det_zsDarbouxMatrix (lam lam1 : ℂ) {q : Fin 2 → ℂ} (hq : q ≠ 0) :
    (zsDarbouxMatrix lam lam1 q).det = lam ^ 2 - lam1 ^ 2 := by
  have htr := trace_zsDarbouxShift lam1 hq
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at htr
  have hsq : zsDarbouxShift lam1 q 0 0 ^ 2 +
      zsDarbouxShift lam1 q 0 1 * zsDarbouxShift lam1 q 1 0 = lam1 ^ 2 := by
    simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using
      congrFun (congrFun (zsDarbouxShift_sq lam1 hq) 0) 0
  have h11 : zsDarbouxShift lam1 q 1 1 = -zsDarbouxShift lam1 q 0 0 := by linear_combination htr
  rw [zsDarbouxMatrix_eq_sub_shift, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, zero_sub, h11]
  linear_combination -hsq

/-- Invertibility of $\det \widehat{D}(\lambda; \lambda_1, q)$ when $\lambda^2 \neq \lambda_1^2$
and $q \neq 0$. -/
lemma isUnit_det_zsDarbouxMatrix {lam lam1 : ℂ} (hlam : lam ^ 2 ≠ lam1 ^ 2)
    {q : Fin 2 → ℂ} (hq : q ≠ 0) : IsUnit (zsDarbouxMatrix lam lam1 q).det := by
  rw [det_zsDarbouxMatrix lam lam1 hq]; exact IsUnit.mk0 _ (sub_ne_zero.mpr hlam)

/-- Explicit inverse formula $\widehat{D}(\lambda; \lambda_1, q)^{-1} =
(\lambda^2 - \lambda_1^2)^{-1} \widehat{D}(\lambda; -\lambda_1, q)$. -/
theorem zsDarbouxMatrix_inv_eq {lam lam1 : ℂ} (hlam : lam ^ 2 ≠ lam1 ^ 2)
    {q : Fin 2 → ℂ} (hq : q ≠ 0) :
    (zsDarbouxMatrix lam lam1 q)⁻¹ = (lam ^ 2 - lam1 ^ 2)⁻¹ • zsDarbouxMatrix lam (-lam1) q := by
  calc (zsDarbouxMatrix lam lam1 q)⁻¹
      = (zsDarbouxMatrix lam lam1 q)⁻¹ * ((lam ^ 2 - lam1 ^ 2)⁻¹ •
          (zsDarbouxMatrix lam lam1 q * zsDarbouxMatrix lam (-lam1) q)) := by
        rw [zsDarbouxMatrix_mul_neg lam lam1 hq, smul_smul,
          inv_mul_cancel₀ (sub_ne_zero.mpr hlam), one_smul, Matrix.mul_one]
    _ = (lam ^ 2 - lam1 ^ 2)⁻¹ • (((zsDarbouxMatrix lam lam1 q)⁻¹ *
          zsDarbouxMatrix lam lam1 q) * zsDarbouxMatrix lam (-lam1) q) := by
        simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = (lam ^ 2 - lam1 ^ 2)⁻¹ • zsDarbouxMatrix lam (-lam1) q := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_det_zsDarbouxMatrix hlam hq), Matrix.one_mul]

/-- Right inverse identity $\widehat{D}(\lambda; \lambda_1, q)
\widehat{D}(\lambda; \lambda_1, q)^{-1} = I_2$. -/
theorem zsDarbouxMatrix_mul_inv {lam lam1 : ℂ} (hlam : lam ^ 2 ≠ lam1 ^ 2)
    {q : Fin 2 → ℂ} (hq : q ≠ 0) :
    zsDarbouxMatrix lam lam1 q * (zsDarbouxMatrix lam lam1 q)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_zsDarbouxMatrix hlam hq)

/-- Left inverse identity $\widehat{D}(\lambda; \lambda_1, q)^{-1}
\widehat{D}(\lambda; \lambda_1, q) = I_2$. -/
theorem zsDarbouxMatrix_inv_mul {lam lam1 : ℂ} (hlam : lam ^ 2 ≠ lam1 ^ 2)
    {q : Fin 2 → ℂ} (hq : q ≠ 0) :
    (zsDarbouxMatrix lam lam1 q)⁻¹ * zsDarbouxMatrix lam lam1 q = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_zsDarbouxMatrix hlam hq)

/-! ### 2. Full Darboux covariance, NLS invariance, and monodromy trace preservation -/

private def adjTwo (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![A 1 1, -A 0 1; -A 1 0, A 0 0]

private lemma hasEntryDerivAt_inv_fin_two {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' : Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ}
    (hdet : ∀ y : ℝ, IsUnit (A y).det) (hA : Matrix.HasEntryDerivAt A A' x) :
    Matrix.HasEntryDerivAt (fun y ↦ (A y)⁻¹) (-(A x)⁻¹ * A' * (A x)⁻¹) x := by
  have hinv_eq : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ}, IsUnit M.det → M⁻¹ = M.det⁻¹ • adjTwo M := by
    intro M hM
    have hadj : M * adjTwo M = M.det • 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
      fin_cases i <;> fin_cases j <;> simp [adjTwo] <;> ring
    calc M⁻¹ = M.det⁻¹ • (M⁻¹ * M * adjTwo M) := by
          rw [Matrix.mul_assoc, hadj, Matrix.mul_smul, smul_smul,
            inv_mul_cancel₀ (isUnit_iff_ne_zero.mp hM), one_smul, Matrix.mul_one]
      _ = M.det⁻¹ • adjTwo M := by rw [Matrix.nonsing_inv_mul M hM, Matrix.one_mul]
  have hd_diff : DifferentiableAt ℝ (fun y ↦ (A y).det) x := by
    rw [show (fun y ↦ (A y).det) = fun y ↦ A y 0 0 * A y 1 1 - A y 0 1 * A y 1 0 from
      funext fun y ↦ Matrix.det_fin_two (A y)]
    exact ((hA.apply 0 0).differentiableAt.mul (hA.apply 1 1).differentiableAt).sub
      ((hA.apply 0 1).differentiableAt.mul (hA.apply 1 0).differentiableAt)
  let B' : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ deriv (fun y ↦ (A y)⁻¹ i j) x
  have hB : Matrix.HasEntryDerivAt (fun y ↦ (A y)⁻¹) B' x := by
    rw [Matrix.hasEntryDerivAt_iff]; intro i j; refine DifferentiableAt.hasDerivAt ?_
    rw [show (fun y ↦ (A y)⁻¹ i j) = fun y ↦ ((A y).det)⁻¹ * adjTwo (A y) i j from
      funext fun y ↦ by rw [hinv_eq (hdet y), Matrix.smul_apply, smul_eq_mul]]
    refine (hd_diff.inv (isUnit_iff_ne_zero.mp (hdet x))).mul ?_
    fin_cases i <;> fin_cases j <;> simp [adjTwo, (hA.apply _ _).differentiableAt]
  have hprod : Matrix.HasEntryDerivAt (fun y ↦ (A y)⁻¹ * A y) 0 x := by
    rw [show (fun y ↦ (A y)⁻¹ * A y) = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) from
      funext fun y ↦ Matrix.nonsing_inv_mul (A y) (hdet y)]
    exact Matrix.HasEntryDerivAt.const 1 x
  have hzero : B' * A x + (A x)⁻¹ * A' = 0 :=
    Matrix.ext fun i j ↦ ((hB.mul hA).apply i j).unique (hprod.apply i j)
  exact hB.congr_deriv <| by
    rw [show B' = (B' * A x) * (A x)⁻¹ by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (A x) (hdet x), Matrix.mul_one],
      eq_neg_of_add_eq_zero_left hzero]; simp only [Matrix.neg_mul]

private def offDiagMat (z w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, z; w, 0]

private lemma zsLaxX_eq_offDiag (u lam : ℂ) :
    zsLaxX u lam = (-Complex.I * lam) • zsPauli3 + Complex.I • offDiagMat u (starRingEnd ℂ u) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [offDiagMat]

private lemma zsShiftedLaxT_eq_offDiag (u ux lam : ℂ) :
    zsShiftedLaxT u ux lam =
      (-2 * Complex.I * lam ^ 2 + Complex.I * (u * starRingEnd ℂ u - 1)) • zsPauli3 -
        zsPauli3 * offDiagMat ux (starRingEnd ℂ ux) +
        (2 * Complex.I * lam) • offDiagMat u (starRingEnd ℂ u) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zsShiftedLaxT_zero_zero,
      zsShiftedLaxT_zero_one, zsShiftedLaxT_one_zero, zsShiftedLaxT_one_one, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      zsPauli3_zero_zero, zsPauli3_zero_one, zsPauli3_one_zero, zsPauli3_one_one, offDiagMat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    (try push_cast; try simp only [coe_norm_sq_eq_mul_conj]) <;> ring

private def shiftDerivX (u ub : ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.adCommutator ((-Complex.I) • zsPauli3 * S + Complex.I • offDiagMat u ub) S

private def shiftDerivT (u ub ux uxb lam1 : ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.adCommutator ((-2 * Complex.I * lam1 ^ 2) • zsPauli3 +
    ((Complex.I * (u * ub - 1)) • zsPauli3 - zsPauli3 * offDiagMat ux uxb) +
    (2 * Complex.I) • offDiagMat u ub * S) S

private lemma zsPotentialMat_darboux (lam1 u : ℂ) {q : Fin 2 → ℂ} (hq : q ≠ 0)
    (hlam1 : starRingEnd ℂ lam1 = -lam1) :
    offDiagMat (zsDarbouxPotential lam1 u q) (starRingEnd ℂ (zsDarbouxPotential lam1 u q)) =
      offDiagMat u (starRingEnd ℂ u) - Matrix.adCommutator zsPauli3 (zsDarbouxShift lam1 q) := by
  have hne : (zsSpinorNormSq q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zsSpinorNormSq_ne_zero hq)
  ext i j
  rw [Matrix.sub_apply, Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, offDiagMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zsPauli3_zero_zero, zsPauli3_zero_one,
      zsPauli3_one_zero, zsPauli3_one_one, zsDarbouxShift_zero_one, zsDarbouxShift_one_zero,
      zsDarbouxProj_zero_one, zsDarbouxProj_one_zero, zsDarbouxPotential_def, map_sub, map_div₀,
      map_mul, map_ofNat, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal,
      hlam1] <;>
    [ring; (field_simp [hne]; ring); (field_simp [hne]; ring); ring]

private lemma hasEntryDerivAt_conj_pauli {Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {Q' Λ : Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ} (hdet : ∀ y : ℝ, IsUnit (Q y).det)
    (hQ : Matrix.HasEntryDerivAt Q Q' x) :
    Matrix.HasEntryDerivAt (fun y ↦ Q y * Λ * (Q y)⁻¹)
      (Matrix.adCommutator (Q' * (Q x)⁻¹) (Q x * Λ * (Q x)⁻¹)) x := by
  refine ((hQ.mul (Matrix.HasEntryDerivAt.const Λ x)).mul
    (hasEntryDerivAt_inv_fin_two hdet hQ)).congr_deriv ?_
  have hinv' := Matrix.nonsing_inv_mul (Q x) (hdet x)
  rw [Matrix.adCommutator_apply]
  simp only [Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rw [show Q' * ((Q x)⁻¹ * (Q x * (Λ * (Q x)⁻¹))) = Q' * (Λ * (Q x)⁻¹) by
    rw [← Matrix.mul_assoc (Q x)⁻¹ (Q x), hinv', Matrix.one_mul]]
  abel

private lemma hasEntryDerivAt_shift_space {u : ℝ → ℝ → ℂ} {lam1 : ℂ} {q : ℝ → ℝ → Fin 2 → ℂ}
    (hlam1 : starRingEnd ℂ lam1 = -lam1) (hq_ne : ∀ t x : ℝ, q t x ≠ 0)
    (hq : IsShiftedZSLaxEigenfunction u lam1 q) (t x : ℝ) :
    Matrix.HasEntryDerivAt (fun y ↦ zsDarbouxShift lam1 (q t y))
      (shiftDerivX (u t x) (starRingEnd ℂ (u t x)) (zsDarbouxShift lam1 (q t x))) x := by
  let Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦ zsDarbouxSpinorMat (q t y)
  let Λ : Matrix (Fin 2) (Fin 2) ℂ := lam1 • zsPauli3
  have hq' := isShiftedZSLaxEigenfunction_iff.mp hq
  have hqs := isShiftedZSLaxEigenfunction_iff.mp hq.spinorConj
  have hqx0 := (hq' t x 0).1; have hqx1 := (hq' t x 1).1
  have hqs0 := (hqs t x 0).1; have hqs1 := (hqs t x 1).1
  simp only [hlam1, zsSpinorConj_apply_zero, zsSpinorConj_apply_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, zsLaxX_zero_zero, zsLaxX_zero_one, zsLaxX_one_zero,
    zsLaxX_one_one] at hqx0 hqx1 hqs0 hqs1
  let Q' : Matrix (Fin 2) (Fin 2) ℂ := ((-Complex.I) • zsPauli3) * Q x * Λ +
    Complex.I • offDiagMat (u t x) (starRingEnd ℂ (u t x)) * Q x
  have hQ : Matrix.HasEntryDerivAt Q Q' x := by
    rw [Matrix.hasEntryDerivAt_iff]; intro i j; fin_cases i <;> fin_cases j
    all_goals first | refine hqx0.congr_deriv ?_ | refine hqs0.congr_deriv ?_ |
      refine hqx1.congr_deriv ?_ | refine hqs1.congr_deriv ?_
    all_goals simp [Q, Q', Λ, offDiagMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]; ring
  have hdet : ∀ y : ℝ, IsUnit (Q y).det := fun y ↦ isUnit_det_zsDarbouxSpinorMat (hq_ne t y)
  rw [show (fun y ↦ zsDarbouxShift lam1 (q t y)) = fun y ↦ Q y * Λ * (Q y)⁻¹ from
    funext fun y ↦ zsDarbouxShift_eq_conj lam1 (hq_ne t y)]
  refine (hasEntryDerivAt_conj_pauli hdet hQ).congr_deriv ?_
  have hSx : Q x * Λ * (Q x)⁻¹ = zsDarbouxShift lam1 (q t x) :=
    (zsDarbouxShift_eq_conj lam1 (hq_ne t x)).symm
  have hQ'inv : Q' * (Q x)⁻¹ = (-Complex.I) • zsPauli3 * zsDarbouxShift lam1 (q t x) +
      Complex.I • offDiagMat (u t x) (starRingEnd ℂ (u t x)) := by
    rw [show Q' * (Q x)⁻¹ = ((-Complex.I) • zsPauli3) * (Q x * Λ * (Q x)⁻¹) +
        Complex.I • offDiagMat (u t x) (starRingEnd ℂ (u t x)) * (Q x * (Q x)⁻¹) by
      simp only [Q', Matrix.add_mul, Matrix.mul_assoc]]
    rw [hSx, Matrix.mul_nonsing_inv (Q x) (hdet x), Matrix.mul_one]
  rw [hSx, hQ'inv, shiftDerivX]

private lemma hasEntryDerivAt_shift_time {u : ℝ → ℝ → ℂ} {lam1 : ℂ} {q : ℝ → ℝ → Fin 2 → ℂ}
    (hlam1 : starRingEnd ℂ lam1 = -lam1) (hq_ne : ∀ t x : ℝ, q t x ≠ 0)
    (hq : IsShiftedZSLaxEigenfunction u lam1 q) (t x : ℝ) :
    Matrix.HasEntryDerivAt (fun s ↦ zsDarbouxShift lam1 (q s x))
      (shiftDerivT (u t x) (starRingEnd ℂ (u t x)) (deriv (u t) x)
        (starRingEnd ℂ (deriv (u t) x)) lam1 (zsDarbouxShift lam1 (q t x))) t := by
  let Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ zsDarbouxSpinorMat (q s x)
  let Λ : Matrix (Fin 2) (Fin 2) ℂ := lam1 • zsPauli3
  let A0 : Matrix (Fin 2) (Fin 2) ℂ :=
    (Complex.I * (u t x * starRingEnd ℂ (u t x) - 1)) • zsPauli3 -
      zsPauli3 * offDiagMat (deriv (u t) x) (starRingEnd ℂ (deriv (u t) x))
  have hq' := isShiftedZSLaxEigenfunction_iff.mp hq
  have hqs := isShiftedZSLaxEigenfunction_iff.mp hq.spinorConj
  have hqt0 := (hq' t x 0).2; have hqt1 := (hq' t x 1).2
  have hqs0 := (hqs t x 0).2; have hqs1 := (hqs t x 1).2
  simp only [hlam1, zsSpinorConj_apply_zero, zsSpinorConj_apply_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, zsShiftedLaxT_zero_zero, zsShiftedLaxT_zero_one, zsShiftedLaxT_one_zero,
    zsShiftedLaxT_one_one] at hqt0 hqt1 hqs0 hqs1
  push_cast at hqt0 hqt1 hqs0 hqs1
  simp only [coe_norm_sq_eq_mul_conj] at hqt0 hqt1 hqs0 hqs1
  let Q' : Matrix (Fin 2) (Fin 2) ℂ := (-2 * Complex.I * lam1 ^ 2) • zsPauli3 * Q t + A0 * Q t +
    (2 * Complex.I) • offDiagMat (u t x) (starRingEnd ℂ (u t x)) * Q t * Λ
  have hQ : Matrix.HasEntryDerivAt Q Q' t := by
    rw [Matrix.hasEntryDerivAt_iff]; intro i j; fin_cases i <;> fin_cases j
    all_goals first | refine hqt0.congr_deriv ?_ | refine hqs0.congr_deriv ?_ |
      refine hqt1.congr_deriv ?_ | refine hqs1.congr_deriv ?_
    all_goals simp [Q, Q', Λ, A0, offDiagMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]; ring
  have hdet : ∀ s : ℝ, IsUnit (Q s).det := fun s ↦ isUnit_det_zsDarbouxSpinorMat (hq_ne s x)
  rw [show (fun s ↦ zsDarbouxShift lam1 (q s x)) = fun s ↦ Q s * Λ * (Q s)⁻¹ from
    funext fun s ↦ zsDarbouxShift_eq_conj lam1 (hq_ne s x)]
  refine (hasEntryDerivAt_conj_pauli hdet hQ).congr_deriv ?_
  have hSt : Q t * Λ * (Q t)⁻¹ = zsDarbouxShift lam1 (q t x) :=
    (zsDarbouxShift_eq_conj lam1 (hq_ne t x)).symm
  have hQ'inv : Q' * (Q t)⁻¹ = (-2 * Complex.I * lam1 ^ 2) • zsPauli3 + A0 +
      (2 * Complex.I) • offDiagMat (u t x) (starRingEnd ℂ (u t x)) *
        zsDarbouxShift lam1 (q t x) := by
    rw [show Q' * (Q t)⁻¹ = ((-2 * Complex.I * lam1 ^ 2) • zsPauli3 + A0) * (Q t * (Q t)⁻¹) +
        (2 * Complex.I) • offDiagMat (u t x) (starRingEnd ℂ (u t x)) * (Q t * Λ * (Q t)⁻¹) by
      simp only [Q', Matrix.add_mul, Matrix.mul_assoc]]
    rw [hSt, Matrix.mul_nonsing_inv (Q t) (hdet t), Matrix.mul_one]
  rw [hSt, hQ'inv, shiftDerivT]

private lemma darboux_laxX_alg (u ub lam a b c : ℂ) :
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; c, -a];
    let U : Matrix (Fin 2) (Fin 2) ℂ := offDiagMat u ub;
    let U1 : Matrix (Fin 2) (Fin 2) ℂ := U - Matrix.adCommutator zsPauli3 S;
    let L0 : Matrix (Fin 2) (Fin 2) ℂ := (-Complex.I * lam) • zsPauli3 + Complex.I • U;
    let L1 : Matrix (Fin 2) (Fin 2) ℂ := (-Complex.I * lam) • zsPauli3 + Complex.I • U1;
    -shiftDerivX u ub S + (lam • 1 - S) * L0 - L1 * (lam • 1 - S) = 0 := by
  intro S U U1 L0 L1; ext i j
  rw [Matrix.zero_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    (simp [S, U, U1, L0, L1, shiftDerivX, offDiagMat, Matrix.adCommutator_apply,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring)

private lemma darboux_laxT_alg (u ub ux uxb lam a b c lam1 : ℂ) (hsq : a ^ 2 + b * c = lam1 ^ 2) :
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; c, -a];
    let U : Matrix (Fin 2) (Fin 2) ℂ := offDiagMat u ub;
    let Ux : Matrix (Fin 2) (Fin 2) ℂ := offDiagMat ux uxb;
    let U1 : Matrix (Fin 2) (Fin 2) ℂ := U - Matrix.adCommutator zsPauli3 S;
    let U1x : Matrix (Fin 2) (Fin 2) ℂ := Ux - Matrix.adCommutator zsPauli3 (shiftDerivX u ub S);
    let V0 : Matrix (Fin 2) (Fin 2) ℂ :=
      (-2 * Complex.I * lam ^ 2 + Complex.I * (u * ub - 1)) • zsPauli3 -
        zsPauli3 * Ux + (2 * Complex.I * lam) • U;
    let V1 : Matrix (Fin 2) (Fin 2) ℂ :=
      (-2 * Complex.I * lam ^ 2 + Complex.I * (U1 0 1 * U1 1 0 - 1)) • zsPauli3 -
        zsPauli3 * U1x + (2 * Complex.I * lam) • U1;
    -shiftDerivT u ub ux uxb lam1 S + (lam • 1 - S) * V0 - V1 * (lam • 1 - S) = 0 := by
  intro S U Ux U1 U1x V0 V1; dsimp only [shiftDerivT]; rw [← hsq]; ext i j
  rw [Matrix.zero_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    (simp [S, U, Ux, U1, U1x, V0, V1, shiftDerivX, offDiagMat,
      Matrix.adCommutator_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]; ring)

private lemma shift_entry_sq_eq {q : Fin 2 → ℂ} (hq : q ≠ 0) (lam1 : ℂ) :
    zsDarbouxShift lam1 q 1 1 = -zsDarbouxShift lam1 q 0 0 ∧
      zsDarbouxShift lam1 q 0 0 ^ 2 +
        zsDarbouxShift lam1 q 0 1 * zsDarbouxShift lam1 q 1 0 = lam1 ^ 2 := by
  have htr := trace_zsDarbouxShift lam1 hq
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at htr
  refine ⟨by linear_combination htr, ?_⟩
  simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using
    congrFun (congrFun (zsDarbouxShift_sq lam1 hq) 0) 0

private lemma zsDarbouxShift_eq_mat {q : Fin 2 → ℂ} (hq : q ≠ 0) (lam1 : ℂ) :
    zsDarbouxShift lam1 q = !![zsDarbouxShift lam1 q 0 0, zsDarbouxShift lam1 q 0 1;
      zsDarbouxShift lam1 q 1 0, -zsDarbouxShift lam1 q 0 0] := by
  obtain ⟨h11, _⟩ := shift_entry_sq_eq hq lam1
  ext i j; fin_cases i <;> fin_cases j <;> simp [h11]

private lemma hasEntryDerivAt_adComm_pauli3 {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {F' : Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ} (hF : Matrix.HasEntryDerivAt F F' x) :
    Matrix.HasEntryDerivAt (fun y ↦ Matrix.adCommutator zsPauli3 (F y))
      (Matrix.adCommutator zsPauli3 F') x := by
  simp_rw [Matrix.adCommutator_apply]
  exact (((Matrix.HasEntryDerivAt.const zsPauli3 x).mul hF).sub
    (hF.mul (Matrix.HasEntryDerivAt.const zsPauli3 x))).congr_deriv (by
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero])

private lemma hasDerivAt_darbouxPotential_space {u : ℝ → ℝ → ℂ} {lam1 : ℂ}
    {q : ℝ → ℝ → Fin 2 → ℂ} (hlam1 : starRingEnd ℂ lam1 = -lam1)
    (hu : ∀ t : ℝ, Differentiable ℝ (u t)) (hq_ne : ∀ t x : ℝ, q t x ≠ 0)
    (hq : IsShiftedZSLaxEigenfunction u lam1 q) (t x : ℝ) :
    HasDerivAt (fun y ↦ zsDarbouxPotential lam1 (u t y) (q t y))
      (deriv (u t) x - Matrix.adCommutator zsPauli3
        (shiftDerivX (u t x) (starRingEnd ℂ (u t x)) (zsDarbouxShift lam1 (q t x))) 0 1) x := by
  rw [show (fun y ↦ zsDarbouxPotential lam1 (u t y) (q t y)) = fun y ↦
      u t y - Matrix.adCommutator zsPauli3 (zsDarbouxShift lam1 (q t y)) 0 1 from funext fun y ↦ by
    simpa [offDiagMat] using congrFun (congrFun (zsPotentialMat_darboux lam1 (u t y)
      (hq_ne t y) hlam1) 0) 1]
  exact (hu t x).hasDerivAt.sub
    ((hasEntryDerivAt_adComm_pauli3 (hasEntryDerivAt_shift_space hlam1 hq_ne hq t x)).apply 0 1)

/-- **Darboux covariance for background-shifted Zakharov–Shabat Lax eigenfunctions**: if
$\overline{\lambda_1} = -\lambda_1$, $u$ is spatially differentiable, and $q$ is a
nowhere-vanishing background-shifted Lax eigenfunction for $u$ at $\lambda_1$, then for every
$\lambda \in \mathbb{C}$ and every background-shifted Lax eigenfunction $\psi$ for $u$ at
$\lambda$, the dressed spinor $\psi^{[1]} = \widehat{D}(\lambda; \lambda_1, q)\psi$ is a
background-shifted Lax eigenfunction for $u^{[1]} = \mathcal{D}_{\lambda_1}(u, q)$ at $\lambda$. -/
theorem isShiftedZSLaxEigenfunction_darboux {u : ℝ → ℝ → ℂ} {lam1 : ℂ}
    {q : ℝ → ℝ → Fin 2 → ℂ} (hlam1 : starRingEnd ℂ lam1 = -lam1)
    (hu : ∀ t : ℝ, Differentiable ℝ (u t)) (hq_ne : ∀ t x : ℝ, q t x ≠ 0)
    (hq : IsShiftedZSLaxEigenfunction u lam1 q) {lam : ℂ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsShiftedZSLaxEigenfunction u lam ψ) :
    IsShiftedZSLaxEigenfunction (fun t x ↦ zsDarbouxPotential lam1 (u t x) (q t x)) lam
      (fun t x ↦ (zsDarbouxMatrix lam lam1 (q t x)).mulVec (ψ t x)) := by
  refine isShiftedZSLaxEigenfunction_iff.mpr fun t x i ↦ ?_
  have hψ' := isShiftedZSLaxEigenfunction_iff.mp hψ
  let u1 : ℝ → ℝ → ℂ := fun s y ↦ zsDarbouxPotential lam1 (u s y) (q s y)
  have hSx := hasEntryDerivAt_shift_space hlam1 hq_ne hq t x
  have hSt := hasEntryDerivAt_shift_time hlam1 hq_ne hq t x
  have hDx : Matrix.HasEntryDerivAt (fun y ↦ zsDarbouxMatrix lam lam1 (q t y))
      (-shiftDerivX (u t x) (starRingEnd ℂ (u t x)) (zsDarbouxShift lam1 (q t x))) x := by
    simp_rw [zsDarbouxMatrix_eq_sub_shift]
    exact ((Matrix.HasEntryDerivAt.const (lam • 1) x).sub hSx).congr_deriv (zero_sub _)
  have hDt : Matrix.HasEntryDerivAt (fun s ↦ zsDarbouxMatrix lam lam1 (q s x))
      (-shiftDerivT (u t x) (starRingEnd ℂ (u t x)) (deriv (u t) x)
        (starRingEnd ℂ (deriv (u t) x)) lam1 (zsDarbouxShift lam1 (q t x))) t := by
    simp_rw [zsDarbouxMatrix_eq_sub_shift]
    exact ((Matrix.HasEntryDerivAt.const (lam • 1) t).sub hSt).congr_deriv (zero_sub _)
  have hSmat := zsDarbouxShift_eq_mat (hq_ne t x) lam1
  obtain ⟨_, hsq⟩ := shift_entry_sq_eq (hq_ne t x) lam1
  have hU1_eq := zsPotentialMat_darboux lam1 (u t x) (hq_ne t x) hlam1
  have hu1_dx := hasDerivAt_darbouxPotential_space hlam1 hu hq_ne hq t x
  have hu1x_conj : starRingEnd ℂ (deriv (u1 t) x) = starRingEnd ℂ (deriv (u t) x) -
      Matrix.adCommutator zsPauli3 (shiftDerivX (u t x) (starRingEnd ℂ (u t x))
        (zsDarbouxShift lam1 (q t x))) 1 0 := by
    have hconj1 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (hu1_dx.congr_deriv hu1_dx.deriv.symm)
    change HasDerivAt (fun y ↦ starRingEnd ℂ (u1 t y)) _ x at hconj1
    rw [show (fun y ↦ starRingEnd ℂ (u1 t y)) = fun y ↦
        starRingEnd ℂ (u t y) - Matrix.adCommutator zsPauli3 (zsDarbouxShift lam1 (q t y)) 1 0 from
      funext fun y ↦ by
        simpa [u1, offDiagMat] using
          congrFun (congrFun (zsPotentialMat_darboux lam1 (u t y) (hq_ne t y) hlam1) 1) 0]
      at hconj1
    exact hconj1.unique ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (hu t x).hasDerivAt).sub ((hasEntryDerivAt_adComm_pauli3 hSx).apply 1 0))
  have hu1x_val : deriv (u1 t) x = deriv (u t) x - Matrix.adCommutator zsPauli3
      (shiftDerivX (u t x) (starRingEnd ℂ (u t x)) (zsDarbouxShift lam1 (q t x))) 0 1 :=
    hu1_dx.deriv
  have hU1x_eq : offDiagMat (deriv (u1 t) x) (starRingEnd ℂ (deriv (u1 t) x)) =
      offDiagMat (deriv (u t) x) (starRingEnd ℂ (deriv (u t) x)) - Matrix.adCommutator zsPauli3
        (shiftDerivX (u t x) (starRingEnd ℂ (u t x)) (zsDarbouxShift lam1 (q t x))) := by
    ext r c; fin_cases r <;> fin_cases c
    · simp [offDiagMat, Matrix.adCommutator_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [offDiagMat, hu1x_val, Matrix.adCommutator_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [offDiagMat, hu1x_conj, Matrix.adCommutator_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [offDiagMat, Matrix.adCommutator_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hmatX : -shiftDerivX (u t x) (starRingEnd ℂ (u t x)) (zsDarbouxShift lam1 (q t x)) +
      zsDarbouxMatrix lam lam1 (q t x) * zsLaxX (u t x) lam =
      zsLaxX (u1 t x) lam * zsDarbouxMatrix lam lam1 (q t x) := by
    rw [zsDarbouxMatrix_eq_sub_shift, zsLaxX_eq_offDiag, zsLaxX_eq_offDiag, hU1_eq, hSmat]
    exact eq_of_sub_eq_zero (darboux_laxX_alg _ _ _ _ _ _)
  have hmatT : -shiftDerivT (u t x) (starRingEnd ℂ (u t x)) (deriv (u t) x)
        (starRingEnd ℂ (deriv (u t) x)) lam1 (zsDarbouxShift lam1 (q t x)) +
      zsDarbouxMatrix lam lam1 (q t x) * zsShiftedLaxT (u t x) (deriv (u t) x) lam =
      zsShiftedLaxT (u1 t x) (deriv (u1 t) x) lam * zsDarbouxMatrix lam lam1 (q t x) := by
    have hnorm1 : u1 t x * starRingEnd ℂ (u1 t x) =
        (offDiagMat (u t x) (starRingEnd ℂ (u t x)) -
          Matrix.adCommutator zsPauli3 (zsDarbouxShift lam1 (q t x))) 0 1 *
        (offDiagMat (u t x) (starRingEnd ℂ (u t x)) -
          Matrix.adCommutator zsPauli3 (zsDarbouxShift lam1 (q t x))) 1 0 := by
      rw [← hU1_eq]; rfl
    rw [zsDarbouxMatrix_eq_sub_shift, zsShiftedLaxT_eq_offDiag, zsShiftedLaxT_eq_offDiag,
      hU1_eq, hU1x_eq, hnorm1, hSmat]
    exact eq_of_sub_eq_zero (darboux_laxT_alg _ _ _ _ _ _ _ _ _ hsq)
  refine ⟨(hDx.mulVec (fun j ↦ (hψ' t x j).1) i).congr_deriv ?_,
    (hDt.mulVec (fun j ↦ (hψ' t x j).2) i).congr_deriv ?_⟩
  · rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hmatX, ← Matrix.mulVec_mulVec]
  · rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hmatT, ← Matrix.mulVec_mulVec]

private lemma contDiff_two_spinor_space {u : ℝ → ℝ → ℂ} {lam : ℂ} {q : ℝ → ℝ → Fin 2 → ℂ}
    (hu : ∀ t : ℝ, ContDiff ℝ 2 (u t)) (hq : IsShiftedZSLaxEigenfunction u lam q)
    (t : ℝ) (i : Fin 2) : ContDiff ℝ 2 (fun y ↦ q t y i) := by
  have hq' := isShiftedZSLaxEigenfunction_iff.mp hq
  have hdiff : ∀ j : Fin 2, Differentiable ℝ (fun y ↦ q t y j) :=
    fun j y ↦ (hq' t y j).1.differentiableAt
  have hder : ∀ j : Fin 2, deriv (fun y ↦ q t y j) =
      fun y ↦ (zsLaxX (u t y) lam).mulVec (q t y) j :=
    fun j ↦ funext fun y ↦ (hq' t y j).1.deriv
  have hc1 : ∀ j : Fin 2, ContDiff ℝ 1 (fun y ↦ q t y j) := fun j ↦ by
    rw [contDiff_one_iff_deriv]; refine ⟨hdiff j, ?_⟩; rw [hder j]
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, zsLaxX_zero_zero, zsLaxX_zero_one, zsLaxX_one_zero, zsLaxX_one_one]
    · exact (continuous_const.mul (hdiff 0).continuous).add
        ((continuous_const.mul (hu t).continuous).mul (hdiff 1).continuous)
    · exact ((continuous_const.mul (Complex.continuous_conj.comp (hu t).continuous)).mul
        (hdiff 0).continuous).add (continuous_const.mul (hdiff 1).continuous)
  rw [show (2 : WithTop ℕ∞) = ((1 + 1 : ℕ) : WithTop ℕ∞) from rfl,
    contDiff_nat_succ_iff_contDiff_one_iteratedDeriv]
  refine ⟨hc1 i, ?_⟩; rw [iteratedDeriv_one, hder i]
  have hu1 : ContDiff ℝ 1 (u t) := (hu t).of_le (by decide)
  fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, zsLaxX_zero_zero, zsLaxX_zero_one, zsLaxX_one_zero, zsLaxX_one_one]
  · exact (contDiff_const.mul (hc1 0)).add ((contDiff_const.mul hu1).mul (hc1 1))
  · exact ((contDiff_const.mul (Complex.conjCLE.contDiff.comp hu1)).mul (hc1 0)).add
      (contDiff_const.mul (hc1 1))

private lemma darboux_nls_alg (u ub ux uxb uxx uxxb a b c : ℂ) :
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; c, -a];
    let U : Matrix (Fin 2) (Fin 2) ℂ := offDiagMat u ub;
    let Ux : Matrix (Fin 2) (Fin 2) ℂ := offDiagMat ux uxb;
    let Uxx : Matrix (Fin 2) (Fin 2) ℂ := offDiagMat uxx uxxb;
    let Sx : Matrix (Fin 2) (Fin 2) ℂ := shiftDerivX u ub S;
    let Sxx : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.adCommutator ((-Complex.I) • zsPauli3 * Sx + Complex.I • Ux) S +
        Matrix.adCommutator ((-Complex.I) • zsPauli3 * S + Complex.I • U) Sx;
    let St : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.adCommutator ((-2 * Complex.I * (a ^ 2 + b * c)) • zsPauli3 +
        ((Complex.I * (u * ub - 1)) • zsPauli3 - zsPauli3 * Ux) +
        (2 * Complex.I) • U * S) S;
    let ut : ℂ := Complex.I * (uxx + 2 * (u * ub - 1) * u);
    let u1 : ℂ := (U - Matrix.adCommutator zsPauli3 S) 0 1;
    let u1b : ℂ := (U - Matrix.adCommutator zsPauli3 S) 1 0;
    let u1t : ℂ := ut - Matrix.adCommutator zsPauli3 St 0 1;
    let u1xx : ℂ := (Uxx - Matrix.adCommutator zsPauli3 Sxx) 0 1;
    Complex.I * u1t + u1xx + 2 * (u1 * u1b - 1) * u1 = 0 := by
  intro S U Ux Uxx Sx Sxx St ut u1 u1b u1t u1xx
  simp [S, U, Ux, Uxx, Sx, Sxx, St, ut, u1, u1b, u1t, u1xx, shiftDerivX, offDiagMat,
    Matrix.adCommutator_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring_nf; simp only [Complex.I_sq]; ring

/-- **Darboux invariance for background-shifted focusing cubic NLS**: if
$\overline{\lambda_1} = -\lambda_1$, $u$ solves `IsNLSSolution 2 (fun s ↦ s - 1) u`, and $q$ is
a nowhere-vanishing background-shifted Lax eigenfunction for $u$ at $\lambda_1$, then the
Darboux-dressed potential $u^{[1]} = \mathcal{D}_{\lambda_1}(u, q)$ again solves
`IsNLSSolution 2 (fun s ↦ s - 1) u^{[1]}`. -/
theorem isShiftedNLSSolution_darbouxPotential {u : ℝ → ℝ → ℂ} {lam1 : ℂ}
    {q : ℝ → ℝ → Fin 2 → ℂ} (hlam1 : starRingEnd ℂ lam1 = -lam1)
    (hu : IsNLSSolution 2 (fun s ↦ s - 1) u) (hq_ne : ∀ t x : ℝ, q t x ≠ 0)
    (hq : IsShiftedZSLaxEigenfunction u lam1 q) :
    IsNLSSolution 2 (fun s ↦ s - 1) (fun t x ↦ zsDarbouxPotential lam1 (u t x) (q t x)) := by
  obtain ⟨hudt, huc2, _⟩ := isNLSSolution_iff.mp hu
  let u1 : ℝ → ℝ → ℂ := fun t x ↦ zsDarbouxPotential lam1 (u t x) (q t x)
  have hu1_c2 : ∀ t : ℝ, ContDiff ℝ 2 (u1 t) := fun t ↦ by
    have hq0 := contDiff_two_spinor_space huc2 hq t 0
    have hq1 := contDiff_two_spinor_space huc2 hq t 1
    have hns : ContDiff ℝ 2 (fun y ↦ (zsSpinorNormSq (q t y) : ℂ)) := by
      simp_rw [ofReal_zsSpinorNormSq]
      exact (hq0.mul (Complex.conjCLE.contDiff.comp hq0)).add
        (hq1.mul (Complex.conjCLE.contDiff.comp hq1))
    have hnum : ContDiff ℝ 2 (fun y ↦ (4 * lam1) * q t y 0 * starRingEnd ℂ (q t y 1)) :=
      ((contDiff_const.mul hq0).mul (Complex.conjCLE.contDiff.comp hq1))
    have hquot : ContDiff ℝ 2 (fun y ↦
        4 * lam1 * q t y 0 * starRingEnd ℂ (q t y 1) / (zsSpinorNormSq (q t y) : ℂ)) := by
      have hinv : ContDiff ℝ 2 (fun y ↦ (zsSpinorNormSq (q t y) : ℂ)⁻¹) :=
        hns.inv fun y ↦ Complex.ofReal_ne_zero.mpr (zsSpinorNormSq_ne_zero (hq_ne t y))
      convert hnum.mul hinv using 1
      ext y; simp [div_eq_mul_inv, mul_assoc]
    exact (huc2 t).sub hquot
  have hu1_dt : ∀ t x : ℝ, HasDerivAt (fun s ↦ u1 s x)
      (deriv (fun s ↦ u s x) t - Matrix.adCommutator zsPauli3
        (shiftDerivT (u t x) (starRingEnd ℂ (u t x)) (deriv (u t) x)
          (starRingEnd ℂ (deriv (u t) x)) lam1 (zsDarbouxShift lam1 (q t x))) 0 1) t := by
    intro t x
    rw [show (fun s ↦ u1 s x) = fun s ↦
        u s x - Matrix.adCommutator zsPauli3 (zsDarbouxShift lam1 (q s x)) 0 1 from
      funext fun s ↦ (by
        simpa [u1, offDiagMat] using congrFun (congrFun (zsPotentialMat_darboux lam1 (u s x)
          (hq_ne s x) hlam1) 0) 1)]
    exact (hudt t x).hasDerivAt.sub
      ((hasEntryDerivAt_adComm_pauli3 (hasEntryDerivAt_shift_time hlam1 hq_ne hq t x)).apply 0 1)
  refine isNLSSolution_iff.mpr ⟨fun t x ↦ (hu1_dt t x).differentiableAt, hu1_c2, fun t x ↦ ?_⟩
  have hu1_d1 : ∀ y : ℝ, deriv (u1 t) y = deriv (u t) y - Matrix.adCommutator zsPauli3
      (shiftDerivX (u t y) (starRingEnd ℂ (u t y)) (zsDarbouxShift lam1 (q t y))) 0 1 :=
    fun y ↦ (hasDerivAt_darbouxPotential_space hlam1
      (fun s ↦ (huc2 s).differentiable (by decide)) hq_ne hq t y).deriv
  have hd_u : HasDerivAt (u t) (deriv (u t) x) x :=
    ((huc2 t).differentiable (by decide) x).hasDerivAt
  have hd_ux : HasDerivAt (deriv (u t)) (iteratedDeriv 2 (u t) x) x := by
    have hd := ((huc2 t).differentiable_iteratedDeriv 1
      (by decide : (1 : WithTop ℕ∞) < 2) x).hasDerivAt
    rw [iteratedDeriv_one] at hd; rwa [iteratedDeriv_succ, iteratedDeriv_one]
  have hSx := hasEntryDerivAt_shift_space hlam1 hq_ne hq t x
  have hIU : Matrix.HasEntryDerivAt (fun y ↦ Complex.I • offDiagMat (u t y) (starRingEnd ℂ (u t y)))
      (Complex.I • offDiagMat (deriv (u t) x) (starRingEnd ℂ (deriv (u t) x))) x := by
    rw [Matrix.hasEntryDerivAt_iff]; intro i j; fin_cases i <;> fin_cases j <;>
      simp only [offDiagMat, Matrix.smul_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero]
    · exact hasDerivAt_const x 0
    · exact hd_u.const_mul Complex.I
    · exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hd_u).const_mul
        Complex.I
    · exact hasDerivAt_const x 0
  have hA : Matrix.HasEntryDerivAt
      (fun y ↦ (-Complex.I) • zsPauli3 * zsDarbouxShift lam1 (q t y) +
        Complex.I • offDiagMat (u t y) (starRingEnd ℂ (u t y)))
      ((-Complex.I) • zsPauli3 *
        shiftDerivX (u t x) (starRingEnd ℂ (u t x)) (zsDarbouxShift lam1 (q t x)) +
        Complex.I • offDiagMat (deriv (u t) x) (starRingEnd ℂ (deriv (u t) x))) x :=
    (((Matrix.HasEntryDerivAt.const ((-Complex.I) • zsPauli3) x).mul hSx).add hIU).congr_deriv
      (by simp only [Matrix.zero_mul, zero_add])
  let Sx := shiftDerivX (u t x) (starRingEnd ℂ (u t x)) (zsDarbouxShift lam1 (q t x))
  let Sxx := Matrix.adCommutator ((-Complex.I) • zsPauli3 * Sx +
      Complex.I • offDiagMat (deriv (u t) x) (starRingEnd ℂ (deriv (u t) x)))
      (zsDarbouxShift lam1 (q t x)) +
    Matrix.adCommutator ((-Complex.I) • zsPauli3 * zsDarbouxShift lam1 (q t x) +
      Complex.I • offDiagMat (u t x) (starRingEnd ℂ (u t x))) Sx
  have hSx_deriv : Matrix.HasEntryDerivAt
      (fun y ↦ shiftDerivX (u t y) (starRingEnd ℂ (u t y)) (zsDarbouxShift lam1 (q t y)))
      Sxx x := by
    simp only [shiftDerivX, Matrix.adCommutator_apply]
    exact (hA.mul hSx).sub (hSx.mul hA) |>.congr_deriv (by
      dsimp only [Sxx, Sx]; ext r c; fin_cases r <;> fin_cases c <;>
        simp [Matrix.adCommutator_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
  have hd_u1x : HasDerivAt (deriv (u1 t)) (iteratedDeriv 2 (u t) x -
      Matrix.adCommutator zsPauli3 Sxx 0 1) x := by
    rw [funext hu1_d1]; exact hd_ux.sub ((hasEntryDerivAt_adComm_pauli3 hSx_deriv).apply 0 1)
  have hut_eq : deriv (fun s ↦ u s x) t = Complex.I * (iteratedDeriv 2 (u t) x +
      2 * (u t x * starRingEnd ℂ (u t x) - 1) * u t x) := by
    have h := (hu.hasDerivAt_time t x).deriv; push_cast at h
    simpa [coe_norm_sq_eq_mul_conj] using h
  rw [show (fun s ↦ zsDarbouxPotential lam1 (u s x) (q s x)) = fun s ↦ u1 s x from rfl,
    show (fun y ↦ zsDarbouxPotential lam1 (u t y) (q t y)) = u1 t from rfl,
    (hu1_dt t x).deriv, iteratedDeriv_succ, iteratedDeriv_one, hd_u1x.deriv, hut_eq]
  have hSmat := zsDarbouxShift_eq_mat (hq_ne t x) lam1
  obtain ⟨_, hsq⟩ := shift_entry_sq_eq (hq_ne t x) lam1
  have hU1_eq := zsPotentialMat_darboux lam1 (u t x) (hq_ne t x) hlam1
  have hnorm1 : ((2 * (‖zsDarbouxPotential lam1 (u t x) (q t x)‖ ^ 2 - 1) : ℝ) : ℂ) =
      2 * ((offDiagMat (u t x) (starRingEnd ℂ (u t x)) -
        Matrix.adCommutator zsPauli3 (zsDarbouxShift lam1 (q t x))) 0 1 *
        (offDiagMat (u t x) (starRingEnd ℂ (u t x)) -
          Matrix.adCommutator zsPauli3 (zsDarbouxShift lam1 (q t x))) 1 0 - 1) := by
    push_cast; rw [coe_norm_sq_eq_mul_conj, ← hU1_eq]; rfl
  have hu1_val : zsDarbouxPotential lam1 (u t x) (q t x) =
      (offDiagMat (u t x) (starRingEnd ℂ (u t x)) -
        Matrix.adCommutator zsPauli3 (zsDarbouxShift lam1 (q t x))) 0 1 := by
    rw [← hU1_eq]; rfl
  rw [hnorm1, hu1_val, shiftDerivT, ← hsq]; dsimp only [Sxx, Sx]; rw [hSmat]
  exact darboux_nls_alg (u t x) (starRingEnd ℂ (u t x)) (deriv (u t) x)
    (starRingEnd ℂ (deriv (u t) x)) (iteratedDeriv 2 (u t) x)
    (starRingEnd ℂ (iteratedDeriv 2 (u t) x)) (zsDarbouxShift lam1 (q t x) 0 0)
    (zsDarbouxShift lam1 (q t x) 0 1) (zsDarbouxShift lam1 (q t x) 1 0)

/-- Transformed spatial fundamental matrix $\Phi_1(x) =
\widehat{D}(\lambda; \lambda_1, q(t, x)) \Phi_0(x) \widehat{D}(\lambda; \lambda_1, q(t, 0))^{-1}$
satisfies $\Phi_1(0) = I_2$ and $\partial_x \Phi_1 = \mathcal{L}_{\mathrm{ZS}}(u^{[1]}, \lambda)
\Phi_1$ whenever $\lambda^2 \neq \lambda_1^2$. -/
theorem hasEntryDerivAt_darbouxFundamentalMatrix {u : ℝ → ℝ → ℂ} {lam1 lam : ℂ}
    {q : ℝ → ℝ → Fin 2 → ℂ} (hlam1 : starRingEnd ℂ lam1 = -lam1)
    (hq_ne : ∀ t x : ℝ, q t x ≠ 0) (hq : IsShiftedZSLaxEigenfunction u lam1 q)
    (hlam : lam ^ 2 ≠ lam1 ^ 2) {Φ₀ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hΦ₀_init : Φ₀ 0 = 1)
    (hΦ₀_ode : ∀ x : ℝ, Matrix.HasEntryDerivAt Φ₀ (zsLaxX (u t x) lam * Φ₀ x) x) :
    let Φ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦
      zsDarbouxMatrix lam lam1 (q t x) * Φ₀ x * (zsDarbouxMatrix lam lam1 (q t 0))⁻¹
    Φ₁ 0 = 1 ∧ ∀ x : ℝ, Matrix.HasEntryDerivAt Φ₁
      (zsLaxX (zsDarbouxPotential lam1 (u t x) (q t x)) lam * Φ₁ x) x := by
  intro Φ₁
  refine ⟨by simp [Φ₁, hΦ₀_init, zsDarbouxMatrix_mul_inv hlam (hq_ne t 0)], fun x ↦ ?_⟩
  have hSx := hasEntryDerivAt_shift_space hlam1 hq_ne hq t x
  have hDx : Matrix.HasEntryDerivAt (fun y ↦ zsDarbouxMatrix lam lam1 (q t y))
      (-shiftDerivX (u t x) (starRingEnd ℂ (u t x)) (zsDarbouxShift lam1 (q t x))) x := by
    simp_rw [zsDarbouxMatrix_eq_sub_shift]
    exact ((Matrix.HasEntryDerivAt.const (lam • 1) x).sub hSx).congr_deriv (zero_sub _)
  have hmat : -shiftDerivX (u t x) (starRingEnd ℂ (u t x)) (zsDarbouxShift lam1 (q t x)) +
      zsDarbouxMatrix lam lam1 (q t x) * zsLaxX (u t x) lam =
      zsLaxX (zsDarbouxPotential lam1 (u t x) (q t x)) lam *
        zsDarbouxMatrix lam lam1 (q t x) := by
    rw [zsDarbouxMatrix_eq_sub_shift, zsLaxX_eq_offDiag, zsLaxX_eq_offDiag,
      zsPotentialMat_darboux lam1 (u t x) (hq_ne t x) hlam1, zsDarbouxShift_eq_mat (hq_ne t x) lam1]
    exact eq_of_sub_eq_zero (darboux_laxX_alg _ _ _ _ _ _)
  refine ((hDx.mul (hΦ₀_ode x)).mul
    (Matrix.HasEntryDerivAt.const (zsDarbouxMatrix lam lam1 (q t 0))⁻¹ x)).congr_deriv ?_
  simp only [Φ₁, Matrix.mul_zero, add_zero]
  rw [← Matrix.mul_assoc (zsDarbouxMatrix lam lam1 (q t x)) _ (Φ₀ x), ← Matrix.add_mul, hmat]
  simp only [Matrix.mul_assoc]

private lemma det_eq_one_of_trace_zero_ode {M Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hinit : Φ 0 = 1) (htr : ∀ x : ℝ, (M x).trace = 0)
    (hode : ∀ x : ℝ, Matrix.HasEntryDerivAt Φ (M x * Φ x) x) (x : ℝ) : (Φ x).det = 1 := by
  have hdet0 : ∀ y : ℝ, HasDerivAt (fun z ↦ (Φ z).det) 0 y := fun y ↦ by
    rw [show (fun z ↦ (Φ z).det) = fun z ↦ Φ z 0 0 * Φ z 1 1 - Φ z 0 1 * Φ z 1 0 from
      funext fun z ↦ Matrix.det_fin_two (Φ z)]
    refine ((((hode y).apply 0 0).mul ((hode y).apply 1 1)).sub
      (((hode y).apply 0 1).mul ((hode y).apply 1 0))).congr_deriv ?_
    have hty := htr y
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at hty
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (Φ y 0 0 * Φ y 1 1 - Φ y 0 1 * Φ y 1 0) * hty
  rw [is_const_of_deriv_eq_zero (fun y ↦ (hdet0 y).differentiableAt)
    (fun y ↦ (hdet0 y).deriv) x 0, hinit, Matrix.det_one]

/-- Uniqueness of the dressed spatial fundamental matrix: for $\lambda^2 \neq \lambda_1^2$, any
fundamental matrix $\Phi_1$ solving $\partial_x \Phi_1 = \mathcal{L}_{\mathrm{ZS}}(u^{[1]},
\lambda)\Phi_1$ with $\Phi_1(0) = I_2$ equals $\widehat{D}(\lambda; \lambda_1, q(t, x))
\Phi_0(x) \widehat{D}(\lambda; \lambda_1, q(t, 0))^{-1}$. -/
theorem darbouxFundamentalMatrix_eq {u : ℝ → ℝ → ℂ} {lam1 lam : ℂ} {q : ℝ → ℝ → Fin 2 → ℂ}
    (hlam1 : starRingEnd ℂ lam1 = -lam1) (hq_ne : ∀ t x : ℝ, q t x ≠ 0)
    (hq : IsShiftedZSLaxEigenfunction u lam1 q) (hlam : lam ^ 2 ≠ lam1 ^ 2)
    {Φ₀ Φ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ} (hΦ₀_init : Φ₀ 0 = 1)
    (hΦ₀_ode : ∀ x : ℝ, Matrix.HasEntryDerivAt Φ₀ (zsLaxX (u t x) lam * Φ₀ x) x)
    (hΦ₁_init : Φ₁ 0 = 1)
    (hΦ₁_ode : ∀ x : ℝ, Matrix.HasEntryDerivAt Φ₁
      (zsLaxX (zsDarbouxPotential lam1 (u t x) (q t x)) lam * Φ₁ x) x) (x : ℝ) :
    Φ₁ x = zsDarbouxMatrix lam lam1 (q t x) * Φ₀ x * (zsDarbouxMatrix lam lam1 (q t 0))⁻¹ := by
  let Φtilde : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦
    zsDarbouxMatrix lam lam1 (q t y) * Φ₀ y * (zsDarbouxMatrix lam lam1 (q t 0))⁻¹
  obtain ⟨hinit_t, hode_t⟩ :=
    hasEntryDerivAt_darbouxFundamentalMatrix hlam1 hq_ne hq hlam hΦ₀_init hΦ₀_ode
  have hdet1 : ∀ y : ℝ, IsUnit (Φ₁ y).det := fun y ↦ by
    rw [det_eq_one_of_trace_zero_ode hΦ₁_init (fun z ↦ trace_zsLaxX _ lam) hΦ₁_ode y]
    exact isUnit_one
  have hconst_d : ∀ y : ℝ, Matrix.HasEntryDerivAt (fun z ↦ (Φ₁ z)⁻¹ * Φtilde z) 0 y := fun y ↦
    ((hasEntryDerivAt_inv_fin_two hdet1 (hΦ₁_ode y)).mul (hode_t y)).congr_deriv <| by
      simp only [Matrix.neg_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Φ₁ y) (Φ₁ y)⁻¹, Matrix.mul_nonsing_inv _ (hdet1 y),
        Matrix.one_mul, neg_add_cancel]
  have heq : (Φ₁ x)⁻¹ * Φtilde x = (Φ₁ 0)⁻¹ * Φtilde 0 := Matrix.ext fun i j ↦
    is_const_of_deriv_eq_zero (fun y ↦ ((hconst_d y).apply i j).differentiableAt)
      (fun y ↦ ((hconst_d y).apply i j).deriv) x 0
  rw [hΦ₁_init, show Φtilde 0 = 1 from hinit_t, inv_one, Matrix.one_mul] at heq
  calc Φ₁ x = Φ₁ x * ((Φ₁ x)⁻¹ * Φtilde x) := by rw [heq, Matrix.mul_one]
    _ = Φtilde x := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hdet1 x), Matrix.one_mul]

/-- **Periodic monodromy trace preservation**: whenever $P(q(t, L)) = P(q(t, 0))$ and
$\lambda^2 \neq \lambda_1^2$, the dressed monodromy matrix has the same trace as $\Phi_0(L)$. -/
theorem trace_darbouxMonodromy_eq {u : ℝ → ℝ → ℂ} {lam1 lam : ℂ} {q : ℝ → ℝ → Fin 2 → ℂ}
    (hlam1 : starRingEnd ℂ lam1 = -lam1) (hq_ne : ∀ t x : ℝ, q t x ≠ 0)
    (hq : IsShiftedZSLaxEigenfunction u lam1 q) (hlam : lam ^ 2 ≠ lam1 ^ 2)
    {Φ₀ Φ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {t L : ℝ}
    (hper : zsDarbouxProj (q t L) = zsDarbouxProj (q t 0))
    (hΦ₀_init : Φ₀ 0 = 1)
    (hΦ₀_ode : ∀ x : ℝ, Matrix.HasEntryDerivAt Φ₀ (zsLaxX (u t x) lam * Φ₀ x) x)
    (hΦ₁_init : Φ₁ 0 = 1)
    (hΦ₁_ode : ∀ x : ℝ, Matrix.HasEntryDerivAt Φ₁
      (zsLaxX (zsDarbouxPotential lam1 (u t x) (q t x)) lam * Φ₁ x) x) :
    (Φ₁ L).trace = (Φ₀ L).trace := by
  have hD : zsDarbouxMatrix lam lam1 (q t L) = zsDarbouxMatrix lam lam1 (q t 0) := by
    simp_rw [zsDarbouxMatrix_eq_proj, hper]
  rw [darbouxFundamentalMatrix_eq hlam1 hq_ne hq hlam hΦ₀_init hΦ₀_ode hΦ₁_init hΦ₁_ode L, hD,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, zsDarbouxMatrix_inv_mul hlam (hq_ne t 0),
    Matrix.one_mul]

/-- Continuous extension of periodic monodromy trace preservation to all $\lambda \in \mathbb{C}$,
including the Darboux eigenvalues $\lambda = \pm\lambda_1$. -/
theorem trace_darbouxMonodromy_eq_of_continuous {u : ℝ → ℝ → ℂ} {lam1 : ℂ}
    {q : ℝ → ℝ → Fin 2 → ℂ} (hlam1 : starRingEnd ℂ lam1 = -lam1)
    (hq_ne : ∀ t x : ℝ, q t x ≠ 0) (hq : IsShiftedZSLaxEigenfunction u lam1 q)
    {Φ₀ Φ₁ : ℂ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} {t L : ℝ}
    (hper : zsDarbouxProj (q t L) = zsDarbouxProj (q t 0))
    (hΦ₀_init : ∀ lam : ℂ, Φ₀ lam 0 = 1)
    (hΦ₀_ode : ∀ (lam : ℂ) (x : ℝ),
      Matrix.HasEntryDerivAt (Φ₀ lam) (zsLaxX (u t x) lam * Φ₀ lam x) x)
    (hΦ₁_init : ∀ lam : ℂ, Φ₁ lam 0 = 1)
    (hΦ₁_ode : ∀ (lam : ℂ) (x : ℝ),
      Matrix.HasEntryDerivAt (Φ₁ lam)
        (zsLaxX (zsDarbouxPotential lam1 (u t x) (q t x)) lam * Φ₁ lam x) x)
    (hc₀ : Continuous fun lam : ℂ ↦ (Φ₀ lam L).trace)
    (hc₁ : Continuous fun lam : ℂ ↦ (Φ₁ lam L).trace) (lam : ℂ) :
    (Φ₁ lam L).trace = (Φ₀ lam L).trace := by
  have hdense : Dense {z : ℂ | z ^ 2 ≠ lam1 ^ 2} := Metric.dense_iff.mpr fun z r hr ↦ by
    by_cases h1 : (z + ((r / 4 : ℝ) : ℂ)) ^ 2 ≠ lam1 ^ 2
    · exact ⟨_, Metric.mem_ball.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]; linarith), h1⟩
    by_cases h2 : (z + ((r / 2 : ℝ) : ℂ)) ^ 2 ≠ lam1 ^ 2
    · exact ⟨_, Metric.mem_ball.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]; linarith), h2⟩
    by_cases h3 : (z + ((3 * r / 4 : ℝ) : ℂ)) ^ 2 ≠ lam1 ^ 2
    · exact ⟨_, Metric.mem_ball.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]; linarith), h3⟩
    exfalso
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (not_not.mp h1) with ha | ha <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (not_not.mp h2) with hb | hb <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (not_not.mp h3) with hc | hc <;>
      · have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        push_cast at ha hb hc
        first
        | exact hne (by linear_combination 4 * (hb - ha))
        | exact hne (by linear_combination 2 * (hc - ha))
        | exact hne (by linear_combination 4 * (hc - hb))
  exact congrFun (Continuous.ext_on hdense hc₁ hc₀ fun z hz ↦
    trace_darbouxMonodromy_eq hlam1 hq_ne hq hz hper (hΦ₀_init z)
      (hΦ₀_ode z) (hΦ₁_init z) (hΦ₁_ode z)) lam

/-! ### 3. Plane-wave seed eigenfunctions and Akhmediev breather construction -/

/-- Complex plane-wave phase $\theta(\lambda, \mu; t, x) = i\mu x + 2 i\mu\lambda t$. -/
def zsPlaneWavePhase (lam mu : ℂ) (t x : ℝ) : ℂ :=
  Complex.I * mu * x + 2 * Complex.I * mu * lam * t
/-- Definitional unfolding of `PDE.zsPlaneWavePhase`. -/
lemma zsPlaneWavePhase_def (lam mu : ℂ) (t x : ℝ) :
    zsPlaneWavePhase lam mu t x = Complex.I * mu * x + 2 * Complex.I * mu * lam * t := by rfl

/-- Forward plane-wave Zakharov–Shabat seed eigenfunction $\psi_0^+(\lambda, \mu; t, x)$ on
$u \equiv 1$. -/
def zsPlaneWaveSeedPlus (lam mu sMinus sPlus : ℂ) (t x : ℝ) : Fin 2 → ℂ :=
  ![sMinus * Complex.exp (zsPlaneWavePhase lam mu t x),
    sPlus * Complex.exp (zsPlaneWavePhase lam mu t x)]
/-- Definitional unfolding of `PDE.zsPlaneWaveSeedPlus`. -/
lemma zsPlaneWaveSeedPlus_def (lam mu sMinus sPlus : ℂ) (t x : ℝ) :
    zsPlaneWaveSeedPlus lam mu sMinus sPlus t x =
      ![sMinus * Complex.exp (zsPlaneWavePhase lam mu t x),
        sPlus * Complex.exp (zsPlaneWavePhase lam mu t x)] := by rfl
/-- Component `0` of `PDE.zsPlaneWaveSeedPlus`. -/
@[simp, grind =] lemma zsPlaneWaveSeedPlus_apply_zero (lam mu sMinus sPlus : ℂ) (t x : ℝ) :
    zsPlaneWaveSeedPlus lam mu sMinus sPlus t x 0 =
      sMinus * Complex.exp (zsPlaneWavePhase lam mu t x) := by rfl
/-- Component `1` of `PDE.zsPlaneWaveSeedPlus`. -/
@[simp, grind =] lemma zsPlaneWaveSeedPlus_apply_one (lam mu sMinus sPlus : ℂ) (t x : ℝ) :
    zsPlaneWaveSeedPlus lam mu sMinus sPlus t x 1 =
      sPlus * Complex.exp (zsPlaneWavePhase lam mu t x) := by rfl

/-- Backward plane-wave Zakharov–Shabat seed eigenfunction $\psi_0^-(\lambda, \mu; t, x)$ on
$u \equiv 1$. -/
def zsPlaneWaveSeedMinus (lam mu sMinus sPlus : ℂ) (t x : ℝ) : Fin 2 → ℂ :=
  ![sPlus * Complex.exp (-zsPlaneWavePhase lam mu t x),
    -sMinus * Complex.exp (-zsPlaneWavePhase lam mu t x)]
/-- Definitional unfolding of `PDE.zsPlaneWaveSeedMinus`. -/
lemma zsPlaneWaveSeedMinus_def (lam mu sMinus sPlus : ℂ) (t x : ℝ) :
    zsPlaneWaveSeedMinus lam mu sMinus sPlus t x =
      ![sPlus * Complex.exp (-zsPlaneWavePhase lam mu t x),
        -sMinus * Complex.exp (-zsPlaneWavePhase lam mu t x)] := by rfl
/-- Component `0` of `PDE.zsPlaneWaveSeedMinus`. -/
@[simp, grind =] lemma zsPlaneWaveSeedMinus_apply_zero (lam mu sMinus sPlus : ℂ) (t x : ℝ) :
    zsPlaneWaveSeedMinus lam mu sMinus sPlus t x 0 =
      sPlus * Complex.exp (-zsPlaneWavePhase lam mu t x) := by rfl
/-- Component `1` of `PDE.zsPlaneWaveSeedMinus`. -/
@[simp, grind =] lemma zsPlaneWaveSeedMinus_apply_one (lam mu sMinus sPlus : ℂ) (t x : ℝ) :
    zsPlaneWaveSeedMinus lam mu sMinus sPlus t x 1 =
      -sMinus * Complex.exp (-zsPlaneWavePhase lam mu t x) := by rfl

/-- Dispersion relation $\mu^2 = \lambda^2 + 1$ implied by the spectral square-root relations. -/
lemma sq_add_one_of_planeWaveRoots {lam mu sMinus sPlus : ℂ}
    (hsMinus : sMinus ^ 2 = mu - lam) (hsPlus : sPlus ^ 2 = mu + lam)
    (hprod : sMinus * sPlus = 1) : mu ^ 2 = lam ^ 2 + 1 := by
  calc mu ^ 2 = (mu - lam) * (mu + lam) + lam ^ 2 := by ring
    _ = (sMinus * sPlus) ^ 2 + lam ^ 2 := by rw [← hsMinus, ← hsPlus]; ring
    _ = lam ^ 2 + 1 := by rw [hprod]; ring

private lemma hasDerivAt_planeWaveExp (lam mu ε : ℂ) (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (ε * zsPlaneWavePhase lam mu t y))
      (ε * (Complex.I * mu) * Complex.exp (ε * zsPlaneWavePhase lam mu t x)) x ∧
    HasDerivAt (fun s : ℝ ↦ Complex.exp (ε * zsPlaneWavePhase lam mu s x))
      (ε * (2 * Complex.I * mu * lam) * Complex.exp (ε * zsPlaneWavePhase lam mu t x)) t := by
  have hx : HasDerivAt (fun y : ℝ ↦ ε * zsPlaneWavePhase lam mu t y) (ε * (Complex.I * mu)) x := by
    simpa [zsPlaneWavePhase_def] using
      ((((hasDerivAt_id x).ofReal_comp.const_mul (Complex.I * mu)).add_const
        (2 * Complex.I * mu * lam * t)).const_mul ε)
  have ht : HasDerivAt (fun s : ℝ ↦ ε * zsPlaneWavePhase lam mu s x)
      (ε * (2 * Complex.I * mu * lam)) t := by
    simpa [zsPlaneWavePhase_def] using
      ((((hasDerivAt_id t).ofReal_comp.const_mul (2 * Complex.I * mu * lam)).const_add
        (Complex.I * mu * x)).const_mul ε)
  exact ⟨((Complex.hasDerivAt_exp _).comp x hx).congr_deriv (mul_comm _ _),
    ((Complex.hasDerivAt_exp _).comp t ht).congr_deriv (mul_comm _ _)⟩

/-- The forward plane-wave spinor $\psi_0^+(\lambda, \mu)$ is a background-shifted
Zakharov–Shabat Lax eigenfunction for $u \equiv 1$ at spectral parameter $\lambda$. -/
theorem isShiftedZSLaxEigenfunction_planeWaveSeedPlus {lam mu sMinus sPlus : ℂ}
    (hsMinus : sMinus ^ 2 = mu - lam) (hsPlus : sPlus ^ 2 = mu + lam)
    (hprod : sMinus * sPlus = 1) :
    IsShiftedZSLaxEigenfunction (fun _ _ ↦ 1) lam
      (zsPlaneWaveSeedPlus lam mu sMinus sPlus) := by
  refine isShiftedZSLaxEigenfunction_iff.mpr fun t x ↦ Fin.forall_fin_two.mpr ?_
  obtain ⟨hexp_x, hexp_t⟩ := hasDerivAt_planeWaveExp lam mu 1 t x
  simp only [one_mul] at hexp_x hexp_t
  have hdx0 : Complex.I * mu * sMinus = -Complex.I * lam * sMinus + Complex.I * sPlus := by
    linear_combination -Complex.I * sMinus * hsPlus + Complex.I * sPlus * hprod
  have hdx1 : Complex.I * mu * sPlus = Complex.I * sMinus + Complex.I * lam * sPlus := by
    linear_combination -Complex.I * sPlus * hsMinus + Complex.I * sMinus * hprod
  have hdt0 : 2 * Complex.I * mu * lam * sMinus =
      -2 * Complex.I * lam ^ 2 * sMinus + 2 * Complex.I * lam * sPlus := by
    linear_combination -(2 * Complex.I * lam * sMinus) * hsPlus +
      (2 * Complex.I * lam * sPlus) * hprod
  have hdt1 : 2 * Complex.I * mu * lam * sPlus =
      2 * Complex.I * lam * sMinus + 2 * Complex.I * lam ^ 2 * sPlus := by
    linear_combination -(2 * Complex.I * lam * sPlus) * hsMinus +
      (2 * Complex.I * lam * sMinus) * hprod
  constructor
  · refine ⟨(hexp_x.const_mul sMinus).congr_deriv ?_, (hexp_t.const_mul sMinus).congr_deriv ?_⟩
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsLaxX_zero_zero, zsLaxX_zero_one,
        mul_one, zsPlaneWaveSeedPlus_apply_zero, zsPlaneWaveSeedPlus_apply_one]
      linear_combination Complex.exp (zsPlaneWavePhase lam mu t x) * hdx0
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsShiftedLaxT_zero_zero,
        zsShiftedLaxT_zero_one, deriv_const, sub_zero, norm_one, one_pow, sub_self, mul_zero,
        Complex.ofReal_zero, add_zero, mul_one, zsPlaneWaveSeedPlus_apply_zero,
        zsPlaneWaveSeedPlus_apply_one]
      linear_combination Complex.exp (zsPlaneWavePhase lam mu t x) * hdt0
  · refine ⟨(hexp_x.const_mul sPlus).congr_deriv ?_, (hexp_t.const_mul sPlus).congr_deriv ?_⟩
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsLaxX_one_zero, zsLaxX_one_one,
        map_one, mul_one, zsPlaneWaveSeedPlus_apply_zero, zsPlaneWaveSeedPlus_apply_one]
      linear_combination Complex.exp (zsPlaneWavePhase lam mu t x) * hdx1
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsShiftedLaxT_one_zero,
        zsShiftedLaxT_one_one, deriv_const, map_zero, add_zero, norm_one, one_pow, sub_self,
        mul_zero, Complex.ofReal_zero, sub_zero, map_one, mul_one, zsPlaneWaveSeedPlus_apply_zero,
        zsPlaneWaveSeedPlus_apply_one]
      linear_combination Complex.exp (zsPlaneWavePhase lam mu t x) * hdt1

/-- The backward plane-wave spinor $\psi_0^-(\lambda, \mu)$ is a background-shifted
Zakharov–Shabat Lax eigenfunction for $u \equiv 1$ at spectral parameter $\lambda$. -/
theorem isShiftedZSLaxEigenfunction_planeWaveSeedMinus {lam mu sMinus sPlus : ℂ}
    (hsMinus : sMinus ^ 2 = mu - lam) (hsPlus : sPlus ^ 2 = mu + lam)
    (hprod : sMinus * sPlus = 1) :
    IsShiftedZSLaxEigenfunction (fun _ _ ↦ 1) lam
      (zsPlaneWaveSeedMinus lam mu sMinus sPlus) := by
  refine isShiftedZSLaxEigenfunction_iff.mpr fun t x ↦ Fin.forall_fin_two.mpr ?_
  obtain ⟨hexp_x, hexp_t⟩ := hasDerivAt_planeWaveExp lam mu (-1) t x
  simp only [neg_one_mul] at hexp_x hexp_t
  have hdx0 : -(Complex.I * mu) * sPlus = -Complex.I * lam * sPlus + Complex.I * (-sMinus) := by
    linear_combination Complex.I * sPlus * hsMinus - Complex.I * sMinus * hprod
  have hdx1 : -(Complex.I * mu) * (-sMinus) = Complex.I * sPlus + Complex.I * lam * (-sMinus) := by
    linear_combination -Complex.I * sMinus * hsPlus + Complex.I * sPlus * hprod
  have hdt0 : -(2 * Complex.I * mu * lam) * sPlus =
      -2 * Complex.I * lam ^ 2 * sPlus + 2 * Complex.I * lam * (-sMinus) := by
    linear_combination (2 * Complex.I * lam * sPlus) * hsMinus -
      (2 * Complex.I * lam * sMinus) * hprod
  have hdt1 : -(2 * Complex.I * mu * lam) * (-sMinus) =
      2 * Complex.I * lam * sPlus + 2 * Complex.I * lam ^ 2 * (-sMinus) := by
    linear_combination -(2 * Complex.I * lam * sMinus) * hsPlus +
      (2 * Complex.I * lam * sPlus) * hprod
  constructor
  · refine ⟨(hexp_x.const_mul sPlus).congr_deriv ?_, (hexp_t.const_mul sPlus).congr_deriv ?_⟩
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsLaxX_zero_zero, zsLaxX_zero_one,
        mul_one, zsPlaneWaveSeedMinus_apply_zero, zsPlaneWaveSeedMinus_apply_one]
      linear_combination Complex.exp (-zsPlaneWavePhase lam mu t x) * hdx0
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsShiftedLaxT_zero_zero,
        zsShiftedLaxT_zero_one, deriv_const, sub_zero, norm_one, one_pow, sub_self, mul_zero,
        Complex.ofReal_zero, add_zero, mul_one, zsPlaneWaveSeedMinus_apply_zero,
        zsPlaneWaveSeedMinus_apply_one]
      linear_combination Complex.exp (-zsPlaneWavePhase lam mu t x) * hdt0
  · refine ⟨(hexp_x.const_mul (-sMinus)).congr_deriv ?_,
      (hexp_t.const_mul (-sMinus)).congr_deriv ?_⟩
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsLaxX_one_zero, zsLaxX_one_one,
        map_one, mul_one, zsPlaneWaveSeedMinus_apply_zero, zsPlaneWaveSeedMinus_apply_one]
      linear_combination Complex.exp (-zsPlaneWavePhase lam mu t x) * hdx1
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsShiftedLaxT_one_zero,
        zsShiftedLaxT_one_one, deriv_const, map_zero, add_zero, norm_one, one_pow, sub_self,
        mul_zero, Complex.ofReal_zero, sub_zero, map_one, mul_one, zsPlaneWaveSeedMinus_apply_zero,
        zsPlaneWaveSeedMinus_apply_one]
      linear_combination Complex.exp (-zsPlaneWavePhase lam mu t x) * hdt1

/-- Akhmediev Darboux seed spinor $q_\phi = \psi_0^+(\lambda_1, \mu_1) +
\psi_0^-(\lambda_1, \mu_1)$ with $\lambda_1 = i\sin\phi$, $\mu_1 = \cos\phi$, and
$s_\pm = e^{\pm i\phi/2}$. -/
def akhmedievDarbouxSeed (φ t x : ℝ) : Fin 2 → ℂ :=
  zsPlaneWaveSeedPlus (Complex.I * Real.sin φ) (Real.cos φ)
    (Complex.exp (-Complex.I * φ / 2)) (Complex.exp (Complex.I * φ / 2)) t x +
  zsPlaneWaveSeedMinus (Complex.I * Real.sin φ) (Real.cos φ)
    (Complex.exp (-Complex.I * φ / 2)) (Complex.exp (Complex.I * φ / 2)) t x
/-- Definitional unfolding of `PDE.akhmedievDarbouxSeed`. -/
lemma akhmedievDarbouxSeed_def (φ t x : ℝ) : akhmedievDarbouxSeed φ t x =
    zsPlaneWaveSeedPlus (Complex.I * Real.sin φ) (Real.cos φ)
      (Complex.exp (-Complex.I * φ / 2)) (Complex.exp (Complex.I * φ / 2)) t x +
    zsPlaneWaveSeedMinus (Complex.I * Real.sin φ) (Real.cos φ)
      (Complex.exp (-Complex.I * φ / 2)) (Complex.exp (Complex.I * φ / 2)) t x := by rfl

/-- `PDE.akhmedievDarbouxSeed` is a background-shifted Zakharov–Shabat Lax eigenfunction for
$u \equiv 1$ at $\lambda_1 = i \sin\phi$. -/
theorem isShiftedZSLaxEigenfunction_akhmedievDarbouxSeed (φ : ℝ) :
    IsShiftedZSLaxEigenfunction (fun _ _ ↦ 1) (Complex.I * Real.sin φ)
      (akhmedievDarbouxSeed φ) := by
  have hsM : Complex.exp (-Complex.I * φ / 2) ^ 2 = Real.cos φ - Complex.I * Real.sin φ := by
    rw [← Complex.exp_natCast_mul, show (2 : ℕ) * (-Complex.I * φ / 2) =
        ((-φ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    simp only [Complex.ofReal_neg]; ring
  have hsP : Complex.exp (Complex.I * φ / 2) ^ 2 = Real.cos φ + Complex.I * Real.sin φ := by
    rw [← Complex.exp_natCast_mul, show (2 : ℕ) * (Complex.I * φ / 2) = (φ : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I]
    ring
  have hprod : Complex.exp (-Complex.I * φ / 2) * Complex.exp (Complex.I * φ / 2) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero; ring
  exact (isShiftedZSLaxEigenfunction_planeWaveSeedPlus hsM hsP hprod).add
    (isShiftedZSLaxEigenfunction_planeWaveSeedMinus hsM hsP hprod)

private lemma akhmedievDarbouxSeed_phase (φ t x : ℝ) :
    zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x =
      Complex.I * ((akhmedievWavenumber φ * x / 2 : ℝ) : ℂ) -
        ((akhmedievGrowth φ * t / 2 : ℝ) : ℂ) := by
  rw [zsPlaneWavePhase_def, akhmedievWavenumber_def, akhmedievGrowth_eq_four_sin_cos]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma akhmedievDarbouxSeed_entries (φ t x : ℝ) :
    let τ := akhmedievGrowth φ * t / 2
    let ξ := akhmedievWavenumber φ * x / 2
    akhmedievDarbouxSeed φ t x 0 =
      ((2 * Real.cosh τ * Real.cos (ξ - φ / 2) : ℝ) : ℂ) -
        Complex.I * ((2 * Real.sinh τ * Real.sin (ξ - φ / 2) : ℝ) : ℂ) ∧
    akhmedievDarbouxSeed φ t x 1 =
      ((-2 * Real.sinh τ * Real.cos (ξ + φ / 2) : ℝ) : ℂ) +
        Complex.I * ((2 * Real.cosh τ * Real.sin (ξ + φ / 2) : ℝ) : ℂ) := by
  intro τ ξ
  have hcexp_sum : ∀ r a : ℝ, Complex.exp (-(r : ℂ) + (a : ℂ) * Complex.I) =
      (Real.exp (-r) : ℂ) * ((Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I) := fun r a ↦ by
    rw [Complex.exp_add, ← Complex.ofReal_neg, Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  have hcexp_sum' : ∀ r a : ℝ, Complex.exp ((r : ℂ) + (-(a : ℂ)) * Complex.I) =
      (Real.exp r : ℂ) * ((Real.cos a : ℂ) - (Real.sin a : ℂ) * Complex.I) := fun r a ↦ by
    rw [Complex.exp_add, Complex.ofReal_exp, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg]; simp only [Complex.ofReal_neg]; ring
  have hch : Real.exp (-τ) + Real.exp τ = 2 * Real.cosh τ := by rw [Real.cosh_eq]; ring
  have hsh : Real.exp (-τ) - Real.exp τ = -2 * Real.sinh τ := by rw [Real.sinh_eq]; ring
  constructor
  · simp only [akhmedievDarbouxSeed_def, Pi.add_apply, zsPlaneWaveSeedPlus_apply_zero,
      zsPlaneWaveSeedMinus_apply_zero, akhmedievDarbouxSeed_phase, ← Complex.exp_add]
    rw [show -Complex.I * ↑φ / 2 + (Complex.I * ↑(akhmedievWavenumber φ * x / 2) -
          ↑(akhmedievGrowth φ * t / 2)) = -(τ : ℂ) + ((ξ - φ / 2 : ℝ) : ℂ) * Complex.I by
        dsimp only [τ, ξ]; push_cast; ring,
      show Complex.I * ↑φ / 2 + -(Complex.I * ↑(akhmedievWavenumber φ * x / 2) -
          ↑(akhmedievGrowth φ * t / 2)) = (τ : ℂ) + (-((ξ - φ / 2 : ℝ) : ℂ)) * Complex.I by
        dsimp only [τ, ξ]; push_cast; ring, hcexp_sum, hcexp_sum']
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
        Complex.mul_im] <;>
      [linear_combination Real.cos (ξ - φ / 2) * hch;
       linear_combination Real.sin (ξ - φ / 2) * hsh]
  · simp only [akhmedievDarbouxSeed_def, Pi.add_apply, zsPlaneWaveSeedPlus_apply_one,
      zsPlaneWaveSeedMinus_apply_one, akhmedievDarbouxSeed_phase]
    rw [neg_mul, ← Complex.exp_add, ← Complex.exp_add]
    rw [show Complex.I * ↑φ / 2 + (Complex.I * ↑(akhmedievWavenumber φ * x / 2) -
          ↑(akhmedievGrowth φ * t / 2)) = -(τ : ℂ) + ((ξ + φ / 2 : ℝ) : ℂ) * Complex.I by
        dsimp only [τ, ξ]; push_cast; ring,
      show -Complex.I * ↑φ / 2 + -(Complex.I * ↑(akhmedievWavenumber φ * x / 2) -
          ↑(akhmedievGrowth φ * t / 2)) = (τ : ℂ) + (-((ξ + φ / 2 : ℝ) : ℂ)) * Complex.I by
        dsimp only [τ, ξ]; push_cast; ring, hcexp_sum, hcexp_sum']
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
        Complex.mul_im, Complex.neg_im] <;>
      [linear_combination Real.cos (ξ + φ / 2) * hsh;
       linear_combination Real.sin (ξ + φ / 2) * hch]

/-- Anti-periodicity $q_\phi(t, x + \pi / \cos\phi) = -q_\phi(t, x)$ and spatial periodicity
of $P(q_\phi(t, x))$ whenever $\cos\phi \neq 0$. -/
theorem akhmedievDarbouxSeed_add_period {φ : ℝ} (hcos : Real.cos φ ≠ 0) (t x : ℝ) :
    akhmedievDarbouxSeed φ t (x + Real.pi / Real.cos φ) = -akhmedievDarbouxSeed φ t x ∧
      zsDarbouxProj (akhmedievDarbouxSeed φ t (x + Real.pi / Real.cos φ)) =
        zsDarbouxProj (akhmedievDarbouxSeed φ t x) := by
  have harg : zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t
      (x + Real.pi / Real.cos φ) =
      zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x + Real.pi * Complex.I := by
    rw [zsPlaneWavePhase_def, zsPlaneWavePhase_def]
    have hcos_c : Complex.cos (φ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hcos
    push_cast; field_simp [hcos_c]; ring
  have hexp1 : Complex.exp (zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t
      (x + Real.pi / Real.cos φ)) =
      -Complex.exp (zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x) := by
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hexp2 : Complex.exp (-zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t
      (x + Real.pi / Real.cos φ)) =
      -Complex.exp (-zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x) := by
    rw [harg, neg_add, Complex.exp_add]
    nth_rw 2 [Complex.exp_neg]
    rw [Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
  have hneg : akhmedievDarbouxSeed φ t (x + Real.pi / Real.cos φ) =
      -akhmedievDarbouxSeed φ t x := by
    ext i; fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, akhmedievDarbouxSeed_def, Pi.add_apply,
        zsPlaneWaveSeedPlus_apply_zero, zsPlaneWaveSeedPlus_apply_one,
        zsPlaneWaveSeedMinus_apply_zero, zsPlaneWaveSeedMinus_apply_one, hexp1, hexp2,
        Pi.neg_apply] <;>
      ring
  exact ⟨hneg, by rw [hneg, zsDarbouxProj_neg]⟩

/-- Closed-form spinor norm-squared identity
$|q_\phi(t, x)|^2 = 4(\cosh(\sigma(\phi) t) + \sin\phi \sin(k(\phi) x))$. -/
theorem zsSpinorNormSq_akhmedievDarbouxSeed (φ t x : ℝ) :
    zsSpinorNormSq (akhmedievDarbouxSeed φ t x) =
      4 * (Real.cosh (akhmedievGrowth φ * t) +
        Real.sin φ * Real.sin (akhmedievWavenumber φ * x)) := by
  obtain ⟨h0, h1⟩ := akhmedievDarbouxSeed_entries φ t x
  let τ := akhmedievGrowth φ * t / 2
  let ξ := akhmedievWavenumber φ * x / 2
  have hn0 : ‖akhmedievDarbouxSeed φ t x 0‖ ^ 2 =
      (2 * Real.cosh τ * Real.cos (ξ - φ / 2)) ^ 2 +
        (2 * Real.sinh τ * Real.sin (ξ - φ / 2)) ^ 2 := by
    rw [h0, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hn1 : ‖akhmedievDarbouxSeed φ t x 1‖ ^ 2 =
      (2 * Real.sinh τ * Real.cos (ξ + φ / 2)) ^ 2 +
        (2 * Real.cosh τ * Real.sin (ξ + φ / 2)) ^ 2 := by
    rw [h1, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hch2 : Real.cosh (akhmedievGrowth φ * t) = 2 * Real.sinh τ ^ 2 + 1 := by
    rw [show akhmedievGrowth φ * t = 2 * τ by dsimp [τ]; ring, Real.cosh_two_mul]
    linear_combination Real.cosh_sq_sub_sinh_sq τ
  have hcos_sub : Real.cos (ξ - φ / 2) ^ 2 - Real.cos (ξ + φ / 2) ^ 2 =
      Real.sin φ * Real.sin (akhmedievWavenumber φ * x) := by
    have hsin1 : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    have hsin2 : Real.sin (akhmedievWavenumber φ * x) = 2 * Real.sin ξ * Real.cos ξ := by
      rw [← Real.sin_two_mul]; congr 1; dsimp [ξ]; ring
    rw [Real.cos_sub, Real.cos_add, hsin1, hsin2]
    ring
  have hch_sq : Real.cosh τ ^ 2 = Real.sinh τ ^ 2 + 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq τ
  have hsin_m : Real.sin (ξ - φ / 2) ^ 2 = 1 - Real.cos (ξ - φ / 2) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq (ξ - φ / 2)
  have hsin_p : Real.sin (ξ + φ / 2) ^ 2 = 1 - Real.cos (ξ + φ / 2) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq (ξ + φ / 2)
  rw [zsSpinorNormSq_def, hn0, hn1, hch2, ← hcos_sub]
  simp only [mul_pow, hch_sq, hsin_m, hsin_p]
  ring

/-- Strict positivity $|q_\phi(t, x)|^2 > 0$ for $0 < \phi < \pi / 2$. -/
theorem zsSpinorNormSq_akhmedievDarbouxSeed_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (t x : ℝ) : 0 < zsSpinorNormSq (akhmedievDarbouxSeed φ t x) := by
  rw [zsSpinorNormSq_akhmedievDarbouxSeed]
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith)
  have hsin_lt : Real.sin φ < 1 := by
    have hc : 0 < Real.cos φ ^ 2 := sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩)
    nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_le_one φ]
  have h1 : -Real.sin φ ≤ Real.sin φ * Real.sin (akhmedievWavenumber φ * x) := by
    nlinarith [Real.neg_one_le_sin (akhmedievWavenumber φ * x)]
  linarith [Real.one_le_cosh (akhmedievGrowth φ * t)]

/-- Closed-form Darboux-dressed potential $\mathcal{D}_{\lambda_1}(1, q_\phi(t, x))$ for
$0 < \phi < \pi / 2$. -/
theorem zsDarbouxPotential_akhmedievDarbouxSeed {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (t x : ℝ) :
    zsDarbouxPotential (Complex.I * Real.sin φ) 1 (akhmedievDarbouxSeed φ t x) =
      (((Real.cos (2 * φ) * Real.cosh (akhmedievGrowth φ * t) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (2 * φ) * Real.sinh (akhmedievGrowth φ * t) : ℝ) : ℂ) -
        ((Real.sin φ * Real.sin (akhmedievWavenumber φ * x) : ℝ) : ℂ)) /
        ((Real.cosh (akhmedievGrowth φ * t) +
          Real.sin φ * Real.sin (akhmedievWavenumber φ * x) : ℝ) : ℂ) := by
  obtain ⟨h0, h1⟩ := akhmedievDarbouxSeed_entries φ t x
  let τ := akhmedievGrowth φ * t / 2
  let ξ := akhmedievWavenumber φ * x / 2
  have hch_hyp : Real.cosh (akhmedievGrowth φ * t) = 2 * Real.cosh τ ^ 2 - 1 := by
    rw [show akhmedievGrowth φ * t = 2 * τ by dsimp [τ]; ring, Real.cosh_two_mul]
    linear_combination -(Real.cosh_sq_sub_sinh_sq τ)
  have hsh_hyp : Real.sinh (akhmedievGrowth φ * t) = 2 * Real.sinh τ * Real.cosh τ := by
    rw [show akhmedievGrowth φ * t = 2 * τ by dsimp [τ]; ring, Real.sinh_two_mul]
  have hcos_2 : Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 := by
    rw [Real.cos_two_mul']; linear_combination Real.sin_sq_add_cos_sq φ
  have hprod_re :
      -4 * Real.cosh τ * Real.sinh τ *
        (Real.cos (ξ - φ / 2) * Real.cos (ξ + φ / 2) +
          Real.sin (ξ - φ / 2) * Real.sin (ξ + φ / 2)) =
        -2 * Real.cos φ * Real.sinh (akhmedievGrowth φ * t) := by
    have hcos_id : Real.cos (ξ - φ / 2) * Real.cos (ξ + φ / 2) +
        Real.sin (ξ - φ / 2) * Real.sin (ξ + φ / 2) = Real.cos φ := by
      rw [← Real.cos_sub, show (ξ - φ / 2) - (ξ + φ / 2) = -φ by ring, Real.cos_neg]
    rw [hcos_id, hsh_hyp]; ring
  have hprod_im :
      4 * Real.sinh τ ^ 2 * Real.sin (ξ - φ / 2) * Real.cos (ξ + φ / 2) -
        4 * Real.cosh τ ^ 2 * Real.cos (ξ - φ / 2) * Real.sin (ξ + φ / 2) =
        -2 * Real.sin φ * Real.cosh (akhmedievGrowth φ * t) -
          2 * Real.sin (akhmedievWavenumber φ * x) := by
    have hsin1 : Real.cos (ξ - φ / 2) * Real.sin (ξ + φ / 2) -
        Real.sin (ξ - φ / 2) * Real.cos (ξ + φ / 2) = Real.sin φ := by
      rw [show Real.cos (ξ - φ / 2) * Real.sin (ξ + φ / 2) -
          Real.sin (ξ - φ / 2) * Real.cos (ξ + φ / 2) =
        Real.sin (ξ + φ / 2) * Real.cos (ξ - φ / 2) -
          Real.cos (ξ + φ / 2) * Real.sin (ξ - φ / 2) by ring, ← Real.sin_sub]
      congr 1; ring
    have hsin2 : 2 * Real.sin (ξ - φ / 2) * Real.cos (ξ + φ / 2) =
        Real.sin (akhmedievWavenumber φ * x) - Real.sin φ := by
      have ha : Real.sin (akhmedievWavenumber φ * x) =
          Real.sin (ξ - φ / 2) * Real.cos (ξ + φ / 2) +
          Real.cos (ξ - φ / 2) * Real.sin (ξ + φ / 2) := by
        rw [show akhmedievWavenumber φ * x = (ξ - φ / 2) + (ξ + φ / 2) by dsimp [ξ]; ring,
          Real.sin_add]
      have hb : Real.sin φ =
          Real.sin (ξ + φ / 2) * Real.cos (ξ - φ / 2) -
          Real.cos (ξ + φ / 2) * Real.sin (ξ - φ / 2) := by
        rw [congrArg Real.sin (show φ = (ξ + φ / 2) - (ξ - φ / 2) by ring), Real.sin_sub]
      linear_combination -ha + hb
    rw [hch_hyp]; linear_combination -(4 * Real.cosh τ ^ 2) * hsin1 -
      4 * (Real.cosh_sq_sub_sinh_sq τ) * (Real.sin (ξ - φ / 2) * Real.cos (ξ + φ / 2)) - 2 * hsin2
  have hq01 : akhmedievDarbouxSeed φ t x 0 * starRingEnd ℂ (akhmedievDarbouxSeed φ t x 1) =
      ((-2 * Real.cos φ * Real.sinh (akhmedievGrowth φ * t) : ℝ) : ℂ) +
        Complex.I * ((-2 * Real.sin φ * Real.cosh (akhmedievGrowth φ * t) -
          2 * Real.sin (akhmedievWavenumber φ * x) : ℝ) : ℂ) := by
    rw [h0, h1, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
        Complex.mul_im, Complex.neg_im] <;>
      [linear_combination hprod_re; linear_combination hprod_im]
  have hd_pos : 0 < Real.cosh (akhmedievGrowth φ * t) +
      Real.sin φ * Real.sin (akhmedievWavenumber φ * x) := by
    have hns := zsSpinorNormSq_akhmedievDarbouxSeed_pos hφ₀ hφ₁ t x
    rw [zsSpinorNormSq_akhmedievDarbouxSeed] at hns; linarith
  have hd_ne : Complex.cosh ((akhmedievGrowth φ : ℂ) * t) +
      Complex.sin (φ : ℂ) * Complex.sin ((akhmedievWavenumber φ : ℂ) * x) ≠ 0 := by
    exact_mod_cast hd_pos.ne'
  have hd_ne' : Complex.sin (φ : ℂ) * Complex.sin ((akhmedievWavenumber φ : ℂ) * x) +
      Complex.cosh ((akhmedievGrowth φ : ℂ) * t) ≠ 0 := by
    rw [add_comm]; exact hd_ne
  rw [zsDarbouxPotential_def, zsSpinorNormSq_akhmedievDarbouxSeed, mul_assoc (4 * _), hq01,
    hcos_2, Real.sin_two_mul]
  push_cast
  field_simp [hd_ne, hd_ne']
  ring_nf; simp only [Complex.I_sq]; ring

/-- Quarter-period spatial shift identity identifying $\mathcal{D}_{\lambda_1}(1,
q_\phi(t, x - \pi / (2 k(\phi))))$ with `PDE.akhmedievShiftedBreather φ 0 0 t x`. -/
theorem zsDarbouxPotential_akhmedievDarbouxSeed_shift {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    zsDarbouxPotential (Complex.I * Real.sin φ) 1
        (akhmedievDarbouxSeed φ t (x - Real.pi / (2 * akhmedievWavenumber φ))) =
      akhmedievShiftedBreather φ 0 0 t x := by
  have hk : akhmedievWavenumber φ ≠ 0 := (akhmedievWavenumber_pos hφ₀ hφ₁).ne'
  have harg : akhmedievWavenumber φ * (x - Real.pi / (2 * akhmedievWavenumber φ)) =
      akhmedievWavenumber φ * x - Real.pi / 2 := by field_simp [hk]
  rw [zsDarbouxPotential_akhmedievDarbouxSeed hφ₀ hφ₁, harg, Real.sin_sub_pi_div_two]
  simp only [akhmedievShiftedBreather_def, akhmedievShiftedNumer_def, akhmedievDenom_def,
    sub_zero]; congr 1 <;> push_cast <;> ring

/-- **Darboux generation of the Akhmediev breather**: applying the one-fold Zakharov–Shabat
Darboux transformation to the unit background $u_{\mathrm{st}} \equiv 1$ via $q_\phi$ at
$\lambda_1 = i\sin\phi$, shifting by $-\pi / (2 k(\phi))$, and applying $\mathcal{G}_2$ yields
$u_{\mathrm{AB}}(\phi, 0, 0)$ identically on $\mathbb{R}^2$. -/
theorem nlsPhaseGauge_zsDarbouxPotential_akhmedievDarbouxSeed {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) :
    nlsPhaseGauge 2 (fun t x ↦ zsDarbouxPotential (Complex.I * Real.sin φ) 1
        (akhmedievDarbouxSeed φ t (x - Real.pi / (2 * akhmedievWavenumber φ)))) =
      akhmedievBreather φ 0 0 := by
  ext t x
  rw [nlsPhaseGauge_apply, zsDarbouxPotential_akhmedievDarbouxSeed_shift hφ₀ hφ₁,
    akhmedievBreather_def]
  congr 1; congr 1; push_cast; ring

end PDE

end
