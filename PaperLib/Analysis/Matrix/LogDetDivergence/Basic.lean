module

public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Analysis.Matrix.LogDetDivergence.HermitianTrace

import PaperLib.Analysis.Matrix.CongruenceDiag
import PaperLib.Analysis.Matrix.LogDet
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# The Bregman Log-Determinant Matrix Divergence (Stein's Loss)

For finite-dimensional positive-definite matrices over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops the scalar Itakura–Saito kernel `PaperLib.Matrix.logDetScalar` and the Bregman
log-determinant matrix divergence (Stein's loss) `PaperLib.Matrix.logDetDiv`:
1. The scalar log-determinant kernel `logDetScalar t = t - Real.log t - 1`, its nonnegativity,
   and its strict positivity away from `1`.
2. Realness and positivity of `det` and `tr(X * Y⁻¹)` for positive-definite `X, Y`, the split
   log-determinant identity, the Hilbert–Schmidt inner-product Bregman generator identity over
   arbitrary `[RCLike 𝕜]`, exact identification with `bregmanDivergence (fun M ↦ -Real.log M.det)`
   over `ℝ`, congruence/unitary invariance, inversion duality, and symmetrization identities.
3. Identity-anchor eigenvalue expansion, nonnegativity and definiteness (`logDetDiv X Y = 0 ↔
   X = Y`), the unitary-overlap spectral expansion, the simultaneous-diagonalization and diagonal
   formulas, the spectral lower bound via the Bushell–Trustrum inequality, and strict convexity in
   the first argument on the real positive-definite cone.

## Main declarations

- **Scalar kernel & matrix divergence (`LogDetDivDefs`)**: `PaperLib.Matrix.logDetScalar`,
  `PaperLib.Matrix.logDetScalar_def`, `PaperLib.Matrix.logDetScalar_one`,
  `PaperLib.Matrix.logDetScalar_nonneg`, `PaperLib.Matrix.logDetScalar_eq_zero_iff`,
  `PaperLib.Matrix.logDetScalar_pos_of_ne_one`, `PaperLib.Matrix.logDetDiv`,
  `PaperLib.Matrix.logDetDiv_def`, `PaperLib.Matrix.logDetDiv_real`.
- **Realness, Bregman generator & algebraic symmetries (`LogDetDivAlgebra`)**:
  `PaperLib.Matrix.PosDef.re_det_pos`, `PaperLib.Matrix.PosDef.trace_mul_inv_eq_ofReal_re`,
  `PaperLib.Matrix.PosDef.det_mul_inv_eq_ofReal_re`,
  `PaperLib.Matrix.PosDef.re_det_mul_inv_eq_div`, `PaperLib.Matrix.PosDef.re_det_mul_inv_pos`,
  `PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det`,
  `PaperLib.Matrix.PosDef.logDetDiv_eq_bregman_inner`,
  `PaperLib.Matrix.PosDef.logDetDiv_eq_bregmanDivergence_real`,
  `PaperLib.Matrix.PosDef.logDetDiv_self`, `PaperLib.Matrix.PosDef.logDetDiv_congr`,
  `PaperLib.Matrix.PosDef.logDetDiv_conj_unitary`, `PaperLib.Matrix.PosDef.logDetDiv_inv`,
  `PaperLib.Matrix.PosDef.logDetDiv_add_swap`,
  `PaperLib.Matrix.PosDef.logDetDiv_eq_trace_sub_swap`.
- **Definiteness, spectral theory & strict convexity (`LogDetDivSpectral`)**:
  `PaperLib.Matrix.PosDef.logDetDiv_one_right`, `PaperLib.Matrix.PosDef.logDetDiv_nonneg`,
  `PaperLib.Matrix.PosDef.logDetDiv_eq_zero_iff`, `PaperLib.Matrix.PosDef.logDetDiv_pos_of_ne`,
  `PaperLib.Matrix.logDetDiv_spectral_overlap`, `PaperLib.Matrix.logDetDiv_same_unitary`,
  `PaperLib.Matrix.logDetDiv_diagonal`,
  `PaperLib.Matrix.PosDef.sum_logDetScalar_eigenvalues₀_div_le_logDetDiv`,
  `PaperLib.Matrix.strictConvexOn_logDetDiv_left_real`.

## References

- R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2009.
  DOI: 10.1515/9781400827787.
- D. K. Dey and C. Srinivasan, *Estimation of a Covariance Matrix under Stein's Loss*,
  The Annals of Statistics 13 (1985), 1581–1591. DOI: 10.1214/aos/1176349756.
- I. S. Dhillon and J. A. Tropp, *Matrix Nearness Problems with Bregman Divergences*,
  SIAM Journal on Matrix Analysis and Applications 29 (2007), 1120–1146.
  DOI: 10.1137/060649021.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
  DOI: 10.1017/cbo9781139020411.
- A. Ruhe, *Perturbation bounds for means of eigenvalues and invariant subspaces*,
  BIT Numerical Mathematics 10 (1970), 343–354. DOI: 10.1007/bf01934203.
* Andreas A. Bock, Martin S. Andersen, *A New Matrix Truncation Method for Improving Approximate
  Factorisation Preconditioners*, arXiv:2312.06417 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder Matrix
open _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Scalar Itakura–Saito Kernel and Matrix Log-Determinant Divergence -/

section LogDetDivDefs

/-- The scalar **Itakura–Saito (log-determinant) kernel** `g(t) = t - log t - 1`. -/
@[expose] noncomputable def logDetScalar (t : ℝ) : ℝ :=
  t - Real.log t - 1

theorem logDetScalar_def (t : ℝ) : logDetScalar t = t - Real.log t - 1 := rfl

@[simp, grind =]
theorem logDetScalar_one : logDetScalar 1 = 0 := by
  simp [logDetScalar]

/-- For `0 < t`, the scalar log-determinant kernel `logDetScalar t = t - log t - 1` is
nonnegative. -/
theorem logDetScalar_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ logDetScalar t := by
  linarith [Real.log_le_sub_one_of_pos ht, logDetScalar_def t]

/-- For `0 < t` and `t ≠ 1`, `logDetScalar t` is strictly positive. -/
theorem logDetScalar_pos_of_ne_one {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) : 0 < logDetScalar t := by
  linarith [Real.log_lt_sub_one_of_pos ht hne, logDetScalar_def t]

/-- For `0 < t`, `logDetScalar t = 0` holds if and only if `t = 1`. -/
theorem logDetScalar_eq_zero_iff {t : ℝ} (ht : 0 < t) : logDetScalar t = 0 ↔ t = 1 :=
  ⟨fun h0 ↦ by by_contra hne; exact (logDetScalar_pos_of_ne_one ht hne).ne' h0,
   by rintro rfl; exact logDetScalar_one⟩

/-- The **Bregman log-determinant matrix divergence** (Stein's loss)
`D_LD(X, Y) = Re tr(X * Y⁻¹) - log(Re det(X * Y⁻¹)) - card n` on square matrices over `𝕜`. -/
@[expose] noncomputable def logDetDiv {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (X Y : _root_.Matrix n n 𝕜) : ℝ :=
  RCLike.re (X * Y⁻¹).trace - Real.log (RCLike.re (X * Y⁻¹).det) - Fintype.card n

theorem logDetDiv_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (X Y : _root_.Matrix n n 𝕜) :
    logDetDiv X Y =
      RCLike.re (X * Y⁻¹).trace - Real.log (RCLike.re (X * Y⁻¹).det) - Fintype.card n :=
  rfl

/-- Over `ℝ`, `logDetDiv X Y` simplifies directly to `(X * Y⁻¹).trace - log (X * Y⁻¹).det - |n|`. -/
theorem logDetDiv_real {n : Type*} [Fintype n] [DecidableEq n] (X Y : _root_.Matrix n n ℝ) :
    logDetDiv X Y = (X * Y⁻¹).trace - Real.log (X * Y⁻¹).det - Fintype.card n := by
  simp [logDetDiv]

end LogDetDivDefs

/-! ### 2. Realness, Bregman Generator Identification, and Algebraic Symmetries -/

section LogDetDivAlgebra

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The real part of the determinant of a positive-definite matrix is strictly positive. -/
theorem PosDef.re_det_pos {X : _root_.Matrix n n 𝕜} (hX : X.PosDef) : 0 < RCLike.re X.det := by
  rw [hX.isHermitian.re_det_eq_prod_eigenvalues]
  exact Finset.prod_pos fun i _ ↦ hX.eigenvalues_pos i

/-- For positive-definite `X, Y`, the trace `(X * Y⁻¹).trace` is real. -/
theorem PosDef.trace_mul_inv_eq_ofReal_re {X Y : _root_.Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    (X * Y⁻¹).trace = ((RCLike.re (X * Y⁻¹).trace : ℝ) : 𝕜) :=
  IsHermitian.trace_mul_eq_ofReal_re hX.isHermitian hY.inv.isHermitian

/-- For positive-definite `X, Y`, `Re (X * Y⁻¹).det` equals `Re(det X) / Re(det Y)`. -/
theorem PosDef.re_det_mul_inv_eq_div {X Y : _root_.Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    RCLike.re (X * Y⁻¹).det = RCLike.re X.det / RCLike.re Y.det := by
  have hYne : RCLike.re Y.det ≠ 0 := (PosDef.re_det_pos hY).ne'
  have hdetY_unit : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY.isUnit
  have hdetYinv : Y⁻¹.det = ((RCLike.re Y.det)⁻¹ : 𝕜) := by
    apply mul_right_cancel₀ hdetY_unit.ne_zero
    rw [Y.det_nonsing_inv_mul_det hdetY_unit]
    nth_rw 2 [← hY.isHermitian.ofReal_re_det]
    rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, inv_mul_cancel₀ hYne, RCLike.ofReal_one]
  have hprod : (X * Y⁻¹).det = ((RCLike.re X.det / RCLike.re Y.det : ℝ) : 𝕜) := by
    rw [det_mul, hdetYinv]
    nth_rw 1 [← hX.isHermitian.ofReal_re_det]
    rw [div_eq_mul_inv, RCLike.ofReal_mul, RCLike.ofReal_inv]
  rw [hprod, RCLike.ofReal_re]

/-- For positive-definite `X, Y`, `(X * Y⁻¹).det` is real. -/
theorem PosDef.det_mul_inv_eq_ofReal_re {X Y : _root_.Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    (X * Y⁻¹).det = ((RCLike.re (X * Y⁻¹).det : ℝ) : 𝕜) := by
  have hprod : (X * Y⁻¹).det = ((RCLike.re X.det * RCLike.re Y⁻¹.det : ℝ) : 𝕜) := by
    rw [det_mul, RCLike.ofReal_mul, hX.isHermitian.ofReal_re_det,
      hY.inv.isHermitian.ofReal_re_det]
  rw [hprod, RCLike.ofReal_re]

/-- For positive-definite `X, Y`, `Re (X * Y⁻¹).det` is strictly positive. -/
theorem PosDef.re_det_mul_inv_pos {X Y : _root_.Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef) :
    0 < RCLike.re (X * Y⁻¹).det := by
  rw [PosDef.re_det_mul_inv_eq_div hX hY]
  exact div_pos (PosDef.re_det_pos hX) (PosDef.re_det_pos hY)

/-- **Split log-determinant formula**: for positive-definite `X, Y`,
`logDetDiv X Y = Re tr(X * Y⁻¹) - (log(Re det X) - log(Re det Y)) - |n|`. -/
theorem PosDef.logDetDiv_eq_sub_log_det {X Y : _root_.Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    logDetDiv X Y =
      RCLike.re (X * Y⁻¹).trace -
        (Real.log (RCLike.re X.det) - Real.log (RCLike.re Y.det)) - Fintype.card n := by
  rw [logDetDiv_def, PosDef.re_det_mul_inv_eq_div hX hY,
    Real.log_div (PosDef.re_det_pos hX).ne' (PosDef.re_det_pos hY).ne']

/-- **Bregman generator identity** over `[RCLike 𝕜]`: with generator `φ(M) = -log(Re det M)` and
Hilbert–Schmidt gradient `-Y⁻¹`, `logDetDiv X Y = φ(X) - φ(Y) - Re tr((-Y⁻¹)ᴴ * (X - Y))`. -/
theorem PosDef.logDetDiv_eq_bregman_inner {X Y : _root_.Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    logDetDiv X Y =
      (-Real.log (RCLike.re X.det)) - (-Real.log (RCLike.re Y.det)) -
        RCLike.re ((-Y⁻¹)ᴴ * (X - Y)).trace := by
  have hYdet : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY.isUnit
  have hgrad : (-Y⁻¹)ᴴ * (X - Y) = -(Y⁻¹ * X) + 1 := by
    rw [conjTranspose_neg, hY.inv.isHermitian.eq, _root_.Matrix.neg_mul, _root_.Matrix.mul_sub,
      Y.nonsing_inv_mul hYdet, neg_sub]
    abel
  have htr : RCLike.re ((-Y⁻¹)ᴴ * (X - Y)).trace = -RCLike.re (X * Y⁻¹).trace + Fintype.card n := by
    rw [hgrad, trace_add, trace_neg, trace_one, trace_mul_comm Y⁻¹ X, map_add, map_neg,
      RCLike.natCast_re]
  rw [PosDef.logDetDiv_eq_sub_log_det hX hY, htr]
  ring

section BregmanReal

open scoped _root_.Matrix.Norms.Operator

/-- **Exact Bregman divergence identification over `ℝ`**: on positive-definite real matrices,
`logDetDiv X Y` equals the Fréchet Bregman divergence of `M ↦ -Real.log M.det`. -/
theorem PosDef.logDetDiv_eq_bregmanDivergence_real {X Y : _root_.Matrix n n ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    logDetDiv X Y = bregmanDivergence (fun M : _root_.Matrix n n ℝ ↦ -Real.log M.det) X Y := by
  rw [bregmanDivergence_neg, (hasFDerivAt_log_det_of_posDef hY).bregmanDivergence_eq]
  have hf :
      ((⟨traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩ : _root_.Matrix n n ℝ →L[ℝ] ℝ).comp
          (ContinuousLinearMap.mul ℝ (_root_.Matrix n n ℝ) Y⁻¹)) (X - Y) =
        (X * Y⁻¹).trace - Fintype.card n := by
    change (Y⁻¹ * (X - Y)).trace = (X * Y⁻¹).trace - Fintype.card n
    rw [trace_inv_mul_sub_self hY.det_pos.ne', trace_mul_comm]
  rw [hf, PosDef.logDetDiv_eq_sub_log_det hX hY]
  simp only [RCLike.re_to_real]
  ring

end BregmanReal

/-- For any positive-definite matrix `X`, `logDetDiv X X = 0`. -/
@[simp, grind =]
theorem PosDef.logDetDiv_self {X : _root_.Matrix n n 𝕜} (hX : X.PosDef) :
    logDetDiv X X = 0 := by
  have hXdet : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX.isUnit
  rw [logDetDiv_def, X.mul_nonsing_inv hXdet, trace_one, det_one, RCLike.natCast_re,
    RCLike.one_re, Real.log_one]
  ring

/-- **Congruence invariance**: for positive-definite `X, Y` and any invertible matrix `Q`,
`logDetDiv (Q * X * Qᴴ) (Q * Y * Qᴴ) = logDetDiv X Y`. -/
theorem PosDef.logDetDiv_congr {X Y Q : _root_.Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef)
    (hQ : IsUnit Q) :
    logDetDiv (Q * X * Qᴴ) (Q * Y * Qᴴ) = logDetDiv X Y := by
  have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ
  have hQh : IsUnit Qᴴ := by rw [← star_eq_conjTranspose]; exact hQ.star
  have hQhdet : IsUnit Qᴴ.det := (isUnit_iff_isUnit_det Qᴴ).mp hQh
  have hstar : Q = star Qᴴ := by rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
  have hQX : (Q * X * Qᴴ).PosDef := by
    rw [show Q * X * Qᴴ = star Qᴴ * X * Qᴴ by rw [← hstar]]
    exact (_root_.Matrix.IsUnit.posDef_star_left_conjugate_iff hQh).mpr hX
  have hQY : (Q * Y * Qᴴ).PosDef := by
    rw [show Q * Y * Qᴴ = star Qᴴ * Y * Qᴴ by rw [← hstar]]
    exact (_root_.Matrix.IsUnit.posDef_star_left_conjugate_iff hQh).mpr hY
  have hinv : (Q * Y * Qᴴ)⁻¹ = Qᴴ⁻¹ * Y⁻¹ * Q⁻¹ := by
    rw [_root_.Matrix.mul_inv_rev, _root_.Matrix.mul_inv_rev, _root_.Matrix.mul_assoc]
  have hsim : (Q * X * Qᴴ) * (Q * Y * Qᴴ)⁻¹ = Q * (X * Y⁻¹) * Q⁻¹ := by
    rw [hinv]
    calc (Q * X * Qᴴ) * (Qᴴ⁻¹ * Y⁻¹ * Q⁻¹)
        = Q * X * (Qᴴ * Qᴴ⁻¹) * Y⁻¹ * Q⁻¹ := by simp only [_root_.Matrix.mul_assoc]
      _ = Q * (X * Y⁻¹) * Q⁻¹ := by
          rw [Qᴴ.mul_nonsing_inv hQhdet, _root_.Matrix.mul_one]
          simp only [_root_.Matrix.mul_assoc]
  have htr : ((Q * X * Qᴴ) * (Q * Y * Qᴴ)⁻¹).trace = (X * Y⁻¹).trace := by
    rw [hsim, trace_mul_cycle, Q.nonsing_inv_mul hQdet, _root_.Matrix.one_mul]
  have hdet : ((Q * X * Qᴴ) * (Q * Y * Qᴴ)⁻¹).det = (X * Y⁻¹).det := by
    rw [hsim, det_mul, det_mul, mul_right_comm, ← det_mul, Q.mul_nonsing_inv hQdet, det_one,
      one_mul]
  rw [PosDef.logDetDiv_eq_sub_log_det hQX hQY, PosDef.logDetDiv_eq_sub_log_det hX hY]
  have hre_det : RCLike.re (Q * X * Qᴴ).det / RCLike.re (Q * Y * Qᴴ).det =
      RCLike.re X.det / RCLike.re Y.det := by
    rw [← PosDef.re_det_mul_inv_eq_div hQX hQY, ← PosDef.re_det_mul_inv_eq_div hX hY, hdet]
  rw [htr, ← Real.log_div (PosDef.re_det_pos hQX).ne' (PosDef.re_det_pos hQY).ne',
    ← Real.log_div (PosDef.re_det_pos hX).ne' (PosDef.re_det_pos hY).ne', hre_det]

/-- **Unitary conjugation invariance** of `logDetDiv`. -/
theorem PosDef.logDetDiv_conj_unitary {X Y : _root_.Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) (U : unitaryGroup n 𝕜) :
    logDetDiv ((U : _root_.Matrix n n 𝕜) * X * (U : _root_.Matrix n n 𝕜)ᴴ)
      ((U : _root_.Matrix n n 𝕜) * Y * (U : _root_.Matrix n n 𝕜)ᴴ) = logDetDiv X Y :=
  PosDef.logDetDiv_congr hX hY Unitary.isUnit_coe

/-- **Inversion duality**: for positive-definite `X, Y`, `logDetDiv X⁻¹ Y⁻¹ = logDetDiv Y X`. -/
theorem PosDef.logDetDiv_inv {X Y : _root_.Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef) :
    logDetDiv X⁻¹ Y⁻¹ = logDetDiv Y X := by
  have hYdet : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY.isUnit
  have hdetXinv : RCLike.re X⁻¹.det = (RCLike.re X.det)⁻¹ := by
    have h := PosDef.re_det_mul_inv_eq_div (_root_.Matrix.PosDef.one (n := n) (R := 𝕜)) hX
    simpa only [_root_.Matrix.one_mul, det_one, RCLike.one_re, one_div] using h
  have hdetYinv : RCLike.re Y⁻¹.det = (RCLike.re Y.det)⁻¹ := by
    have h := PosDef.re_det_mul_inv_eq_div (_root_.Matrix.PosDef.one (n := n) (R := 𝕜)) hY
    simpa only [_root_.Matrix.one_mul, det_one, RCLike.one_re, one_div] using h
  rw [PosDef.logDetDiv_eq_sub_log_det hX.inv hY.inv, PosDef.logDetDiv_eq_sub_log_det hY hX,
    Y.nonsing_inv_nonsing_inv hYdet, trace_mul_comm, hdetXinv, hdetYinv, Real.log_inv,
    Real.log_inv]
  ring

/-- **Symmetrization identity** (Jeffreys-type sum):
`logDetDiv X Y + logDetDiv Y X = Re tr(X * Y⁻¹ + Y * X⁻¹) - 2 * |n|`. -/
theorem PosDef.logDetDiv_add_swap {X Y : _root_.Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef) :
    logDetDiv X Y + logDetDiv Y X =
      RCLike.re (X * Y⁻¹ + Y * X⁻¹).trace - 2 * Fintype.card n := by
  rw [PosDef.logDetDiv_eq_sub_log_det hX hY, PosDef.logDetDiv_eq_sub_log_det hY hX,
    trace_add, map_add]
  ring

/-- Rearranged asymmetry identity expressing `logDetDiv X Y` in terms of `logDetDiv Y X`. -/
theorem PosDef.logDetDiv_eq_trace_sub_swap {X Y : _root_.Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    logDetDiv X Y =
      RCLike.re (X * Y⁻¹ + Y * X⁻¹).trace - logDetDiv Y X - 2 * Fintype.card n := by
  linarith [PosDef.logDetDiv_add_swap hX hY]

end LogDetDivAlgebra

/-! ### 3. Nonnegativity, Definiteness, Spectral Overlap, and Strict Convexity -/

section LogDetDivSpectral

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- At the identity anchor `Y = 1`, `logDetDiv X 1` is the sum of `logDetScalar` evaluated at the
eigenvalues of `X`. -/
theorem PosDef.logDetDiv_one_right {X : _root_.Matrix n n 𝕜} (hX : X.PosDef) :
    logDetDiv X 1 = ∑ i, logDetScalar (hX.isHermitian.eigenvalues i) := by
  have hlog : Real.log (RCLike.re X.det) = ∑ i, Real.log (hX.isHermitian.eigenvalues i) := by
    rw [hX.isHermitian.re_det_eq_prod_eigenvalues,
      Real.log_prod fun i _ ↦ (hX.eigenvalues_pos i).ne']
  rw [logDetDiv_def, inv_one, _root_.Matrix.mul_one, hX.isHermitian.re_trace_eq_sum_eigenvalues,
    hlog]
  simp only [logDetScalar_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

private lemma exists_congruence_one_right {X Y : _root_.Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    ∃ M : _root_.Matrix n n 𝕜, M.PosDef ∧ logDetDiv X Y = logDetDiv M 1 ∧ (M = 1 ↔ X = Y) := by
  obtain ⟨P, d, hP, hPYP, _⟩ := hY.exists_simultaneous_conjTranspose_congruence_diag hX.isHermitian
  set M : _root_.Matrix n n 𝕜 := Pᴴ * X * P
  have hPh : IsUnit Pᴴ := by rw [← star_eq_conjTranspose]; exact hP.star
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPhdet : IsUnit Pᴴ.det := (isUnit_iff_isUnit_det Pᴴ).mp hPh
  have hM : M.PosDef := by
    have hstar : star P = Pᴴ := star_eq_conjTranspose P
    rw [show M = star P * X * P by rw [hstar]]
    exact (_root_.Matrix.IsUnit.posDef_star_left_conjugate_iff hP).mpr hX
  have hcongr : logDetDiv M 1 = logDetDiv X Y := by
    have hYeq : Pᴴ * Y * (Pᴴ)ᴴ = 1 := by simpa only [conjTranspose_conjTranspose] using hPYP
    have hMeq : Pᴴ * X * (Pᴴ)ᴴ = M := by simp [M]
    rw [← hYeq, ← hMeq]
    exact PosDef.logDetDiv_congr hX hY hPh
  have heq_iff : M = 1 ↔ X = Y := by
    refine ⟨fun hM1 ↦ ?_, fun hXY ↦ by subst hXY; exact hPYP⟩
    have h1 : Pᴴ * X * P = Pᴴ * Y * P := hM1.trans hPYP.symm
    calc X = Pᴴ⁻¹ * (Pᴴ * X * P) * P⁻¹ := by
          simp only [_root_.Matrix.mul_assoc, P.mul_nonsing_inv hPdet, _root_.Matrix.mul_one]
          rw [← _root_.Matrix.mul_assoc, Pᴴ.nonsing_inv_mul hPhdet, _root_.Matrix.one_mul]
      _ = Pᴴ⁻¹ * (Pᴴ * Y * P) * P⁻¹ := by rw [h1]
      _ = Y := by
          simp only [_root_.Matrix.mul_assoc, P.mul_nonsing_inv hPdet, _root_.Matrix.mul_one]
          rw [← _root_.Matrix.mul_assoc, Pᴴ.nonsing_inv_mul hPhdet, _root_.Matrix.one_mul]
  exact ⟨M, hM, hcongr.symm, heq_iff⟩

/-- **Nonnegativity of `logDetDiv`**: `0 ≤ logDetDiv X Y` for positive-definite `X, Y`. -/
theorem PosDef.logDetDiv_nonneg {X Y : _root_.Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef) :
    0 ≤ logDetDiv X Y := by
  obtain ⟨M, hM, heq, _⟩ := exists_congruence_one_right hX hY
  rw [heq, PosDef.logDetDiv_one_right hM]
  exact Finset.sum_nonneg fun i _ ↦ logDetScalar_nonneg (hM.eigenvalues_pos i)

/-- **Definiteness of `logDetDiv`**: for positive-definite `X, Y`, `logDetDiv X Y = 0 ↔ X = Y`. -/
theorem PosDef.logDetDiv_eq_zero_iff {X Y : _root_.Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    logDetDiv X Y = 0 ↔ X = Y := by
  refine ⟨fun h0 ↦ ?_, fun hXY ↦ by subst hXY; exact PosDef.logDetDiv_self hX⟩
  obtain ⟨M, hM, heq, heq_iff⟩ := exists_congruence_one_right hX hY
  rw [heq, PosDef.logDetDiv_one_right hM,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ logDetScalar_nonneg (hM.eigenvalues_pos i)] at h0
  refine heq_iff.mp ?_
  simpa using hM.isHermitian.eq_smul_one_of_eigenvalues_eq (c := 1) fun i ↦
    (logDetScalar_eq_zero_iff (hM.eigenvalues_pos i)).mp (h0 i (Finset.mem_univ i))

/-- **Strict positivity of `logDetDiv`** for distinct positive-definite matrices `X ≠ Y`. -/
theorem PosDef.logDetDiv_pos_of_ne {X Y : _root_.Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef)
    (hne : X ≠ Y) : 0 < logDetDiv X Y :=
  lt_of_le_of_ne (PosDef.logDetDiv_nonneg hX hY) fun h0 ↦
    hne ((PosDef.logDetDiv_eq_zero_iff hX hY).mp h0.symm)

/-- **Spectral overlap expansion of `logDetDiv`**: for unitarily diagonalized positive-definite
matrices `X = V * diag(x) * Vᴴ` and `Y = U * diag(y) * Uᴴ` with `x, y > 0`,
`logDetDiv X Y = ∑ i, ∑ j, unitaryOverlapMatrix U V i j * logDetScalar (x j / y i)`. -/
theorem logDetDiv_spectral_overlap (U V : unitaryGroup n 𝕜) {x y : n → ℝ}
    (hx : ∀ j, 0 < x j) (hy : ∀ i, 0 < y i) :
    logDetDiv ((V : _root_.Matrix n n 𝕜) * diagonal (fun j ↦ (x j : 𝕜)) *
        (V : _root_.Matrix n n 𝕜)ᴴ)
      ((U : _root_.Matrix n n 𝕜) * diagonal (fun i ↦ (y i : 𝕜)) *
        (U : _root_.Matrix n n 𝕜)ᴴ) =
      ∑ i, ∑ j, unitaryOverlapMatrix (U : _root_.Matrix n n 𝕜) (V : _root_.Matrix n n 𝕜) i j *
        logDetScalar (x j / y i) := by
  set X : _root_.Matrix n n 𝕜 :=
    (V : _root_.Matrix n n 𝕜) * diagonal (fun j ↦ (x j : 𝕜)) * (V : _root_.Matrix n n 𝕜)ᴴ
  set Y : _root_.Matrix n n 𝕜 :=
    (U : _root_.Matrix n n 𝕜) * diagonal (fun i ↦ (y i : 𝕜)) * (U : _root_.Matrix n n 𝕜)ᴴ
  set T : _root_.Matrix n n ℝ :=
    unitaryOverlapMatrix (U : _root_.Matrix n n 𝕜) (V : _root_.Matrix n n 𝕜)
  have hVh : IsUnit (V : _root_.Matrix n n 𝕜)ᴴ := by
    rw [← star_eq_conjTranspose]; exact (Unitary.isUnit_coe (U := V)).star
  have hUh : IsUnit (U : _root_.Matrix n n 𝕜)ᴴ := by
    rw [← star_eq_conjTranspose]; exact (Unitary.isUnit_coe (U := U)).star
  have hX : X.PosDef := by
    have hstar : (V : _root_.Matrix n n 𝕜) = star ((V : _root_.Matrix n n 𝕜)ᴴ) := by
      rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
    have hdiag : (diagonal fun j ↦ (x j : 𝕜)).PosDef :=
      posDef_diagonal_iff.mpr fun j ↦ RCLike.ofReal_pos.mpr (hx j)
    rw [show X = star ((V : _root_.Matrix n n 𝕜)ᴴ) * diagonal (fun j ↦ (x j : 𝕜)) *
        (V : _root_.Matrix n n 𝕜)ᴴ by rw [← hstar]]
    exact (_root_.Matrix.IsUnit.posDef_star_left_conjugate_iff hVh).mpr hdiag
  have hY : Y.PosDef := by
    have hstar : (U : _root_.Matrix n n 𝕜) = star ((U : _root_.Matrix n n 𝕜)ᴴ) := by
      rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
    have hdiag : (diagonal fun i ↦ (y i : 𝕜)).PosDef :=
      posDef_diagonal_iff.mpr fun i ↦ RCLike.ofReal_pos.mpr (hy i)
    rw [show Y = star ((U : _root_.Matrix n n 𝕜)ᴴ) * diagonal (fun i ↦ (y i : 𝕜)) *
        (U : _root_.Matrix n n 𝕜)ᴴ by rw [← hstar]]
    exact (_root_.Matrix.IsUnit.posDef_star_left_conjugate_iff hUh).mpr hdiag
  have hYinv : Y⁻¹ =
      (U : _root_.Matrix n n 𝕜) * diagonal (fun i ↦ (((y i)⁻¹ : ℝ) : 𝕜)) *
        (U : _root_.Matrix n n 𝕜)ᴴ := by
    refine inv_eq_right_inv ?_
    have hUUh : (U : _root_.Matrix n n 𝕜) * (U : _root_.Matrix n n 𝕜)ᴴ = 1 :=
      Unitary.coe_mul_star_self U
    have hUhU : (U : _root_.Matrix n n 𝕜)ᴴ * (U : _root_.Matrix n n 𝕜) = 1 :=
      Unitary.coe_star_mul_self U
    have hd : diagonal (fun i ↦ (y i : 𝕜)) * diagonal (fun i ↦ (((y i)⁻¹ : ℝ) : 𝕜)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext i
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ (hy i).ne', RCLike.ofReal_one]
    calc Y * ((U : _root_.Matrix n n 𝕜) * diagonal (fun i ↦ (((y i)⁻¹ : ℝ) : 𝕜)) *
            (U : _root_.Matrix n n 𝕜)ᴴ)
        = (U : _root_.Matrix n n 𝕜) * diagonal (fun i ↦ (y i : 𝕜)) *
            ((U : _root_.Matrix n n 𝕜)ᴴ * (U : _root_.Matrix n n 𝕜)) *
            diagonal (fun i ↦ (((y i)⁻¹ : ℝ) : 𝕜)) * (U : _root_.Matrix n n 𝕜)ᴴ := by
          simp only [Y, _root_.Matrix.mul_assoc]
      _ = (U : _root_.Matrix n n 𝕜) *
            (diagonal (fun i ↦ (y i : 𝕜)) * diagonal (fun i ↦ (((y i)⁻¹ : ℝ) : 𝕜))) *
            (U : _root_.Matrix n n 𝕜)ᴴ := by
          rw [hUhU, _root_.Matrix.mul_one]
          simp only [_root_.Matrix.mul_assoc]
      _ = 1 := by rw [hd, _root_.Matrix.mul_one, hUUh]
  have htr : RCLike.re (X * Y⁻¹).trace = ∑ i, ∑ j, T i j * (x j / y i) := by
    rw [trace_mul_comm, hYinv]
    change RCLike.re
        (((U : _root_.Matrix n n 𝕜) * diagonal (fun i ↦ (((y i)⁻¹ : ℝ) : 𝕜)) *
            (U : _root_.Matrix n n 𝕜)ᴴ) *
          ((V : _root_.Matrix n n 𝕜) * diagonal (fun j ↦ (x j : 𝕜)) *
            (V : _root_.Matrix n n 𝕜)ᴴ)).trace =
      ∑ i, ∑ j, T i j * (x j / y i)
    rw [re_trace_mul_diagonal_unitary_eq_sum_unitaryOverlap U V x (fun i ↦ (y i)⁻¹)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change T i j * ((y i)⁻¹ * x j) = T i j * (x j / y i)
    rw [div_eq_mul_inv]; ring
  have hdetX : RCLike.re X.det = ∏ j, x j := by
    have hVV : (V : _root_.Matrix n n 𝕜) * (V : _root_.Matrix n n 𝕜)ᴴ = 1 :=
      Unitary.coe_mul_star_self V
    have hc : X.det = ((∏ j, x j : ℝ) : 𝕜) := by
      dsimp only [X]
      rw [det_mul, det_mul, mul_right_comm, ← det_mul, hVV, det_one, one_mul, det_diagonal,
        RCLike.ofReal_prod]
    rw [hc, RCLike.ofReal_re]
  have hdetY : RCLike.re Y.det = ∏ i, y i := by
    have hUU : (U : _root_.Matrix n n 𝕜) * (U : _root_.Matrix n n 𝕜)ᴴ = 1 :=
      Unitary.coe_mul_star_self U
    have hc : Y.det = ((∏ i, y i : ℝ) : 𝕜) := by
      dsimp only [Y]
      rw [det_mul, det_mul, mul_right_comm, ← det_mul, hUU, det_one, one_mul, det_diagonal,
        RCLike.ofReal_prod]
    rw [hc, RCLike.ofReal_re]
  have hlog : Real.log (RCLike.re X.det) - Real.log (RCLike.re Y.det) =
      ∑ i, ∑ j, T i j * Real.log (x j / y i) := by
    rw [hdetX, hdetY, Real.log_prod fun j _ ↦ (hx j).ne', Real.log_prod fun i _ ↦ (hy i).ne']
    have hsplit : ∀ i j, T i j * Real.log (x j / y i) =
        T i j * Real.log (x j) - T i j * Real.log (y i) := fun i j ↦ by
      rw [Real.log_div (hx j).ne' (hy i).ne', mul_sub]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hcol : ∑ i, ∑ j, T i j * Real.log (x j) = ∑ j, Real.log (x j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, sum_col_unitaryOverlapMatrix U V j, one_mul]
    have hrow : ∑ i, ∑ j, T i j * Real.log (y i) = ∑ i, Real.log (y i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, sum_row_unitaryOverlapMatrix U V i, one_mul]
    rw [hcol, hrow]
  have hcard : (Fintype.card n : ℝ) = ∑ i : n, ∑ j : n, T i j := by
    have hr : ∀ i : n, ∑ j : n, T i j = 1 := sum_row_unitaryOverlapMatrix U V
    simp [hr]
  rw [PosDef.logDetDiv_eq_sub_log_det hX hY, htr, hlog, hcard]
  simp only [logDetScalar_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Simultaneous-diagonalization specialization (`U = V`) of `logDetDiv_spectral_overlap`. -/
theorem logDetDiv_same_unitary (U : unitaryGroup n 𝕜) {x y : n → ℝ}
    (hx : ∀ j, 0 < x j) (hy : ∀ i, 0 < y i) :
    logDetDiv ((U : _root_.Matrix n n 𝕜) * diagonal (fun j ↦ (x j : 𝕜)) *
        (U : _root_.Matrix n n 𝕜)ᴴ)
      ((U : _root_.Matrix n n 𝕜) * diagonal (fun i ↦ (y i : 𝕜)) *
        (U : _root_.Matrix n n 𝕜)ᴴ) =
      ∑ i, logDetScalar (x i / y i) := by
  rw [logDetDiv_spectral_overlap U U hx hy, unitaryOverlapMatrix_self]
  simp [_root_.Matrix.one_apply]

/-- Diagonal specialization of `logDetDiv_same_unitary`: for positive real vectors `x, y`,
`logDetDiv (diag x) (diag y) = ∑ i, logDetScalar (x i / y i)`. -/
theorem logDetDiv_diagonal {x y : n → ℝ} (hx : ∀ j, 0 < x j) (hy : ∀ i, 0 < y i) :
    logDetDiv (diagonal (fun j ↦ (x j : 𝕜))) (diagonal (fun i ↦ (y i : 𝕜))) =
      ∑ i, logDetScalar (x i / y i) := by
  simpa using logDetDiv_same_unitary (1 : unitaryGroup n 𝕜) hx hy

/-- **Spectral lower bound for `logDetDiv`**: for positive-definite `X, Y`,
`∑ i, logDetScalar (λᵢ↓(X) / λᵢ↓(Y)) ≤ logDetDiv X Y`. -/
theorem PosDef.sum_logDetScalar_eigenvalues₀_div_le_logDetDiv {X Y : _root_.Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    ∑ i : Fin (Fintype.card n),
        logDetScalar (hX.isHermitian.eigenvalues₀ i / hY.isHermitian.eigenvalues₀ i) ≤
      logDetDiv X Y := by
  have hXpos : ∀ i, 0 < hX.isHermitian.eigenvalues₀ i :=
    hX.isHermitian.posDef_iff_eigenvalues₀_pos.mp hX
  have hYpos : ∀ i, 0 < hY.isHermitian.eigenvalues₀ i :=
    hY.isHermitian.posDef_iff_eigenvalues₀_pos.mp hY
  have hlogX : Real.log (RCLike.re X.det) = ∑ i, Real.log (hX.isHermitian.eigenvalues₀ i) := by
    rw [hX.isHermitian.re_det_eq_prod_eigenvalues,
      Real.log_prod fun j _ ↦ (hX.eigenvalues_pos j).ne', hX.isHermitian.sum_comp_eigenvalues]
  have hlogY : Real.log (RCLike.re Y.det) = ∑ i, Real.log (hY.isHermitian.eigenvalues₀ i) := by
    rw [hY.isHermitian.re_det_eq_prod_eigenvalues,
      Real.log_prod fun j _ ↦ (hY.eigenvalues_pos j).ne', hY.isHermitian.sum_comp_eigenvalues]
  have hlogDiv : ∑ i, Real.log (hX.isHermitian.eigenvalues₀ i / hY.isHermitian.eigenvalues₀ i) =
      Real.log (RCLike.re X.det) - Real.log (RCLike.re Y.det) := by
    rw [hlogX, hlogY, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Real.log_div (hXpos i).ne' (hYpos i).ne'
  have hbt := PosDef.sum_eigenvalues₀_div_le_re_trace_mul_inv hX hY
  have hlhs : ∑ i, logDetScalar (hX.isHermitian.eigenvalues₀ i / hY.isHermitian.eigenvalues₀ i) =
      (∑ i, hX.isHermitian.eigenvalues₀ i / hY.isHermitian.eigenvalues₀ i) -
        (Real.log (RCLike.re X.det) - Real.log (RCLike.re Y.det)) - Fintype.card n := by
    simp only [logDetScalar_def, Finset.sum_sub_distrib, hlogDiv, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hlhs, PosDef.logDetDiv_eq_sub_log_det hX hY]
  linarith

/-- **Strict convexity of `logDetDiv` in its first argument** on the positive-definite cone over
`ℝ`. -/
theorem strictConvexOn_logDetDiv_left_real {Y : _root_.Matrix n n ℝ} (hY : Y.PosDef) :
    StrictConvexOn ℝ {X : _root_.Matrix n n ℝ | X.PosDef} (fun X ↦ logDetDiv X Y) := by
  have haff : ConvexOn ℝ {X : _root_.Matrix n n ℝ | X.PosDef}
      (fun X : _root_.Matrix n n ℝ ↦ (X * Y⁻¹).trace + Real.log Y.det - Fintype.card n) := by
    refine ⟨TauCeti.convex_setOfPred_posDef, fun A _ B _ a b _ _ hab ↦ le_of_eq ?_⟩
    simp only [_root_.Matrix.add_mul, _root_.Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
    linear_combination (Real.log Y.det - Fintype.card n) * hab.symm
  refine (strictConvexOn_neg_log_det_posDef.add_convexOn haff).congr fun X hX ↦ ?_
  rw [Pi.add_apply, PosDef.logDetDiv_eq_sub_log_det hX hY]
  simp only [RCLike.re_to_real]
  ring

end LogDetDivSpectral

end PaperLib.Matrix
