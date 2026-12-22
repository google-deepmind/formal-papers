module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Radial Basis Kernels and Interpolation Matrices

This module defines the thin-plate spline (`PaperLib.RadialBasis.tpsKernel`) and radial power
(`PaperLib.RadialBasis.radialPowerKernel`) univariate radial profiles, radial translates
(`PaperLib.RadialBasis.radialTranslate`), and radial interpolation matrices
(`PaperLib.RadialBasis.radialMatrix`) on Euclidean space `EuclideanSpace ℝ (Fin d)`, together
with their continuity, zero-locus, symmetry, zero-diagonal, and scaling properties.

## Main definitions

* `PaperLib.RadialBasis.tpsKernel`: thin-plate spline radial profile $\phi_k(r) = r^{2k} \log r$.
* `PaperLib.RadialBasis.radialPowerKernel`: radial power profile $\psi_\nu(r) = r^\nu$.
* `PaperLib.RadialBasis.radialTranslate`: radial translates $x \mapsto \phi(\|x - c\|_2)$.
* `PaperLib.RadialBasis.radialMatrix`: radial interpolation matrices
  $[\phi(\|x_i - x_j\|_2)]_{i,j}$.

## Main results

* `PaperLib.RadialBasis.tpsKernel_zero`, `PaperLib.RadialBasis.tpsKernel_one`,
  `PaperLib.RadialBasis.tpsKernel_neg_arg`, `PaperLib.RadialBasis.tpsKernel_pos`,
  `PaperLib.RadialBasis.tpsKernel_neg`, `PaperLib.RadialBasis.tpsKernel_eq_zero_iff`,
  `PaperLib.RadialBasis.tpsKernel_mul_pos`, `PaperLib.RadialBasis.continuous_tpsKernel`:
  sign, zero-locus, scaling, and global continuity properties of $\phi_k$.
* `PaperLib.RadialBasis.radialPowerKernel_zero`, `PaperLib.RadialBasis.radialPowerKernel_one`,
  `PaperLib.RadialBasis.radialPowerKernel_pos`, `PaperLib.RadialBasis.radialPowerKernel_nonneg`,
  `PaperLib.RadialBasis.radialPowerKernel_eq_zero_iff`,
  `PaperLib.RadialBasis.radialPowerKernel_mul`,
  `PaperLib.RadialBasis.continuousOn_radialPowerKernel`,
  `PaperLib.RadialBasis.continuous_radialPowerKernel_abs`,
  `PaperLib.RadialBasis.continuous_radialPowerKernel_norm`:
  continuity and homogeneity properties of $\psi_\nu$.
* `PaperLib.RadialBasis.radialTranslate_apply`, `PaperLib.RadialBasis.radialTranslate_self`,
  `PaperLib.RadialBasis.radialMatrix_apply`, `PaperLib.RadialBasis.radialMatrix_diag`,
  `PaperLib.RadialBasis.radialMatrix_isSymm`, `PaperLib.RadialBasis.radialMatrix_submatrix_fin`,
  `PaperLib.RadialBasis.radialMatrix_radialPower_smul`,
  `PaperLib.RadialBasis.isUnit_radialMatrix_radialPower_smul_iff`:
  symmetry, diagonal values, submatrix restriction, and dilation invariance of radial matrices.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge Monographs on Applied and Computational
  Mathematics, Cambridge University Press, 2004, `doi:10.1017/cbo9780511617539`.
* C. A. Micchelli, *Interpolation of scattered data: Distance matrices and conditionally positive
  definite functions*, *Constructive Approximation* **2** (1986), no. 1, 11–22,
  `doi:10.1007/bf01893414`.
* D. E. Myers, *Kriging, cokriging, radial basis functions and the role of positive definiteness*,
  *Computers & Mathematics with Applications* **24** (1992), no. 12, 139–148,
  `doi:10.1016/0898-1221(92)90176-i`.
* Len Bos, Alvise Sommariva, Marco Vianello, *A note on polynomial-free unisolvence of
  polyharmonic splines at random points*, arXiv:2312.13710 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Real

namespace PaperLib.RadialBasis

/-! ### Thin-Plate Spline Kernel -/

/-- Thin-plate spline radial kernel $\phi_k(r) = r^{2k} \log r$ of order $k + 1$, taking the value
$0$ at $r = 0$ for $k \ge 1$. -/
noncomputable def tpsKernel (k : ℕ) (r : ℝ) : ℝ :=
  r ^ (2 * k) * Real.log r

/-- Definitional unfolding of `PaperLib.RadialBasis.tpsKernel`. -/
theorem tpsKernel_def (k : ℕ) (r : ℝ) : tpsKernel k r = r ^ (2 * k) * Real.log r := by
  rfl

@[simp]
theorem tpsKernel_zero {k : ℕ} (hk : 1 ≤ k) : tpsKernel k 0 = 0 := by
  have h2k : 2 * k ≠ 0 := by omega
  simp [tpsKernel, h2k]

@[simp]
theorem tpsKernel_one (k : ℕ) : tpsKernel k 1 = 0 := by
  simp [tpsKernel]

/-- Evenness of `PaperLib.RadialBasis.tpsKernel` on `ℝ`. -/
theorem tpsKernel_neg_arg (k : ℕ) (r : ℝ) : tpsKernel k (-r) = tpsKernel k r := by
  simp [tpsKernel, pow_mul]

/-- Positivity of `PaperLib.RadialBasis.tpsKernel` for `1 < r`. -/
theorem tpsKernel_pos {k : ℕ} {r : ℝ} (hr : 1 < r) : 0 < tpsKernel k r :=
  mul_pos (pow_pos (zero_lt_one.trans hr) _) (Real.log_pos hr)

/-- Strict negativity of `PaperLib.RadialBasis.tpsKernel` on `(0, 1)`. -/
theorem tpsKernel_neg {k : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : tpsKernel k r < 0 :=
  mul_neg_of_pos_of_neg (pow_pos hr0 _) (Real.log_neg hr0 hr1)

/-- Zero locus of `PaperLib.RadialBasis.tpsKernel` on `[0, ∞)` for `k ≥ 1`. -/
theorem tpsKernel_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    tpsKernel k r = 0 ↔ r = 0 ∨ r = 1 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [tpsKernel_zero hk]
  · simp only [tpsKernel, mul_eq_zero, pow_eq_zero_iff', hr_pos.ne', ne_eq, false_and,
      Real.log_eq_zero, false_or]
    constructor
    · rintro (h | h)
      · exact h
      · linarith
    · rintro rfl
      exact Or.inl rfl

/-- Multiplicative scaling identity for `PaperLib.RadialBasis.tpsKernel` on `(0, ∞)`. -/
theorem tpsKernel_mul_pos {k : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    tpsKernel k (ε * r) =
      ε ^ (2 * k) * tpsKernel k r + (ε ^ (2 * k) * Real.log ε) * r ^ (2 * k) := by
  simp only [tpsKernel, mul_pow, Real.log_mul hε.ne' hr.ne']
  ring

/-- Global continuity of `PaperLib.RadialBasis.tpsKernel k` on `ℝ` for `1 ≤ k`. -/
theorem continuous_tpsKernel {k : ℕ} (hk : 1 ≤ k) : Continuous (tpsKernel k) := by
  have hdecomp : tpsKernel k = fun r : ℝ ↦ r ^ (2 * k - 1) * (r * Real.log r) := by
    ext r
    have hpow : r ^ (2 * k) = r ^ (2 * k - 1) * r := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [tpsKernel, hpow, mul_assoc]
  rw [hdecomp]
  exact (continuous_pow (2 * k - 1)).mul Real.continuous_mul_log

/-! ### Radial Power Kernel -/

/-- Radial power kernel $\psi_\nu(r) = r^\nu$ of order $\lceil \nu / 2 \rceil$. -/
noncomputable def radialPowerKernel (ν : ℝ) (r : ℝ) : ℝ :=
  r ^ ν

/-- Definitional unfolding of `PaperLib.RadialBasis.radialPowerKernel`. -/
theorem radialPowerKernel_def (ν r : ℝ) : radialPowerKernel ν r = r ^ ν := by
  rfl

@[simp]
theorem radialPowerKernel_zero {ν : ℝ} (hν : ν ≠ 0) : radialPowerKernel ν 0 = 0 :=
  Real.zero_rpow hν

@[simp]
theorem radialPowerKernel_one (ν : ℝ) : radialPowerKernel ν 1 = 1 :=
  Real.one_rpow ν

/-- Positivity of `PaperLib.RadialBasis.radialPowerKernel` on `(0, ∞)`. -/
theorem radialPowerKernel_pos {ν r : ℝ} (hr : 0 < r) : 0 < radialPowerKernel ν r :=
  Real.rpow_pos_of_pos hr ν

/-- Nonnegativity of `PaperLib.RadialBasis.radialPowerKernel` on `[0, ∞)`. -/
theorem radialPowerKernel_nonneg {ν r : ℝ} (hr : 0 ≤ r) : 0 ≤ radialPowerKernel ν r :=
  Real.rpow_nonneg hr ν

/-- Zero locus of `PaperLib.RadialBasis.radialPowerKernel` on `[0, ∞)` for `0 < ν`. -/
theorem radialPowerKernel_eq_zero_iff {ν : ℝ} (hν : 0 < ν) {r : ℝ} (hr : 0 ≤ r) :
    radialPowerKernel ν r = 0 ↔ r = 0 :=
  Real.rpow_eq_zero hr hν.ne'

/-- Positive homogeneity of `PaperLib.RadialBasis.radialPowerKernel` on `[0, ∞)`. -/
theorem radialPowerKernel_mul {ν ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r) :
    radialPowerKernel ν (ε * r) = ε ^ ν * radialPowerKernel ν r :=
  Real.mul_rpow hε hr

/-- Continuity of `PaperLib.RadialBasis.radialPowerKernel ν` on `[0, ∞)` for `0 < ν`. -/
theorem continuousOn_radialPowerKernel {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (radialPowerKernel ν) (Set.Ici 0) :=
  continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν.le

/-- Global continuity of `r ↦ radialPowerKernel ν |r|` on `ℝ` for `0 < ν`. -/
theorem continuous_radialPowerKernel_abs {ν : ℝ} (hν : 0 < ν) :
    Continuous (fun r : ℝ ↦ radialPowerKernel ν |r|) :=
  (continuousOn_radialPowerKernel hν).comp_continuous continuous_abs fun _ ↦ abs_nonneg _

/-- Global continuity of `x ↦ radialPowerKernel ν ‖x - c‖` on `EuclideanSpace ℝ (Fin d)`
for `0 < ν`. -/
theorem continuous_radialPowerKernel_norm {ν : ℝ} (hν : 0 < ν) {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ radialPowerKernel ν ‖x - c‖) :=
  (continuousOn_radialPowerKernel hν).comp_continuous
    (continuous_norm.comp (continuous_sub_right c)) fun _ ↦ norm_nonneg _

/-! ### Radial Translates and Interpolation Matrices -/

/-- Radial translate $x \mapsto \phi(\|x - c\|_2)$ centered at $c \in \mathbb{R}^d$. -/
noncomputable def radialTranslate (φ : ℝ → ℝ) {d : ℕ}
    (c x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ ‖x - c‖

/-- Evaluation formula for `PaperLib.RadialBasis.radialTranslate`. -/
theorem radialTranslate_apply (φ : ℝ → ℝ) {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    radialTranslate φ c x = φ ‖x - c‖ := by
  rfl

/-- Diagonal evaluation of `PaperLib.RadialBasis.radialTranslate` at its own center. -/
theorem radialTranslate_self (φ : ℝ → ℝ) {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    radialTranslate φ c c = φ 0 := by
  simp [radialTranslate]

/-- Radial basis interpolation matrix $[\phi(\|x_i - x_j\|_2)]_{i,j}$ at centers
$x_0, \dots, x_{n-1} \in \mathbb{R}^d$. -/
noncomputable def radialMatrix (φ : ℝ → ℝ) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ φ ‖x i - x j‖

/-- Entry formula for `PaperLib.RadialBasis.radialMatrix`. -/
theorem radialMatrix_apply (φ : ℝ → ℝ) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    radialMatrix φ x i j = φ ‖x i - x j‖ := by
  rfl

/-- Diagonal entries of `PaperLib.RadialBasis.radialMatrix` equal `φ 0`. -/
theorem radialMatrix_diag (φ : ℝ → ℝ) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    radialMatrix φ x i i = φ 0 := by
  simp [radialMatrix]

/-- Every radial interpolation matrix `PaperLib.RadialBasis.radialMatrix φ x` is symmetric. -/
theorem radialMatrix_isSymm (φ : ℝ → ℝ) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (radialMatrix φ x).IsSymm := by
  ext i j
  simp [radialMatrix_apply, norm_sub_rev]

/-- Leading principal submatrices of a radial interpolation matrix are radial interpolation
matrices on the prefix of centers. -/
theorem radialMatrix_submatrix_fin (φ : ℝ → ℝ) {d m n : ℕ} (hmn : m ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (radialMatrix φ x).submatrix (Fin.castLE hmn) (Fin.castLE hmn) =
      radialMatrix φ (fun i : Fin m ↦ x (Fin.castLE hmn i)) := by
  ext i j
  rfl

/-- Homogeneity of radial power interpolation matrices under dilation of centers by `ε ≥ 0`. -/
theorem radialMatrix_radialPower_smul {ν ε : ℝ} (hε : 0 ≤ ε) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    radialMatrix (radialPowerKernel ν) (fun i ↦ ε • x i) =
      ε ^ ν • radialMatrix (radialPowerKernel ν) x := by
  ext i j
  simp only [radialMatrix_apply, Matrix.smul_apply, smul_eq_mul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hε]
  exact radialPowerKernel_mul hε (norm_nonneg _)

/-- Scale invariance of nonsingularity for radial power interpolation matrices under positive
dilation `ε > 0`. -/
theorem isUnit_radialMatrix_radialPower_smul_iff {ν ε : ℝ} (hε : 0 < ε) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsUnit (radialMatrix (radialPowerKernel ν) (fun i ↦ ε • x i)) ↔
      IsUnit (radialMatrix (radialPowerKernel ν) x) := by
  rw [radialMatrix_radialPower_smul hε.le, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero _ (Real.rpow_pos_of_pos hε ν).ne')]

end PaperLib.RadialBasis
