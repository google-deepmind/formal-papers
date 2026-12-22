/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Fractional-Order Matignon Spectral Stability and Cubic Discriminant Criteria

This module develops Matignon's sectorial spectral stability condition for real matrices and
monic cubic polynomials over $\mathbb{R}$, together with the monic cubic discriminant via the
$5 \times 5$ Sylvester resultant and the Ahmed--El-Sayed--El-Saka fractional stability and
instability criteria:

1. **Complex argument sector bounds**: exact evaluations of $\lvert\arg(z)\rvert$ on the real
   and imaginary axes, the open left half-plane characterization
   $\pi/2 < \lvert\arg(z)\rvert \iff \mathrm{Re}(z) < 0$, and the $\pi/3$-sector comparison
   $3\,\mathrm{Re}(z)^2 \le \mathrm{Im}(z)^2 \iff \pi/3 \le \lvert\arg(z)\rvert$ for
   $\mathrm{Re}(z) > 0$.
2. **Matignon matrix stability (`ODE.IsMatignonStable`)**: the predicate requiring every complex
   eigenvalue $\lambda$ of $M \in M_\iota(\mathbb{R})$ to satisfy
   $\alpha\pi/2 < \lvert\arg(\lambda)\rvert$, its eigenvector characterization, the bridge
   `ODE.isMatignonStable_of_isHurwitzStable` for $\alpha \le 1$, non-negativity instability, and
   explicit criteria for $2 \times 2$ upper-triangular and $3 \times 3$ block-triangular real
   matrices.
3. **Monic cubic discriminant and Ahmed--El-Sayed--El-Saka cubic criteria**:
   `Polynomial.monicCubicDiscriminant` identified with the $5 \times 5$ Sylvester resultant
   determinant, its negative sign in the presence of non-real conjugate roots, the four sufficient
   and necessary fractional stability conditions for
   $\lambda^3 + w_1\lambda^2 + w_2\lambda + w_3 = 0$ (Routh--Hurwitz regime, non-negative
   coefficients with $D(q) < 0$ and $\alpha < 2/3$, Hopf-boundary regime $w_1 w_2 = w_3$ for
   $\alpha < 1$, and necessity of $w_3 > 0$), and the instability criterion when $D(q) < 0$,
   $w_1 < 0$, $w_2 < 0$, and $\alpha > 2/3$.
4. **Non-vacuity and sharpness witnesses**: concrete $2 \times 2$ and $3 \times 3$ witnesses
   isolating the $\alpha = 2/3$ and $\alpha = 1$ sector thresholds and the $w_3 > 0$ necessity
   bound.

## Main declarations

* `ODE.IsMatignonStable`, `ODE.isMatignonStable_def`, `ODE.isMatignonStable_iff`,
  `ODE.isMatignonStable_iff_forall_eigenvector`, `ODE.isMatignonStable_of_isHurwitzStable`,
  `ODE.isMatignonStable_fin_two_of_trace_neg_det_pos`,
  `ODE.not_isMatignonStable_of_nonneg_eigenvalue`,
  `ODE.isMatignonStable_upper_tri_fin_two_iff`, `ODE.isMatignonStable_block_tri_fin_three_iff`.
* `Polynomial.monicCubicDiscriminant`, `Polynomial.monicCubicDiscriminant_def`,
  `Polynomial.sylvesterMatrixMonicCubic`, `Polynomial.det_sylvesterMatrixMonicCubic_eq`,
  `Polynomial.monicCubicDiscriminant_of_real_and_complex_roots`,
  `Polynomial.exists_nonreal_root_of_monicCubicDiscriminant_neg`.
* `Polynomial.forall_abs_arg_gt_of_cubic_routhHurwitz`,
  `Polynomial.forall_abs_arg_gt_of_cubic_discriminant_neg_nonneg`,
  `Polynomial.exists_abs_arg_lt_of_cubic_discriminant_neg_neg`,
  `Polynomial.forall_abs_arg_gt_of_cubic_hopf_boundary`,
  `Polynomial.not_forall_abs_arg_gt_of_cubic_hopf_boundary_one`,
  `Polynomial.pos_of_forall_abs_arg_gt_cubic`.
* `ODE.isMatignonStable_fin_three_of_routhHurwitz`,
  `ODE.isMatignonStable_fin_three_of_discriminant_neg_nonneg`,
  `ODE.not_isMatignonStable_fin_three_of_discriminant_neg_neg`,
  `ODE.isMatignonStable_fin_three_of_hopf_boundary`,
  `ODE.neg_det_of_isMatignonStable_fin_three`,
  `ODE.exists_isMatignonStable_witnesses`, `ODE.exists_not_isMatignonStable_sharpness`.

## References

* E. Okyere, J. Ackora-Prah, F. T. Oduro, *A Caputo based SIRS and SIS fractional order models
  with standard incidence rate and varying population*, arXiv:1912.00504 (2019) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Complex Matrix Polynomial

/-! ### 1. Complex Argument Sector Lemmas -/

section ComplexArgSector

private lemma abs_arg_ofReal_of_neg {r : ℝ} (hr : r < 0) :
    |Complex.arg (r : ℂ)| = Real.pi := by
  rw [Complex.arg_ofReal_of_neg hr, abs_of_pos Real.pi_pos]

private lemma abs_arg_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    |Complex.arg (r : ℂ)| = 0 := by
  rw [Complex.arg_ofReal_of_nonneg hr, abs_zero]

private lemma pi_div_two_lt_abs_arg_of_re_neg {z : ℂ} (hz : z.re < 0) :
    Real.pi / 2 < |Complex.arg z| := by
  by_contra hle
  push Not at hle
  exact not_le.mpr hz (Complex.abs_arg_le_pi_div_two_iff.mp hle)

private lemma abs_arg_eq_pi_div_two_of_re_zero {z : ℂ} (hre : z.re = 0) (hz : z ≠ 0) :
    |Complex.arg z| = Real.pi / 2 := by
  have him : z.im ≠ 0 := fun him0 ↦ hz (Complex.ext hre him0)
  rcases lt_or_gt_of_ne him with hneg | hpos
  · rw [Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre, hneg⟩, abs_neg,
      abs_of_pos (by positivity)]
  · rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, hpos⟩, abs_of_pos (by positivity)]

private lemma arcsin_sqrt_three_div_two : Real.arcsin (Real.sqrt 3 / 2) = Real.pi / 3 := by
  have h1 : -(Real.pi / 2) ≤ Real.pi / 3 := by linarith [Real.pi_pos]
  have h2 : Real.pi / 3 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [← Real.sin_pi_div_three]
  exact Real.arcsin_sin h1 h2

private lemma sqrt_three_div_two_le_abs_div_norm_of_re_pos {z : ℂ} (hre : 0 < z.re)
    (hsec : 3 * z.re ^ 2 ≤ z.im ^ 2) :
    Real.sqrt 3 / 2 ≤ |z.im / ‖z‖| := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hre
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hbound : 3 * ‖z‖ ^ 2 ≤ 4 * z.im ^ 2 := by linarith
  have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ (z.im / ‖z‖) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), div_pow,
      div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hnorm_pos)]
    linarith
  have habs_sq : |Real.sqrt 3 / 2| ≤ |z.im / ‖z‖| := sq_le_sq.mp hsq
  rwa [abs_of_pos (by positivity : 0 < Real.sqrt 3 / 2)] at habs_sq

private lemma abs_div_norm_lt_sqrt_three_div_two_of_re_pos {z : ℂ} (hre : 0 < z.re)
    (hsec : z.im ^ 2 < 3 * z.re ^ 2) :
    |z.im / ‖z‖| < Real.sqrt 3 / 2 := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hre
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hbound : 4 * z.im ^ 2 < 3 * ‖z‖ ^ 2 := by linarith
  have hsq : (z.im / ‖z‖) ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      div_lt_div_iff₀ (sq_pos_of_pos hnorm_pos) (by norm_num)]
    linarith
  have habs_sq : |z.im / ‖z‖| < |Real.sqrt 3 / 2| := sq_lt_sq.mp hsq
  rwa [abs_of_pos (by positivity : 0 < Real.sqrt 3 / 2)] at habs_sq

private lemma pi_div_three_le_abs_arg_of_re_pos {z : ℂ} (hre : 0 < z.re)
    (hsec : 3 * z.re ^ 2 ≤ z.im ^ 2) :
    Real.pi / 3 ≤ |Complex.arg z| := by
  rw [Complex.arg_of_re_nonneg hre.le]
  have hratio := sqrt_three_div_two_le_abs_div_norm_of_re_pos hre hsec
  rcases le_abs.mp hratio with hpos | hneg
  · have hle : Real.pi / 3 ≤ Real.arcsin (z.im / ‖z‖) := by
      rw [← arcsin_sqrt_three_div_two]
      exact Real.arcsin_le_arcsin hpos
    exact hle.trans (le_abs_self _)
  · have hle : Real.arcsin (z.im / ‖z‖) ≤ -(Real.pi / 3) := by
      rw [← arcsin_sqrt_three_div_two, ← Real.arcsin_neg]
      exact Real.arcsin_le_arcsin (by linarith)
    exact le_abs.mpr (Or.inr (by linarith))

private lemma abs_arg_lt_pi_div_three_of_re_pos {z : ℂ} (hre : 0 < z.re)
    (hsec : z.im ^ 2 < 3 * z.re ^ 2) :
    |Complex.arg z| < Real.pi / 3 := by
  rw [Complex.arg_of_re_nonneg hre.le]
  have hnpos : 0 < ‖z‖ := norm_pos_iff.mpr (fun h ↦ by simp [h] at hre)
  have hratio := abs_div_norm_lt_sqrt_three_div_two_of_re_pos hre hsec
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hratio
  have hneg1 : -1 ≤ z.im / ‖z‖ := by
    rw [le_div_iff₀ hnpos]
    linarith [neg_abs_le z.im, Complex.abs_im_le_norm z]
  have hpos1 : z.im / ‖z‖ ≤ 1 := by
    rw [div_le_one hnpos]
    exact (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
  have h1 : Real.arcsin (z.im / ‖z‖) < Real.pi / 3 := by
    rw [← arcsin_sqrt_three_div_two]
    exact Real.arcsin_lt_arcsin hneg1 hhi (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  have h2 : -(Real.pi / 3) < Real.arcsin (z.im / ‖z‖) := by
    rw [← arcsin_sqrt_three_div_two, ← Real.arcsin_neg]
    exact Real.arcsin_lt_arcsin
      (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]) hlo hpos1
  exact abs_lt.mpr ⟨h2, h1⟩

end ComplexArgSector

/-! ### 2. Matignon Sectorial Stability for Real Matrices (`ODE`) -/

namespace ODE

section MatignonMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Matignon's fractional spectral stability condition**: a real square matrix `M` is
Matignon-stable of order `α` if every complex eigenvalue `z` of `M` satisfies
`α * π / 2 < |arg z|`. -/
def IsMatignonStable (α : ℝ) (M : Matrix ι ι ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → α * Real.pi / 2 < |Complex.arg z|

/-- Definitional unfolding of `ODE.IsMatignonStable`. -/
theorem isMatignonStable_def (α : ℝ) (M : Matrix ι ι ℝ) :
    IsMatignonStable α M =
      (∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → α * Real.pi / 2 < |Complex.arg z|) := rfl

/-- Equational characterization of `ODE.IsMatignonStable`. -/
@[simp, grind =]
theorem isMatignonStable_iff {α : ℝ} {M : Matrix ι ι ℝ} :
    IsMatignonStable α M ↔
      ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → α * Real.pi / 2 < |Complex.arg z| :=
  Iff.rfl

private lemma scalar_eq_smul_one (z : ℂ) :
    Matrix.scalar ι z = z • (1 : Matrix ι ι ℂ) := by
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

/-- Eigenvector characterization of `ODE.IsMatignonStable` over `ℂ`. -/
theorem isMatignonStable_iff_forall_eigenvector {α : ℝ} {M : Matrix ι ι ℝ} :
    IsMatignonStable α M ↔
      ∀ (z : ℂ) (v : ι → ℂ), v ≠ 0 → M.map (algebraMap ℝ ℂ) *ᵥ v = z • v →
        α * Real.pi / 2 < |Complex.arg z| := by
  constructor
  · intro hM z v hv hmv
    apply hM z
    have hsub : (M.map (algebraMap ℝ ℂ) - z • (1 : Matrix ι ι ℂ)) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, hmv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    have hdet0 : (M.map (algebraMap ℝ ℂ) - z • (1 : Matrix ι ι ℂ)).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hsub⟩
    have hchar : (M.map (algebraMap ℝ ℂ)).charpoly.eval z = 0 := by
      rw [Matrix.eval_charpoly, scalar_eq_smul_one, ← neg_sub, Matrix.det_neg, hdet0, mul_zero]
    rwa [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map]
  · intro heig z hz
    have heval : (M.map (algebraMap ℝ ℂ)).charpoly.eval z = 0 := by
      rwa [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map] at hz
    have hdet0 : (z • (1 : Matrix ι ι ℂ) - M.map (algebraMap ℝ ℂ)).det = 0 := by
      rw [← scalar_eq_smul_one, ← Matrix.eval_charpoly]
      exact heval
    obtain ⟨v, hv, hsub⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hmv : M.map (algebraMap ℝ ℂ) *ᵥ v = z • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
      exact hsub.symm
    exact heig z v hv hmv

/-- Every Hurwitz-stable real matrix is Matignon-stable for every fractional order `α ≤ 1`. -/
theorem isMatignonStable_of_isHurwitzStable {M : Matrix ι ι ℝ}
    (hM : M.IsHurwitzStable) {α : ℝ} (hα : α ≤ 1) :
    IsMatignonStable α M := by
  intro z hz
  have hre : z.re < 0 := Matrix.isHurwitzStable_iff.mp hM z hz
  have hpi2 : Real.pi / 2 < |Complex.arg z| := pi_div_two_lt_abs_arg_of_re_neg hre
  have hαle : α * Real.pi / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  exact lt_of_le_of_lt hαle hpi2

/-- A `2 × 2` real matrix with `M.trace < 0` and `0 < M.det` is Matignon-stable for every
fractional order `α ≤ 1`. -/
theorem isMatignonStable_fin_two_of_trace_neg_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace < 0) (hdet : 0 < M.det) {α : ℝ} (hα : α ≤ 1) :
    IsMatignonStable α M :=
  isMatignonStable_of_isHurwitzStable ((Matrix.isHurwitzStable_fin_two_iff M).mpr ⟨htr, hdet⟩) hα

/-- Any real matrix with a nonnegative real eigenvalue `r ≥ 0` fails Matignon stability for every
order `α ≥ 0`. -/
theorem not_isMatignonStable_of_nonneg_eigenvalue {M : Matrix ι ι ℝ} {r α : ℝ}
    (hr : 0 ≤ r) (hα : 0 ≤ α) (heig : Polynomial.aeval (r : ℂ) M.charpoly = 0) :
    ¬ IsMatignonStable α M := by
  intro hM
  have hgt := hM (r : ℂ) heig
  rw [abs_arg_ofReal_of_nonneg hr] at hgt
  have hnn : 0 ≤ α * Real.pi / 2 := by positivity
  linarith

/-- Explicit criterion for `2 × 2` upper-triangular real matrices (`M 1 0 = 0`) with `M 0 0 < 0`
and `0 < α ≤ 1`: `IsMatignonStable α M ↔ M 1 1 < 0`. -/
theorem isMatignonStable_upper_tri_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h10 : M 1 0 = 0) (h00 : M 0 0 < 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsMatignonStable α M ↔ M 1 1 < 0 := by
  constructor
  · intro hM
    by_contra hge
    push Not at hge
    have heig : Polynomial.aeval ((M 1 1 : ℝ) : ℂ) M.charpoly = 0 := by
      rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
        Matrix.det_fin_two]
      simp [Matrix.scalar_apply, h10]
    exact not_isMatignonStable_of_nonneg_eigenvalue hge hα0.le heig hM
  · intro h11
    apply isMatignonStable_fin_two_of_trace_neg_det_pos _ _ hα1
    · rw [Matrix.trace_fin_two]; linarith
    · rw [Matrix.det_fin_two, h10]; nlinarith

/-- Explicit criterion for `3 × 3` matrices with `M 1 0 = 0`, `M 1 2 = 0`, `M 2 0 = 0`,
`M 0 0 < 0`, `M 2 2 < 0`, and `0 < α ≤ 1`: `IsMatignonStable α M ↔ M 1 1 < 0`. -/
theorem isMatignonStable_block_tri_fin_three_iff {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : M 1 0 = 0) (h12 : M 1 2 = 0) (h20 : M 2 0 = 0)
    (h00 : M 0 0 < 0) (h22 : M 2 2 < 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsMatignonStable α M ↔ M 1 1 < 0 := by
  have haeval (z : ℂ) :
      Polynomial.aeval z M.charpoly =
        (z - (M 0 0 : ℂ)) * (z - (M 1 1 : ℂ)) * (z - (M 2 2 : ℂ)) := by
    rw [Matrix.aeval_charpoly_fin_three, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three, h10, h12, h20]
    simp only [map_add, map_mul, zero_mul, mul_zero, sub_zero, add_zero]
    change z ^ 3 - ((M 0 0 : ℂ) + (M 1 1 : ℂ) + (M 2 2 : ℂ)) * z ^ 2 +
        ((M 0 0 : ℂ) * (M 1 1 : ℂ) + (M 0 0 : ℂ) * (M 2 2 : ℂ) +
          (M 1 1 : ℂ) * (M 2 2 : ℂ)) * z -
        (M 0 0 : ℂ) * (M 1 1 : ℂ) * (M 2 2 : ℂ) =
      (z - (M 0 0 : ℂ)) * (z - (M 1 1 : ℂ)) * (z - (M 2 2 : ℂ))
    ring
  constructor
  · intro hM
    by_contra hge
    push Not at hge
    have heig : Polynomial.aeval ((M 1 1 : ℝ) : ℂ) M.charpoly = 0 := by
      rw [haeval]; simp
    exact not_isMatignonStable_of_nonneg_eigenvalue hge hα0.le heig hM
  · intro h11 z hz
    rw [haeval, mul_eq_zero, mul_eq_zero] at hz
    have hpi : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
    have hαle : α * Real.pi / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    rcases hz with (h0 | h1) | h2
    · rw [sub_eq_zero.mp h0, abs_arg_ofReal_of_neg h00]; linarith
    · rw [sub_eq_zero.mp h1, abs_arg_ofReal_of_neg h11]; linarith
    · rw [sub_eq_zero.mp h2, abs_arg_ofReal_of_neg h22]; linarith

end MatignonMatrix

end ODE

/-! ### 3. Monic Cubic Discriminant and Ahmed--El-Sayed--El-Saka Fractional Criteria -/

namespace Polynomial

section MonicCubicDiscriminant

variable {R : Type*} [CommRing R]

/-- The **discriminant of a monic cubic polynomial** `x ^ 3 + w₁ * x ^ 2 + w₂ * x + w₃` over a
commutative ring `R`, given by
`18 * w₁ * w₂ * w₃ + (w₁ * w₂) ^ 2 - 4 * w₃ * w₁ ^ 3 - 4 * w₂ ^ 3 - 27 * w₃ ^ 2`. -/
def monicCubicDiscriminant (w₁ w₂ w₃ : R) : R :=
  18 * w₁ * w₂ * w₃ + (w₁ * w₂) ^ 2 - 4 * w₃ * w₁ ^ 3 - 4 * w₂ ^ 3 - 27 * w₃ ^ 2

/-- Definitional unfolding of `Polynomial.monicCubicDiscriminant`. -/
theorem monicCubicDiscriminant_def (w₁ w₂ w₃ : R) :
    monicCubicDiscriminant w₁ w₂ w₃ =
      18 * w₁ * w₂ * w₃ + (w₁ * w₂) ^ 2 - 4 * w₃ * w₁ ^ 3 - 4 * w₂ ^ 3 - 27 * w₃ ^ 2 := rfl

/-- The `5 × 5` Sylvester resultant matrix of `x ^ 3 + w₁ * x ^ 2 + w₂ * x + w₃` and its
derivative `3 * x ^ 2 + 2 * w₁ * x + w₂`. -/
def sylvesterMatrixMonicCubic (w₁ w₂ w₃ : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => w₁ | 0, 2 => w₂ | 0, 3 => w₃
    | 1, 1 => 1 | 1, 2 => w₁ | 1, 3 => w₂ | 1, 4 => w₃
    | 2, 0 => 3 | 2, 1 => 2 * w₁ | 2, 2 => w₂
    | 3, 1 => 3 | 3, 2 => 2 * w₁ | 3, 3 => w₂
    | 4, 2 => 3 | 4, 3 => 2 * w₁ | 4, 4 => w₂
    | _, _ => 0

private lemma det_fin_four (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
        A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
        A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 1 0 * (A 0 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
        A 0 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
        A 0 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) +
      A 2 0 * (A 0 1 * (A 1 2 * A 3 3 - A 1 3 * A 3 2) -
        A 0 2 * (A 1 1 * A 3 3 - A 1 3 * A 3 1) +
        A 0 3 * (A 1 1 * A 3 2 - A 1 2 * A 3 1)) -
      A 3 0 * (A 0 1 * (A 1 2 * A 2 3 - A 1 3 * A 2 2) -
        A 0 2 * (A 1 1 * A 2 3 - A 1 3 * A 2 1) +
        A 0 3 * (A 1 1 * A 2 2 - A 1 2 * A 2 1)) := by
  have hs0 : (-1 : R) ^ ((0 : Fin 4) : ℕ) = 1 := pow_zero _
  have hs1 : (-1 : R) ^ (((0 : Fin 3).succ : Fin 4) : ℕ) = -1 := pow_one _
  have hs2 : (-1 : R) ^ (((0 : Fin 2).succ.succ : Fin 4) : ℕ) = 1 := by
    change (-1 : R) ^ 2 = 1; ring
  have hs3 : (-1 : R) ^ (((0 : Fin 1).succ.succ.succ : Fin 4) : ℕ) = -1 := by
    change (-1 : R) ^ 3 = -1; ring
  have hi0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
  have hi1 : (Fin.succ (0 : Fin 2)).succ = (2 : Fin 4) := rfl
  have hi2 : (Fin.succ (0 : Fin 1)).succ.succ = (3 : Fin 4) := rfl
  have hi3 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
  have hi4 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have ha10 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = (0 : Fin 4) := rfl
  have ha11 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = (2 : Fin 4) := rfl
  have ha12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := rfl
  have ha20 : Fin.succAbove (2 : Fin 4) (0 : Fin 3) = (0 : Fin 4) := rfl
  have ha21 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = (1 : Fin 4) := rfl
  have ha22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := rfl
  have ha30 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = (0 : Fin 4) := rfl
  have ha31 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = (1 : Fin 4) := rfl
  have ha32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = (2 : Fin 4) := rfl
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  simp only [Fin.succAbove_zero, Matrix.det_fin_three, Matrix.submatrix_apply]
  rw [hs0, hs1, hs2, hs3, hi0, hi1, hi2, hi3, hi4,
    ha10, ha11, ha12, ha20, ha21, ha22, ha30, ha31, ha32]
  ring

/-- The determinant of the `5 × 5` Sylvester matrix of `x ^ 3 + w₁ * x ^ 2 + w₂ * x + w₃` equals
`-Polynomial.monicCubicDiscriminant w₁ w₂ w₃` (since `(-1) ^ (3 * 2 / 2) = -1`). -/
theorem det_sylvesterMatrixMonicCubic_eq (w₁ w₂ w₃ : R) :
    (sylvesterMatrixMonicCubic w₁ w₂ w₃).det = -monicCubicDiscriminant w₁ w₂ w₃ := by
  have he1 : sylvesterMatrixMonicCubic w₁ w₂ w₃ ((0 : Fin 4).succ) 0 = 0 := rfl
  have he3 : sylvesterMatrixMonicCubic w₁ w₂ w₃ ((0 : Fin 2).succ.succ.succ) 0 = 0 := rfl
  have he4 : sylvesterMatrixMonicCubic w₁ w₂ w₃ ((0 : Fin 1).succ.succ.succ.succ) 0 = 0 := rfl
  have hs0 : (-1 : R) ^ ((0 : Fin 5) : ℕ) = 1 := pow_zero _
  have hs2 : (-1 : R) ^ (((0 : Fin 3).succ.succ : Fin 5) : ℕ) = 1 := by
    change (-1 : R) ^ 2 = 1; ring
  have hf0 : Fin.succ (0 : Fin 4) = (1 : Fin 5) := rfl
  have hf1 : Fin.succ (1 : Fin 4) = (2 : Fin 5) := rfl
  have hf2 : Fin.succ (2 : Fin 4) = (3 : Fin 5) := rfl
  have hf3 : Fin.succ (3 : Fin 4) = (4 : Fin 5) := rfl
  have hf2' : (Fin.succ (0 : Fin 3)).succ = (2 : Fin 5) := rfl
  have hg0 : Fin.succAbove (2 : Fin 5) (0 : Fin 4) = (0 : Fin 5) := rfl
  have hg1 : Fin.succAbove (2 : Fin 5) (1 : Fin 4) = (1 : Fin 5) := rfl
  have hg2 : Fin.succAbove (2 : Fin 5) (2 : Fin 4) = (3 : Fin 5) := rfl
  have hg3 : Fin.succAbove (2 : Fin 5) (3 : Fin 4) = (4 : Fin 5) := rfl
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.succAbove_zero, he1, he3, he4, zero_mul, mul_zero, add_zero]
  rw [hs0, hs2, det_fin_four, det_fin_four, monicCubicDiscriminant_def]
  simp only [Matrix.submatrix_apply]
  rw [hf0, hf1, hf2, hf3, hf2', hg0, hg1, hg2, hg3]
  dsimp only [sylvesterMatrixMonicCubic, Matrix.of_apply]
  simp only [zero_mul, mul_zero, add_zero, sub_zero, zero_sub, one_mul, mul_one]
  ring

/-- Factorization of `Polynomial.monicCubicDiscriminant` when the monic cubic factors over `R` as
`(z + s) * (z ^ 2 - 2 * x * z + (x ^ 2 + y ^ 2))`. -/
theorem monicCubicDiscriminant_of_real_and_complex_roots (s x y : R) :
    monicCubicDiscriminant (s - 2 * x) (x ^ 2 + y ^ 2 - 2 * s * x) (s * (x ^ 2 + y ^ 2)) =
      -4 * y ^ 2 * ((s + x) ^ 2 + y ^ 2) ^ 2 := by
  rw [monicCubicDiscriminant_def]
  ring

end MonicCubicDiscriminant

section AhmedCubicFractional

/-- If a real monic cubic `z ^ 3 + w₁ * z ^ 2 + w₂ * z + w₃` has strictly negative discriminant,
then it factors with a real root `-s` and a pair of non-real complex conjugate roots `x ± i * y`
(`y ≠ 0`). -/
theorem exists_nonreal_root_of_monicCubicDiscriminant_neg {w₁ w₂ w₃ : ℝ}
    (hdisc : monicCubicDiscriminant w₁ w₂ w₃ < 0) :
    ∃ s x y : ℝ, y ≠ 0 ∧
      w₁ = s - 2 * x ∧
      w₂ = x ^ 2 + y ^ 2 - 2 * s * x ∧
      w₃ = s * (x ^ 2 + y ^ 2) := by
  obtain ⟨r, hr⟩ := Polynomial.exists_real_root_of_cubic w₁ w₂ w₃
  set s : ℝ := -r
  set p : ℝ := w₁ + r
  set q : ℝ := w₂ + r * (w₁ + r)
  set x : ℝ := -p / 2
  have hw₁ : w₁ = s - 2 * x := by dsimp [s, p, x]; ring
  have hw₂ : w₂ = q - 2 * s * x := by dsimp [s, p, q, x]; ring
  have hw₃ : w₃ = s * q := by dsimp [s, q]; linear_combination hr
  have hquad_disc : p ^ 2 - 4 * q < 0 := by
    by_contra hge
    push Not at hge
    have hw₁' : w₁ = s + p := by dsimp [s, p]; ring
    have hw₂' : w₂ = q + s * p := by dsimp [s, p, q]; ring
    have hnonneg : 0 ≤ monicCubicDiscriminant w₁ w₂ w₃ := by
      rw [monicCubicDiscriminant_def, hw₁', hw₂', hw₃]
      have hid : 18 * (s + p) * (q + s * p) * (s * q) + ((s + p) * (q + s * p)) ^ 2 -
          4 * (s * q) * (s + p) ^ 3 - 4 * (q + s * p) ^ 3 - 27 * (s * q) ^ 2 =
          (p ^ 2 - 4 * q) * (s ^ 2 - s * p + q) ^ 2 := by ring
      rw [hid]
      exact mul_nonneg hge (sq_nonneg _)
    linarith
  set y : ℝ := Real.sqrt (4 * q - p ^ 2) / 2
  have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
  have hxy : x ^ 2 + y ^ 2 = q := by
    dsimp [x, y]
    rw [div_pow, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 4 * q - p ^ 2)]
    ring
  refine ⟨s, x, y, hy_pos.ne', hw₁, ?_, ?_⟩
  · rw [hw₂, hxy]
  · rw [hw₃, hxy]

private lemma cubic_factor_sxy (s x y : ℝ) (z : ℂ) :
    z ^ 3 + ((s - 2 * x : ℝ) : ℂ) * z ^ 2 + ((x ^ 2 + y ^ 2 - 2 * s * x : ℝ) : ℂ) * z +
      ((s * (x ^ 2 + y ^ 2) : ℝ) : ℂ) =
      (z + (s : ℂ)) * (z - (⟨x, y⟩ : ℂ)) * (z - (⟨x, -y⟩ : ℂ)) := by
  have h1 : (⟨x, y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have h2 : (⟨x, -y⟩ : ℂ) = (x : ℂ) - (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h1, h2]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  linear_combination ((z + (s : ℂ)) * (y : ℂ) ^ 2) * Complex.I_sq

/-- **Ahmed--El-Sayed--El-Saka cubic fractional stability (Routh--Hurwitz regime)**: if
`0 < w₁`, `0 < w₃`, and `w₃ < w₁ * w₂`, then for every fractional order `α ≤ 1`, all complex
roots `z` of `z ^ 3 + w₁ * z ^ 2 + w₂ * z + w₃ = 0` satisfy `α * π / 2 < |arg z|`. -/
theorem forall_abs_arg_gt_of_cubic_routhHurwitz {w₁ w₂ w₃ α : ℝ}
    (hw₁ : 0 < w₁) (hw₃ : 0 < w₃) (hprod : w₃ < w₁ * w₂) (hα : α ≤ 1) :
    ∀ z : ℂ, z ^ 3 + (w₁ : ℂ) * z ^ 2 + (w₂ : ℂ) * z + (w₃ : ℂ) = 0 →
      α * Real.pi / 2 < |Complex.arg z| := by
  intro z hz
  have hre : z.re < 0 :=
    (Polynomial.forall_re_neg_of_cubic_iff_minimal w₁ w₂ w₃).mpr ⟨hw₁, hw₃, hprod⟩ z hz
  have hpi2 : Real.pi / 2 < |Complex.arg z| := pi_div_two_lt_abs_arg_of_re_neg hre
  have hαle : α * Real.pi / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  exact lt_of_le_of_lt hαle hpi2

/-- **Ahmed--El-Sayed--El-Saka cubic fractional stability (`D(q) < 0`, non-negative
coefficients)**: if `monicCubicDiscriminant w₁ w₂ w₃ < 0`, `0 ≤ w₁`, `0 ≤ w₂`, `0 < w₃`, and
`α < 2 / 3`, then every complex root `z` of `z ^ 3 + w₁ * z ^ 2 + w₂ * z + w₃ = 0` satisfies
`α * π / 2 < |arg z|`. -/
theorem forall_abs_arg_gt_of_cubic_discriminant_neg_nonneg {w₁ w₂ w₃ α : ℝ}
    (hdisc : monicCubicDiscriminant w₁ w₂ w₃ < 0)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 < w₃) (hα : α < 2 / 3) :
    ∀ z : ℂ, z ^ 3 + (w₁ : ℂ) * z ^ 2 + (w₂ : ℂ) * z + (w₃ : ℂ) = 0 →
      α * Real.pi / 2 < |Complex.arg z| := by
  obtain ⟨s, x, y, hy0, rfl, rfl, rfl⟩ := exists_nonreal_root_of_monicCubicDiscriminant_neg hdisc
  have hxy_pos : 0 < x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy0]
  have hs_pos : 0 < s := pos_of_mul_pos_left hw₃ hxy_pos.le
  have hα_lt : α * Real.pi / 2 < Real.pi / 3 := by nlinarith [Real.pi_pos]
  have hpi_gt : Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
  have harg_c : Real.pi / 3 ≤ |Complex.arg (⟨x, y⟩ : ℂ)| := by
    rcases le_or_gt x 0 with hx_le | hx_pos
    · rcases eq_or_lt_of_le hx_le with rfl | hx_neg
      · rw [abs_arg_eq_pi_div_two_of_re_zero rfl (fun h ↦ hy0 (congrArg Complex.im h))]
        linarith [Real.pi_pos]
      · exact le_of_lt ((by linarith [Real.pi_pos] : Real.pi / 3 < Real.pi / 2).trans
          (pi_div_two_lt_abs_arg_of_re_neg hx_neg))
    · apply pi_div_three_le_abs_arg_of_re_pos hx_pos
      have h2x_le_s : 2 * x ≤ s := by linarith
      have h4x2 : 4 * x ^ 2 ≤ 2 * s * x := by nlinarith
      linarith
  intro z hz
  rw [cubic_factor_sxy, mul_eq_zero, mul_eq_zero] at hz
  rcases hz with (h1 | h2) | h3
  · have hzr : z = ((-s : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg]; exact eq_neg_of_add_eq_zero_left h1
    rw [hzr, abs_arg_ofReal_of_neg (neg_lt_zero.mpr hs_pos)]
    linarith
  · rw [sub_eq_zero.mp h2]
    exact lt_of_lt_of_le hα_lt harg_c
  · have hzconj : z = starRingEnd ℂ (⟨x, y⟩ : ℂ) := by
      rw [sub_eq_zero.mp h3]; apply Complex.ext <;> simp
    rw [hzconj, Complex.arg_conj]
    split_ifs with hpi
    · exact absurd (Complex.arg_eq_pi_iff.mp hpi).2 hy0
    · rw [abs_neg]; exact lt_of_lt_of_le hα_lt harg_c

/-- **Ahmed--El-Sayed--El-Saka cubic fractional instability (`D(q) < 0`, `w₁ < 0`, `w₂ < 0`,
`α > 2 / 3`)**: if `monicCubicDiscriminant w₁ w₂ w₃ < 0`, `w₁ < 0`, `w₂ < 0`, and `2 / 3 < α`,
then there exists a complex root `z` of `z ^ 3 + w₁ * z ^ 2 + w₂ * z + w₃ = 0` with
`|arg z| < α * π / 2`. -/
theorem exists_abs_arg_lt_of_cubic_discriminant_neg_neg {w₁ w₂ w₃ α : ℝ}
    (hdisc : monicCubicDiscriminant w₁ w₂ w₃ < 0)
    (hw₁ : w₁ < 0) (hw₂ : w₂ < 0) (hα : 2 / 3 < α) :
    ∃ z : ℂ, z ^ 3 + (w₁ : ℂ) * z ^ 2 + (w₂ : ℂ) * z + (w₃ : ℂ) = 0 ∧
      |Complex.arg z| < α * Real.pi / 2 := by
  obtain ⟨s, x, y, hy0, rfl, rfl, rfl⟩ := exists_nonreal_root_of_monicCubicDiscriminant_neg hdisc
  have hα_gt : Real.pi / 3 < α * Real.pi / 2 := by nlinarith [Real.pi_pos]
  rcases le_or_gt s 0 with hs_le | hs_pos
  · refine ⟨((-s : ℝ) : ℂ), ?_, ?_⟩
    · rw [cubic_factor_sxy, Complex.ofReal_neg, neg_add_cancel, zero_mul, zero_mul]
    · rw [abs_arg_ofReal_of_nonneg (neg_nonneg.mpr hs_le)]
      linarith [Real.pi_pos]
  · have h2x_gt : s < 2 * x := by linarith
    have hx_pos : 0 < x := by linarith
    have h4x2 : 2 * s * x < 4 * x ^ 2 := by nlinarith
    have hy2 : y ^ 2 < 3 * x ^ 2 := by linarith
    refine ⟨(⟨x, y⟩ : ℂ), ?_, ?_⟩
    · rw [cubic_factor_sxy, sub_self, mul_zero, zero_mul]
    · exact (abs_arg_lt_pi_div_three_of_re_pos hx_pos hy2).trans hα_gt

/-- **Ahmed--El-Sayed--El-Saka cubic Hopf-boundary fractional stability (`w₁ w₂ = w₃`,
`α < 1`)**: if `0 < w₁`, `0 < w₂`, `w₁ * w₂ = w₃`, and `α < 1`, then every complex root `z` of
`z ^ 3 + w₁ * z ^ 2 + w₂ * z + w₃ = 0` satisfies `α * π / 2 < |arg z|`. -/
theorem forall_abs_arg_gt_of_cubic_hopf_boundary {w₁ w₂ w₃ α : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hhopf : w₁ * w₂ = w₃) (hα : α < 1) :
    ∀ z : ℂ, z ^ 3 + (w₁ : ℂ) * z ^ 2 + (w₂ : ℂ) * z + (w₃ : ℂ) = 0 →
      α * Real.pi / 2 < |Complex.arg z| := by
  have hy_pos : 0 < Real.sqrt w₂ := Real.sqrt_pos.mpr hw₂
  have hy_sq : Real.sqrt w₂ ^ 2 = w₂ := Real.sq_sqrt hw₂.le
  have hα_lt : α * Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hpi_gt : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  intro z hz
  have hfac : z ^ 3 + (w₁ : ℂ) * z ^ 2 + (w₂ : ℂ) * z + (w₃ : ℂ) =
      (z + (w₁ : ℂ)) * (z - (⟨0, Real.sqrt w₂⟩ : ℂ)) * (z - (⟨0, -Real.sqrt w₂⟩ : ℂ)) := by
    have h := cubic_factor_sxy w₁ 0 (Real.sqrt w₂) z
    simpa only [sub_zero, zero_pow (by decide : 2 ≠ 0), zero_add, mul_zero, hy_sq, hhopf] using h
  rw [hfac, mul_eq_zero, mul_eq_zero] at hz
  rcases hz with (h1 | h2) | h3
  · have hzr : z = ((-w₁ : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg]; exact eq_neg_of_add_eq_zero_left h1
    rw [hzr, abs_arg_ofReal_of_neg (neg_lt_zero.mpr hw₁)]
    linarith
  · rw [sub_eq_zero.mp h2, abs_arg_eq_pi_div_two_of_re_zero rfl
      (fun h ↦ hy_pos.ne' (congrArg Complex.im h))]
    exact hα_lt
  · rw [sub_eq_zero.mp h3, abs_arg_eq_pi_div_two_of_re_zero rfl
      (fun h ↦ (neg_lt_zero.mpr hy_pos).ne (congrArg Complex.im h))]
    exact hα_lt

/-- Sharpness of `α < 1` on the cubic Hopf boundary: at `α = 1`, when `0 < w₂` and
`w₁ * w₂ = w₃`, the purely imaginary root `i * √w₂` satisfies `|arg z| = 1 * π / 2`. -/
theorem not_forall_abs_arg_gt_of_cubic_hopf_boundary_one {w₁ w₂ w₃ : ℝ}
    (hw₂ : 0 < w₂) (hhopf : w₁ * w₂ = w₃) :
    ¬ ∀ z : ℂ, z ^ 3 + (w₁ : ℂ) * z ^ 2 + (w₂ : ℂ) * z + (w₃ : ℂ) = 0 →
      (1 : ℝ) * Real.pi / 2 < |Complex.arg z| := by
  intro hall
  obtain ⟨z, hre, him, hroot⟩ :=
    Polynomial.exists_purelyImaginary_root_of_cubic_hopf hw₂ hhopf.symm
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at him
  have hgt := hall z hroot
  rw [abs_arg_eq_pi_div_two_of_re_zero hre hz0, one_mul] at hgt
  exact lt_irrefl _ hgt

/-- **Necessity of `0 < w₃` for cubic fractional stability**: for any `α ≥ 0`, if every complex
root `z` of `z ^ 3 + w₁ * z ^ 2 + w₂ * z + w₃ = 0` satisfies `α * π / 2 < |arg z|`, then
`0 < w₃`. -/
theorem pos_of_forall_abs_arg_gt_cubic {w₁ w₂ w₃ α : ℝ} (hα : 0 ≤ α)
    (hall : ∀ z : ℂ, z ^ 3 + (w₁ : ℂ) * z ^ 2 + (w₂ : ℂ) * z + (w₃ : ℂ) = 0 →
      α * Real.pi / 2 < |Complex.arg z|) :
    0 < w₃ := by
  by_contra hle
  push Not at hle
  let f : ℝ → ℝ := fun t ↦ t ^ 3 + w₁ * t ^ 2 + w₂ * t + w₃
  have hf_cont : Continuous f := by fun_prop
  have hf0 : f 0 ≤ 0 := by simp [f, hle]
  let M : ℝ := 1 + |w₁| + |w₂| + |w₃|
  have hM1 : 1 ≤ M := by
    dsimp [M]
    linarith [abs_nonneg w₁, abs_nonneg w₂, abs_nonneg w₃]
  have hM0 : 0 ≤ M := by linarith
  have hfM : 0 ≤ f M := by
    have hw1 : -(|w₁| * M ^ 2) ≤ w₁ * M ^ 2 := by
      nlinarith [neg_abs_le w₁, sq_nonneg M]
    have hw2 : -(|w₂| * M) ≤ w₂ * M := by
      nlinarith [neg_abs_le w₂, hM0]
    have hw3 : -|w₃| ≤ w₃ := neg_abs_le w₃
    have hM2 : M ^ 2 ≤ M ^ 3 := by nlinarith [sq_nonneg M]
    have hM1' : M ≤ M ^ 2 := by nlinarith
    have hM3 : 1 ≤ M ^ 3 := by nlinarith
    have h1 : |w₁| * M ^ 2 ≤ |w₁| * M ^ 3 := mul_le_mul_of_nonneg_left hM2 (abs_nonneg w₁)
    have h2 : |w₂| * M ≤ |w₂| * M ^ 3 :=
      mul_le_mul_of_nonneg_left (hM1'.trans hM2) (abs_nonneg w₂)
    have h3 : |w₃| ≤ |w₃| * M ^ 3 := by nlinarith [abs_nonneg w₃]
    have hsum : M * M ^ 3 = (1 + |w₁| + |w₂| + |w₃|) * M ^ 3 := rfl
    dsimp [f]
    nlinarith [sq_nonneg M]
  obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hM0 hf_cont.continuousOn ⟨hf0, hfM⟩
  have hrC : (r : ℂ) ^ 3 + (w₁ : ℂ) * (r : ℂ) ^ 2 + (w₂ : ℂ) * (r : ℂ) + (w₃ : ℂ) = 0 := by
    exact_mod_cast hr0
  have hgt := hall (r : ℂ) hrC
  rw [abs_arg_ofReal_of_nonneg hr_mem.1] at hgt
  have hnn : 0 ≤ α * Real.pi / 2 := by positivity
  linarith

end AhmedCubicFractional

end Polynomial

/-! ### 4. `3 × 3` Matrix Fractional Stability Corollaries and Witnesses -/

namespace ODE

section MatrixFinThree

private lemma aeval_charpoly_fin_three_eq_cubic {M : Matrix (Fin 3) (Fin 3) ℝ} {w₁ w₂ w₃ : ℝ}
    (hchar : M.charpoly = X ^ 3 + C w₁ * X ^ 2 + C w₂ * X + C w₃) (z : ℂ) :
    Polynomial.aeval z M.charpoly =
      z ^ 3 + (w₁ : ℂ) * z ^ 2 + (w₂ : ℂ) * z + (w₃ : ℂ) := by
  rw [hchar]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

/-- `3 × 3` matrix Matignon stability in the Routh--Hurwitz regime (`0 < w₁`, `0 < w₃`,
`w₃ < w₁ * w₂`, `α ≤ 1`). -/
theorem isMatignonStable_fin_three_of_routhHurwitz {M : Matrix (Fin 3) (Fin 3) ℝ} {w₁ w₂ w₃ α : ℝ}
    (hchar : M.charpoly = X ^ 3 + C w₁ * X ^ 2 + C w₂ * X + C w₃)
    (hw₁ : 0 < w₁) (hw₃ : 0 < w₃) (hprod : w₃ < w₁ * w₂) (hα : α ≤ 1) :
    IsMatignonStable α M := by
  intro z hz
  rw [aeval_charpoly_fin_three_eq_cubic hchar] at hz
  exact Polynomial.forall_abs_arg_gt_of_cubic_routhHurwitz hw₁ hw₃ hprod hα z hz

/-- `3 × 3` matrix Matignon stability when `monicCubicDiscriminant w₁ w₂ w₃ < 0`, `0 ≤ w₁`,
`0 ≤ w₂`, `0 < w₃`, and `α < 2 / 3`. -/
theorem isMatignonStable_fin_three_of_discriminant_neg_nonneg {M : Matrix (Fin 3) (Fin 3) ℝ}
    {w₁ w₂ w₃ α : ℝ}
    (hchar : M.charpoly = X ^ 3 + C w₁ * X ^ 2 + C w₂ * X + C w₃)
    (hdisc : Polynomial.monicCubicDiscriminant w₁ w₂ w₃ < 0)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 < w₃) (hα : α < 2 / 3) :
    IsMatignonStable α M := by
  intro z hz
  rw [aeval_charpoly_fin_three_eq_cubic hchar] at hz
  exact Polynomial.forall_abs_arg_gt_of_cubic_discriminant_neg_nonneg
    hdisc hw₁ hw₂ hw₃ hα z hz

/-- `3 × 3` matrix Matignon instability when `monicCubicDiscriminant w₁ w₂ w₃ < 0`, `w₁ < 0`,
`w₂ < 0`, and `2 / 3 < α`. -/
theorem not_isMatignonStable_fin_three_of_discriminant_neg_neg {M : Matrix (Fin 3) (Fin 3) ℝ}
    {w₁ w₂ w₃ α : ℝ}
    (hchar : M.charpoly = X ^ 3 + C w₁ * X ^ 2 + C w₂ * X + C w₃)
    (hdisc : Polynomial.monicCubicDiscriminant w₁ w₂ w₃ < 0)
    (hw₁ : w₁ < 0) (hw₂ : w₂ < 0) (hα : 2 / 3 < α) :
    ¬ IsMatignonStable α M := by
  intro hM
  obtain ⟨z, hz, hlt⟩ :=
    Polynomial.exists_abs_arg_lt_of_cubic_discriminant_neg_neg hdisc hw₁ hw₂ hα
  have hgt := hM z ((aeval_charpoly_fin_three_eq_cubic hchar z).trans hz)
  linarith

/-- `3 × 3` matrix Matignon stability on the Hopf boundary (`0 < w₁`, `0 < w₂`, `w₁ * w₂ = w₃`)
for every fractional order `α < 1`. -/
theorem isMatignonStable_fin_three_of_hopf_boundary {M : Matrix (Fin 3) (Fin 3) ℝ}
    {w₁ w₂ w₃ α : ℝ}
    (hchar : M.charpoly = X ^ 3 + C w₁ * X ^ 2 + C w₂ * X + C w₃)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hhopf : w₁ * w₂ = w₃) (hα : α < 1) :
    IsMatignonStable α M := by
  intro z hz
  rw [aeval_charpoly_fin_three_eq_cubic hchar] at hz
  exact Polynomial.forall_abs_arg_gt_of_cubic_hopf_boundary hw₁ hw₂ hhopf hα z hz

/-- Necessary determinant condition (`M.det < 0`) for `3 × 3` matrix Matignon stability at any
fractional order `α ≥ 0`. -/
theorem neg_det_of_isMatignonStable_fin_three {M : Matrix (Fin 3) (Fin 3) ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hM : IsMatignonStable α M) :
    M.det < 0 := by
  have hchar : M.charpoly =
      X ^ 3 + C (-M.trace) * X ^ 2 + C (M.principalMinorSum 2) * X + C (-M.det) := by
    rw [Matrix.charpoly_fin_three, map_neg, map_neg]; ring
  have hw₃ : 0 < -M.det := Polynomial.pos_of_forall_abs_arg_gt_cubic hα fun z hz ↦
    hM z ((aeval_charpoly_fin_three_eq_cubic hchar z).trans hz)
  linarith

end MatrixFinThree

section Witnesses

/-- Positive `[Nontrivial]` witnesses for `ODE.IsMatignonStable` on `Matrix (Fin 3) (Fin 3) ℝ`:
1. A coupled non-Hurwitz oscillatory matrix (`w₁ = 0`, `w₂ = 0`, `w₃ = 8`, roots `-2, 1 ± i√3`)
   that is Matignon-stable at `α = 1 / 2 < 2 / 3`.
2. The Hopf-boundary block matrix (`w₁ = 1`, `w₂ = 1`, `w₃ = 1`, roots `-1, ±i`) that is
   Matignon-stable at `α = 9 / 10 < 1`. -/
theorem exists_isMatignonStable_witnesses :
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      ¬ M.IsHurwitzStable ∧ IsMatignonStable (1 / 2) M) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      ¬ M.IsHurwitzStable ∧ IsMatignonStable (9 / 10) M) := by
  let Mosc : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => 1 | 1, 2 => 1 | 2, 0 => -8 | _, _ => 0
  have hMosc_char : Mosc.charpoly = X ^ 3 + C 0 * X ^ 2 + C 0 * X + C 8 := by
    rw [Matrix.charpoly_fin_three, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
    norm_num [Mosc]
  let Mhopf : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -1 | 1, 2 => 1 | 2, 1 => -1 | _, _ => 0
  have hMhopf_char : Mhopf.charpoly = X ^ 3 + C 1 * X ^ 2 + C 1 * X + C 1 := by
    rw [Matrix.charpoly_fin_three, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
    norm_num [Mhopf]
  refine ⟨⟨Mosc, ?_, ?_⟩, ⟨Mhopf, ?_, ?_⟩⟩
  · rw [Matrix.isHurwitzStable_fin_three_iff_of_charpoly hMosc_char]; norm_num
  · exact isMatignonStable_fin_three_of_discriminant_neg_nonneg hMosc_char
      (by rw [Polynomial.monicCubicDiscriminant_def]; norm_num)
      le_rfl le_rfl (by norm_num) (by norm_num)
  · rw [Matrix.isHurwitzStable_fin_three_iff_of_charpoly hMhopf_char]; norm_num
  · exact isMatignonStable_fin_three_of_hopf_boundary hMhopf_char
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Sharpness negative witnesses isolating the `α = 2 / 3` and `α = 1` sector boundaries and the
`w₃ > 0` determinant sign condition. -/
theorem exists_not_isMatignonStable_sharpness :
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ, ¬ IsMatignonStable (3 / 4) M) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ, ¬ IsMatignonStable 1 M) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.det = 0 ∧ ¬ IsMatignonStable (1 / 2) M) := by
  let Minst : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => 1 | 1, 2 => 1 | 2, 0 => -370 | 2, 1 => 83 | 2, 2 => 2 | _, _ => 0
  have hMinst_char : Minst.charpoly = X ^ 3 + C (-2) * X ^ 2 + C (-83) * X + C 370 := by
    rw [Matrix.charpoly_fin_three, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
    norm_num [Minst]
    ring
  let Mhopf : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -1 | 1, 2 => 1 | 2, 1 => -1 | _, _ => 0
  have hMhopf_char : Mhopf.charpoly = X ^ 3 + C 1 * X ^ 2 + C 1 * X + C 1 := by
    rw [Matrix.charpoly_fin_three, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
    norm_num [Mhopf]
  let Mzero : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i ↦ if i = 2 then 0 else -1
  refine ⟨⟨Minst, ?_⟩, ⟨Mhopf, ?_⟩, ⟨Mzero, ?_, ?_⟩⟩
  · exact not_isMatignonStable_fin_three_of_discriminant_neg_neg hMinst_char
      (by rw [Polynomial.monicCubicDiscriminant_def]; norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · intro hM
    exact Polynomial.not_forall_abs_arg_gt_of_cubic_hopf_boundary_one
      (w₁ := 1) (w₂ := 1) (w₃ := 1) (by norm_num) (by norm_num) fun z hz ↦
      hM z ((aeval_charpoly_fin_three_eq_cubic hMhopf_char z).trans hz)
  · rw [Matrix.det_fin_three]; norm_num [Mzero]
  · intro hM
    have hdet := neg_det_of_isMatignonStable_fin_three (by norm_num) hM
    rw [Matrix.det_fin_three] at hdet; norm_num [Mzero] at hdet

end Witnesses

end ODE

end
