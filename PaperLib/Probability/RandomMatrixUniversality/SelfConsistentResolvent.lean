module

public import TauCeti.Analysis.Matrix.Resolvent.LeaveOneOut
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Quantitative Self-Consistent Semicircle Stability and Wigner Schur Residuals

Schur-complement leave-one-out formulas express each diagonal entry of `R(z) = (A - z • 1)⁻¹` via
the principal minor `A⁽ⁱ⁾`, whose normalized trace differs from `m_A(z)` by at most
`(card n * z.im)⁻¹`. This module proves semicircle discriminant and stability bounds, Hermitian
Schur trace interlacing and residual bounds, and fourth-moment variance bounds for off-diagonal
random quadratic forms.

## Main declarations

* `ProbabilityTheory.semicircleResidual`, `ProbabilityTheory.semicircleStabilityDenom`,
  `ProbabilityTheory.semicircleUnstableRoot`, `ProbabilityTheory.semicircleStabilityDenom_sq`,
  `ProbabilityTheory.norm_sub_resolventTransform_semicircleReal_le_div_im`,
  `ProbabilityTheory.norm_sub_resolventTransform_semicircleReal_le_two_mul_div`,
  `ProbabilityTheory.min_norm_sub_semicircleReal_roots_le_sqrt`: semicircle residual, discriminant,
  factorizations, and quantitative stability bounds.
* `Matrix.schurFluctuation`, `Matrix.IsHermitian.trace_inv_sub_smul_one_sub_minor`,
  `Matrix.IsHermitian.im_star_dotProduct_inv_sub_smul_one_mulVec`,
  `Matrix.IsHermitian.norm_trace_inv_sub_smul_one_sub_minor_le`,
  `Matrix.IsHermitian.semicircleResidual_normalized_trace_eq`,
  `Matrix.IsHermitian.norm_semicircleResidual_normalized_trace_le`: leave-one-out minor identities,
  quadratic Ward identity, Cauchy trace interlacing, and self-consistent residual bounds.
* `ProbabilityTheory.randomQuadForm`, `ProbabilityTheory.offDiagQuadForm`,
  `ProbabilityTheory.integral_randomQuadForm`, `ProbabilityTheory.integral_offDiagQuadForm`,
  `ProbabilityTheory.integral_norm_offDiagQuadForm_sq_le`: expectation and off-diagonal variance
  bounds for random quadratic forms.
-/

public section
noncomputable section
open Complex MeasureTheory TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory
/-! ### Semicircle quadratic residual and spectral stability -/
/-- Semicircle quadratic residual `v * (w * w) + (z - a) * w + 1` of centre `a` and variance `v`. -/
def semicircleResidual (a : ℝ) (v : ℝ≥0) (z w : ℂ) : ℂ := (v : ℂ) * (w * w) + (z - a) * w + 1

/-- Definitional expansion of `ProbabilityTheory.semicircleResidual`. -/
theorem semicircleResidual_def (a : ℝ) (v : ℝ≥0) (z w : ℂ) :
    semicircleResidual a v z w = (v : ℂ) * (w * w) + (z - a) * w + 1 := (rfl)

/-- At zero variance `v = 0`, `semicircleResidual a 0 z w` reduces to `(z - a) * w + 1`. -/
@[simp, grind =] theorem semicircleResidual_zero_var (a : ℝ) (z w : ℂ) :
    semicircleResidual a 0 z w = (z - a) * w + 1 := by simp [semicircleResidual_def]

/-- At `w = 0`, `semicircleResidual a v z 0` evaluates to `1`. -/
@[simp, grind =] theorem semicircleResidual_zero_right (a : ℝ) (v : ℝ≥0) (z : ℂ) :
    semicircleResidual a v z 0 = 1 := by simp [semicircleResidual_def]

/-- Spectral stability denominator `2 * v * m_{a,v}(z) + (z - a)` of the semicircle equation. -/
def semicircleStabilityDenom (a : ℝ) (v : ℝ≥0) (z : ℂ) : ℂ :=
  2 * (v : ℂ) * resolventTransform (semicircleReal a v) z + (z - a)

/-- Definitional expansion of `ProbabilityTheory.semicircleStabilityDenom`. -/
theorem semicircleStabilityDenom_def (a : ℝ) (v : ℝ≥0) (z : ℂ) :
    semicircleStabilityDenom a v z =
      2 * (v : ℂ) * resolventTransform (semicircleReal a v) z + (z - a) := (rfl)

/-- At zero variance `v = 0`, `semicircleStabilityDenom a 0 z` reduces to `z - a`. -/
@[simp, grind =] theorem semicircleStabilityDenom_zero_var (a : ℝ) (z : ℂ) :
    semicircleStabilityDenom a 0 z = z - a := by simp [semicircleStabilityDenom_def]

/-- Second (unstable, lower-half-plane) root `(v * m_{a,v}(z))⁻¹` of the semicircle equation. -/
def semicircleUnstableRoot (a : ℝ) (v : ℝ≥0) (z : ℂ) : ℂ :=
  ((v : ℂ) * resolventTransform (semicircleReal a v) z)⁻¹

/-- Definitional expansion of `ProbabilityTheory.semicircleUnstableRoot`. -/
theorem semicircleUnstableRoot_def (a : ℝ) (v : ℝ≥0) (z : ℂ) :
    semicircleUnstableRoot a v z = ((v : ℂ) * resolventTransform (semicircleReal a v) z)⁻¹ := (rfl)

/-- At zero variance `v = 0`, `semicircleUnstableRoot a 0 z` evaluates to `0`. -/
@[simp, grind =] theorem semicircleUnstableRoot_zero_var (a : ℝ) (z : ℂ) :
    semicircleUnstableRoot a 0 z = 0 := by simp [semicircleUnstableRoot_def]
section SemicircleStability
variable {a : ℝ} {v : ℝ≥0} {z w : ℂ}
/-- For `0 < z.im`, `resolventTransform (semicircleReal a v) z` annihilates `semicircleResidual`. -/
@[simp, grind =] theorem semicircleResidual_at_resolventTransform (hz : 0 < z.im) :
    semicircleResidual a v z (resolventTransform (semicircleReal a v) z) = 0 := by
  rw [semicircleResidual_def]; refine resolventTransform_semicircleReal_quadratic_eq_zero ?_
  rintro ⟨x, -, rfl⟩; exact hz.ne' (by simp)

/-- Exact discriminant square `(semicircleStabilityDenom a v z) ^ 2 = (z - a) ^ 2 - 4 v`. -/
theorem semicircleStabilityDenom_sq (hz : 0 < z.im) :
    semicircleStabilityDenom a v z ^ 2 = (z - a) ^ 2 - 4 * (v : ℂ) := by
  have hm := semicircleResidual_at_resolventTransform (a := a) (v := v) hz
  rw [semicircleResidual_def] at hm; rw [semicircleStabilityDenom_def]
  linear_combination 4 * (v : ℂ) * hm

private lemma sub_sq_sub_four_mul_ne_zero (hz : 0 < z.im) : (z - a) ^ 2 - 4 * (v : ℂ) ≠ 0 := by
  intro h; have hsq : (z - a) ^ 2 = ((4 * (v : ℝ) : ℝ) : ℂ) := by push_cast; linear_combination h
  have him0 : ((z - a) ^ 2).im = 0 := by rw [hsq, ofReal_im]
  simp only [sq, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at him0
  rcases mul_eq_zero.mp (show (z.re - a) * z.im = 0 by linarith) with hre | him
  · have hre_sq : ((z - a) ^ 2).re = -z.im ^ 2 := by simp [sq, mul_re, sub_re, sub_im, hre]
    have hre_rhs : ((z - a) ^ 2).re = 4 * (v : ℝ) := by rw [hsq, ofReal_re]
    nlinarith [v.coe_nonneg, sq_pos_of_pos hz]
  · exact hz.ne' him

/-- Norm of `semicircleStabilityDenom a v z` in the upper half-plane. -/
theorem norm_semicircleStabilityDenom (hz : 0 < z.im) :
    ‖semicircleStabilityDenom a v z‖ = Real.sqrt ‖(z - a) ^ 2 - 4 * (v : ℂ)‖ := by
  have hsq : ‖semicircleStabilityDenom a v z‖ ^ 2 = ‖(z - a) ^ 2 - 4 * (v : ℂ)‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq hz]
  exact ((Real.sqrt_eq_iff_eq_sq (norm_nonneg _) (norm_nonneg _)).mpr hsq.symm).symm

/-- Strict positivity of `‖semicircleStabilityDenom a v z‖` in the upper half-plane. -/
theorem norm_semicircleStabilityDenom_pos (hz : 0 < z.im) : 0 < ‖semicircleStabilityDenom a v z‖ :=
  (norm_semicircleStabilityDenom hz).symm ▸
    Real.sqrt_pos.mpr (norm_pos_iff.mpr (sub_sq_sub_four_mul_ne_zero hz))

/-- Nonvanishing of `semicircleStabilityDenom a v z` in the upper half-plane. -/
theorem semicircleStabilityDenom_ne_zero (hz : 0 < z.im) : semicircleStabilityDenom a v z ≠ 0 :=
  norm_pos_iff.mp (norm_semicircleStabilityDenom_pos hz)

/-- Exact factorization of `semicircleResidual a v z w` around `m_{a,v}(z)` for `0 < z.im`. -/
theorem semicircleResidual_eq_sub_mul (hz : 0 < z.im) (w : ℂ) :
    semicircleResidual a v z w = (w - resolventTransform (semicircleReal a v) z) *
      (semicircleStabilityDenom a v z +
        (v : ℂ) * (w - resolventTransform (semicircleReal a v) z)) := by
  have hm := semicircleResidual_at_resolventTransform (a := a) (v := v) hz
  rw [semicircleResidual_def] at hm ⊢; rw [semicircleStabilityDenom_def]; linear_combination hm

/-- In the upper half-plane, the semicircle Stieltjes transform is nonzero. -/
theorem resolventTransform_semicircleReal_ne_zero (hz : 0 < z.im) :
    resolventTransform (semicircleReal a v) z ≠ 0 := fun h0 ↦ by
  have him := im_resolventTransform_pos (μ := semicircleReal a v)
    (IsProbabilityMeasure.ne_zero _) hz
  simp [h0] at him

/-- For `0 < v` and `0 < z.im`, `semicircleUnstableRoot a v z` has negative imaginary part. -/
theorem im_semicircleUnstableRoot_neg (hv : 0 < v) (hz : 0 < z.im) :
    (semicircleUnstableRoot a v z).im < 0 := by
  set m := resolventTransform (semicircleReal a v) z
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hv_pos : 0 < (v : ℝ) := by exact_mod_cast hv
  have hvm_ne : (v : ℂ) * m ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr hv_pos.ne') (resolventTransform_semicircleReal_ne_zero hz)
  rw [semicircleUnstableRoot_def, inv_im, im_ofReal_mul]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hv_pos hm_im)) (normSq_pos.mpr hvm_ne)

/-- Two-root factorization of `semicircleResidual a v z w` for `0 < v` and `0 < z.im`. -/
theorem semicircleResidual_eq_mul_sub_unstableRoot (hv : 0 < v) (hz : 0 < z.im) (w : ℂ) :
    semicircleResidual a v z w = (v : ℂ) * (w - resolventTransform (semicircleReal a v) z) *
      (w - semicircleUnstableRoot a v z) := by
  set m := resolventTransform (semicircleReal a v) z
  have hm := semicircleResidual_at_resolventTransform (a := a) (v := v) hz
  rw [semicircleResidual_def] at hm
  have hv_ne : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by exact_mod_cast hv.ne')
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hvm_inv := mul_inv_cancel₀ (mul_ne_zero hv_ne hm_ne)
  rw [semicircleResidual_eq_sub_mul hz w, semicircleStabilityDenom_def,
    show 2 * (v : ℂ) * m + (z - a) + (v : ℂ) * (w - m) =
      (v : ℂ) * (w - semicircleUnstableRoot a v z) from
      mul_left_cancel₀ hm_ne (by rw [semicircleUnstableRoot_def]; linear_combination hm + hvm_inv)]
  ring

/-- At `semicircleUnstableRoot a v z`, the residual vanishes for `0 < v` and `0 < z.im`. -/
@[simp, grind =] theorem semicircleResidual_at_unstableRoot (hv : 0 < v) (hz : 0 < z.im) :
    semicircleResidual a v z (semicircleUnstableRoot a v z) = 0 := by
  rw [semicircleResidual_eq_mul_sub_unstableRoot hv hz, sub_self, mul_zero]

/-- Lower bound on `Im (semicircleStabilityDenom a v z + v * (w - m_{a,v}(z)))` for `0 ≤ w.im`. -/
theorem im_le_im_semicircleStabilityDenom_add (hz : 0 < z.im) (hw : 0 ≤ w.im) :
    z.im ≤ (semicircleStabilityDenom a v z +
      (v : ℂ) * (w - resolventTransform (semicircleReal a v) z)).im := by
  set m := resolventTransform (semicircleReal a v) z
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  rw [show semicircleStabilityDenom a v z + (v : ℂ) * (w - m) =
      (v : ℂ) * w + (v : ℂ) * m + (z - a) by rw [semicircleStabilityDenom_def]; ring,
    add_im, add_im, im_ofReal_mul, im_ofReal_mul, sub_im, ofReal_im, sub_zero]
  nlinarith [mul_nonneg v.coe_nonneg hw, mul_nonneg v.coe_nonneg hm_im.le]

/-- Macroscopic upper-half-plane stability `‖w - m_{a,v}(z)‖ ≤ ‖semicircleResidual‖ / z.im`. -/
theorem norm_sub_resolventTransform_semicircleReal_le_div_im (hz : 0 < z.im) (hw : 0 ≤ w.im) :
    ‖w - resolventTransform (semicircleReal a v) z‖ ≤ ‖semicircleResidual a v z w‖ / z.im := by
  set S := semicircleStabilityDenom a v z +
    (v : ℂ) * (w - resolventTransform (semicircleReal a v) z)
  rw [le_div_iff₀ hz, semicircleResidual_eq_sub_mul hz w, norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((im_le_im_semicircleStabilityDenom_add hz hw).trans
      ((le_abs_self S.im).trans (abs_im_le_norm S))) (norm_nonneg _)

/-- Local discriminant stability when `v * ‖w - m_{a,v}(z)‖ ≤ ‖semicircleStabilityDenom‖ / 2`. -/
theorem norm_sub_resolventTransform_semicircleReal_le_two_mul_div (hz : 0 < z.im)
    (hw : (v : ℝ) * ‖w - resolventTransform (semicircleReal a v) z‖ ≤
      ‖semicircleStabilityDenom a v z‖ / 2) :
    ‖w - resolventTransform (semicircleReal a v) z‖ ≤
      2 * ‖semicircleResidual a v z w‖ / ‖semicircleStabilityDenom a v z‖ := by
  set m := resolventTransform (semicircleReal a v) z; set D := semicircleStabilityDenom a v z
  have hrev : ‖D‖ - (v : ℝ) * ‖w - m‖ ≤ ‖D + (v : ℂ) * (w - m)‖ := by
    simpa [sub_neg_eq_add, norm_mul, norm_real, Real.norm_of_nonneg v.coe_nonneg] using
      norm_sub_norm_le D (-(v : ℂ) * (w - m))
  have hprod : ‖w - m‖ * (‖D‖ / 2) ≤ ‖semicircleResidual a v z w‖ := by
    rw [semicircleResidual_eq_sub_mul hz w, norm_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  rw [le_div_iff₀ (norm_semicircleStabilityDenom_pos hz)]; linarith

/-- Root-selection dichotomy for `0 < v` and `0 < z.im`. -/
theorem min_norm_sub_semicircleReal_roots_le_sqrt (hv : 0 < v) (hz : 0 < z.im) (w : ℂ) :
    min ‖w - resolventTransform (semicircleReal a v) z‖ ‖w - semicircleUnstableRoot a v z‖ ≤
      Real.sqrt (‖semicircleResidual a v z w‖ / (v : ℝ)) := by
  set r := min ‖w - resolventTransform (semicircleReal a v) z‖ ‖w - semicircleUnstableRoot a v z‖
  have hr_nonneg : 0 ≤ r := le_min (norm_nonneg _) (norm_nonneg _)
  refine (Real.le_sqrt hr_nonneg (div_nonneg (norm_nonneg _) v.coe_nonneg)).mpr ?_
  rw [le_div_iff₀ (by exact_mod_cast hv : 0 < (v : ℝ)),
    semicircleResidual_eq_mul_sub_unstableRoot hv hz w, norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg v.coe_nonneg]
  have hmul := mul_le_mul (min_le_left ‖w - resolventTransform (semicircleReal a v) z‖
    ‖w - semicircleUnstableRoot a v z‖) (min_le_right _ _) hr_nonneg (norm_nonneg _)
  nlinarith [v.coe_nonneg]
end SemicircleStability
end ProbabilityTheory

/-! ### Schur leave-one-out trace interlacing and self-consistent matrix residual -/

namespace Matrix
section SchurFluctuation
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Local Schur fluctuation `ε_i(z) = A i i - (star a_i ⬝ᵥ (R^{(i)}(z) *ᵥ a_i) - v * m_A(z))`. -/
def schurFluctuation (A : Matrix n n ℂ) (v : ℝ≥0) (z : ℂ) (i : n) : ℂ :=
  A i i - (star (fun a : {a // a ≠ i} ↦ A a i) ⬝ᵥ
    (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
      fun a : {a // a ≠ i} ↦ A a i) - (v : ℂ) * (((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace))

/-- Definitional expansion of `Matrix.schurFluctuation`. -/
theorem schurFluctuation_def (A : Matrix n n ℂ) (v : ℝ≥0) (z : ℂ) (i : n) :
    schurFluctuation A v z i = A i i - (star (fun a : {a // a ≠ i} ↦ A a i) ⬝ᵥ
      (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
        fun a : {a // a ≠ i} ↦ A a i) -
      (v : ℂ) * (((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace)) := (rfl)

/-- At zero variance `v = 0`, `schurFluctuation A 0 z i` drops the trace subtraction term. -/
@[simp, grind =] theorem schurFluctuation_zero_var (A : Matrix n n ℂ) (z : ℂ) (i : n) :
    schurFluctuation A 0 z i = A i i - star (fun a : {a // a ≠ i} ↦ A a i) ⬝ᵥ
      (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
        fun a : {a // a ≠ i} ↦ A a i) := by simp [schurFluctuation_def]

/-- For the zero matrix `A = 0`, `schurFluctuation 0 v z i` reduces to the normalized trace term. -/
@[simp, grind =] theorem schurFluctuation_zero_matrix (v : ℝ≥0) (z : ℂ) (i : n) :
    schurFluctuation (0 : Matrix n n ℂ) v z i =
      (v : ℂ) * (((Fintype.card n : ℂ)⁻¹) * ((0 : Matrix n n ℂ) - z • 1)⁻¹.trace) := by
  rw [schurFluctuation_def]
  change (0 : ℂ) - (star (0 : {a // a ≠ i} → ℂ) ⬝ᵥ
    ((((0 : Matrix n n ℂ).submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
      (0 : {a // a ≠ i} → ℂ)) -
    (v : ℂ) * (((Fintype.card n : ℂ)⁻¹) * ((0 : Matrix n n ℂ) - z • 1)⁻¹.trace)) = _
  rw [star_zero, zero_dotProduct]; ring
end SchurFluctuation
end Matrix

namespace Matrix.IsHermitian
section LeaveOneOutTrace
open scoped InnerProductSpace Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
private abbrev MinorIdx (n : Type*) (i : n) : Type _ := {a : n // a ≠ i}

private abbrev pMinor (A : Matrix n n ℂ) (i : n) : Matrix (MinorIdx n i) (MinorIdx n i) ℂ :=
  A.submatrix (↑) (↑)

private abbrev minorCol (A : Matrix n n ℂ) (i : n) : MinorIdx n i → ℂ := fun a ↦ A a i

private lemma sum_compl_singleton_add {M : Type*} [AddCommMonoid M] (i : n) (f : n → M) :
    f i + ∑ j : MinorIdx n i, f j.val = ∑ x, f x := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  exact congrArg (f i + ·) (Finset.sum_bij (fun (j : MinorIdx n i) _ ↦ j.val)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl))

private lemma minor_offDiag_row_eq {R A' : Matrix n n ℂ} {i : n}
    {R' : Matrix (MinorIdx n i) (MinorIdx n i) ℂ} {aᵢ : MinorIdx n i → ℂ}
    (hinv_right : pMinor A' i * R' = 1) (hmul_left : R * A' = 1)
    (hrow : ∀ m : MinorIdx n i, A' i m.val = star (aᵢ m)) :
    (fun l : MinorIdx n i ↦ R i l.val) = -(R i i • (star aᵢ ᵥ* R')) := by
  have hsys : (fun l : MinorIdx n i ↦ R i l.val) ᵥ* pMinor A' i = -(R i i • star aᵢ) := by
    ext m; have hm := congrFun (congrFun hmul_left i) m.val
    rw [Matrix.mul_apply, ← sum_compl_singleton_add i, hrow m,
      show (1 : Matrix n n ℂ) i m.val = 0 by simp [m.property.symm]] at hm
    change ∑ l : MinorIdx n i, R i l.val * A' l.val m.val = -(R i i * star (aᵢ m))
    linear_combination hm
  calc (fun l : MinorIdx n i ↦ R i l.val) = (fun l ↦ R i l.val) ᵥ* (pMinor A' i * R') := by
        rw [hinv_right, vecMul_one]
    _ = ((fun l ↦ R i l.val) ᵥ* pMinor A' i) ᵥ* R' := (vecMul_vecMul _ _ _).symm
    _ = -(R i i • (star aᵢ ᵥ* R')) := by rw [hsys, neg_vecMul, smul_vecMul]

private lemma minor_block_col_eq {R A' : Matrix n n ℂ} {i : n}
    {R' : Matrix (MinorIdx n i) (MinorIdx n i) ℂ} {aᵢ : MinorIdx n i → ℂ} (k : MinorIdx n i)
    (hinv_left : R' * pMinor A' i = 1) (hmul_right : A' * R = 1)
    (hcol : ∀ m : MinorIdx n i, A' m.val i = aᵢ m) :
    (fun l : MinorIdx n i ↦ R l.val k.val) = (fun l ↦ R' l k) - R i k.val • (R' *ᵥ aᵢ) := by
  have hsys : pMinor A' i *ᵥ (fun l : MinorIdx n i ↦ R l.val k.val) =
      (fun m ↦ (1 : Matrix (MinorIdx n i) (MinorIdx n i) ℂ) m k) - R i k.val • aᵢ := by
    ext m; have hm := congrFun (congrFun hmul_right m.val) k.val
    rw [Matrix.mul_apply, ← sum_compl_singleton_add i, hcol m,
      show (1 : Matrix n n ℂ) m.val k.val = (1 : Matrix (MinorIdx n i) (MinorIdx n i) ℂ) m k by
        simp [Matrix.one_apply, Subtype.ext_iff]] at hm
    change ∑ l : MinorIdx n i, A' m.val l.val * R l.val k.val =
      (1 : Matrix (MinorIdx n i) (MinorIdx n i) ℂ) m k - R i k.val * aᵢ m
    linear_combination hm
  have hone_col : R' *ᵥ (fun m ↦ (1 : Matrix (MinorIdx n i) (MinorIdx n i) ℂ) m k) =
      fun l ↦ R' l k := by
    ext l; have hl := congrFun (congrFun (Matrix.mul_one R') l) k; rwa [Matrix.mul_apply] at hl
  calc (fun l : MinorIdx n i ↦ R l.val k.val) = R' *ᵥ (pMinor A' i *ᵥ (fun l ↦ R l.val k.val)) := by
        rw [mulVec_mulVec, hinv_left, one_mulVec]
    _ = (fun l ↦ R' l k) - R i k.val • (R' *ᵥ aᵢ) := by rw [hsys, mulVec_sub, mulVec_smul, hone_col]

/-- Complementary block entry identity for `R = (A - z • 1)⁻¹` away from index `i`. -/
theorem inv_sub_smul_one_apply_minor (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : n)
    (j k : {a // a ≠ i}) :
    (A - z • 1)⁻¹ j.val k.val =
      ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j k +
        (A - z • 1)⁻¹ i i *
          ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
              fun a : {a // a ≠ i} ↦ A a i) j *
            (star (fun a : {a // a ≠ i} ↦ A a i) ᵥ*
              ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) k) := by
  have hsub : pMinor (A - z • 1) i = pMinor A i - z • 1 := by
    ext a b; simp [pMinor, Matrix.one_apply, Subtype.ext_iff]
  have hu := (isUnit_iff_isUnit_det _).mp (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hu' := (isUnit_iff_isUnit_det _).mp
    ((hA.submatrix ((↑) : MinorIdx n i → n)).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hinv_left : (pMinor A i - z • 1)⁻¹ * pMinor (A - z • 1) i = 1 := by
    rw [hsub]; exact Matrix.nonsing_inv_mul _ hu'
  have hinv_right : pMinor (A - z • 1) i * (pMinor A i - z • 1)⁻¹ = 1 := by
    rw [hsub]; exact Matrix.mul_nonsing_inv _ hu'
  have hrow (m : MinorIdx n i) : (A - z • 1) i m.val = star (minorCol A i m) := by
    simp [minorCol, m.property.symm, ← hA.apply i m.val]
  have hcol (m : MinorIdx n i) : (A - z • 1) m.val i = minorCol A i m := by
    simp [minorCol, m.property]
  have hj := congrFun (minor_block_col_eq k hinv_left (Matrix.mul_nonsing_inv _ hu) hcol) j
  have hk := congrFun (minor_offDiag_row_eq hinv_right (Matrix.nonsing_inv_mul _ hu) hrow) k
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hj hk
  change (A - z • 1)⁻¹ j.val k.val = (pMinor A i - z • 1)⁻¹ j k + (A - z • 1)⁻¹ i i *
    (((pMinor A i - z • 1)⁻¹ *ᵥ minorCol A i) j * (star (minorCol A i) ᵥ* (pMinor A i - z • 1)⁻¹) k)
  rw [hj, hk]; ring

/-- Exact Schur trace-difference formula `R.trace - R⁽ⁱ⁾.trace = R i i * (1 + aᵢᴴ (R⁽ⁱ⁾)² aᵢ)`. -/
theorem trace_inv_sub_smul_one_sub_minor (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : n) :
    (A - z • 1)⁻¹.trace -
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹.trace =
      (A - z • 1)⁻¹ i i * (1 + star (fun a : {a // a ≠ i} ↦ A a i) ⬝ᵥ
        ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *
          ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) *ᵥ
            fun a : {a // a ≠ i} ↦ A a i)) := by
  let R := (A - z • 1)⁻¹; let R' := (pMinor A i - z • 1)⁻¹
  have htr : R.trace = R i i + ∑ j : MinorIdx n i, R j.val j.val :=
    (sum_compl_singleton_add i fun x ↦ R x x).symm
  have hdiag (j : MinorIdx n i) :
      R j.val j.val = R' j j + R i i * ((R' *ᵥ minorCol A i) j * (star (minorCol A i) ᵥ* R') j) :=
    hA.inv_sub_smul_one_apply_minor hz i j j
  have hquad : ∑ j : MinorIdx n i, (R' *ᵥ minorCol A i) j * (star (minorCol A i) ᵥ* R') j =
      star (minorCol A i) ⬝ᵥ ((R' * R') *ᵥ minorCol A i) :=
    (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans (by
      change (star (minorCol A i) ᵥ* R') ⬝ᵥ (R' *ᵥ minorCol A i) = _
      rw [← dotProduct_mulVec, mulVec_mulVec])
  change R.trace - R'.trace = R i i * (1 + star (minorCol A i) ⬝ᵥ ((R' * R') *ᵥ minorCol A i))
  rw [htr]; simp only [hdiag, Finset.sum_add_distrib, ← Finset.mul_sum, hquad]
  change R i i + (R'.trace + R i i * (star (minorCol A i) ⬝ᵥ ((R' * R') *ᵥ minorCol A i))) -
    R'.trace = _; ring

private lemma sum_norm_mulVec_sq_ofReal {m : Type*} [Fintype m] (M : Matrix m m ℂ) (v : m → ℂ) :
    ((∑ j, ‖(M *ᵥ v) j‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
  calc ((∑ j, ‖(M *ᵥ v) j‖ ^ 2 : ℝ) : ℂ) = ∑ j, star ((M *ᵥ v) j) * (M *ᵥ v) j := by
        rw [ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    _ = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
        change star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = _; rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- Norm symmetry `∑ j, ‖((A - z • 1)⁻¹ᴴ *ᵥ v) j‖ ^ 2 = ∑ j, ‖((A - z • 1)⁻¹ *ᵥ v) j‖ ^ 2`. -/
theorem sum_norm_conjTranspose_inv_sub_smul_one_mulVec_sq (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) (v : n → ℂ) :
    ∑ j, ‖((A - z • 1)⁻¹ᴴ *ᵥ v) j‖ ^ 2 = ∑ j, ‖((A - z • 1)⁻¹ *ᵥ v) j‖ ^ 2 := by
  have hz' : RCLike.im z ≠ 0 := by simpa using hz
  have hzc : RCLike.im (conj z) ≠ 0 := by simpa using hz
  let R := (A - z • 1)⁻¹
  have hcomm : R * Rᴴ = Rᴴ * R := by
    change (A - z • 1)⁻¹ * (A - z • 1)⁻¹ᴴ = (A - z • 1)⁻¹ᴴ * (A - z • 1)⁻¹
    rw [hA.conjTranspose_inv_sub_smul_one z]
    have hsub_ne : z - conj z ≠ 0 := by
      rw [Complex.sub_conj]
      exact mul_ne_zero (ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hz)) I_ne_zero
    refine smul_right_injective _ hsub_ne ?_; dsimp only
    rw [← hA.inv_sub_smul_one_sub_inv_sub_smul_one_eq hz' hzc, ← neg_sub (A - conj z • 1)⁻¹,
      hA.inv_sub_smul_one_sub_inv_sub_smul_one_eq hzc hz', ← neg_smul, neg_sub]
  apply ofReal_injective
  rw [sum_norm_mulVec_sq_ofReal Rᴴ v, conjTranspose_conjTranspose, sum_norm_mulVec_sq_ofReal R v,
    hcomm]

/-- Quadratic Ward identity `Im (star v ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ v)) = Im z * ∑ j, ‖(R *ᵥ v) j‖ ^ 2`. -/
theorem im_star_dotProduct_inv_sub_smul_one_mulVec (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (v : n → ℂ) :
    (star v ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ v)).im = z.im * ∑ j, ‖((A - z • 1)⁻¹ *ᵥ v) j‖ ^ 2 := by
  have hres := hA.inv_sub_smul_one_sub_inv_sub_smul_one_eq (z := z) (w := conj z)
    (by simpa using hz) (by simpa using hz)
  rw [← hA.conjTranspose_inv_sub_smul_one z] at hres
  let R := (A - z • 1)⁻¹
  have hquad : star v ⬝ᵥ (R *ᵥ v) - star v ⬝ᵥ (Rᴴ *ᵥ v) =
      (z - conj z) * (star v ⬝ᵥ ((R * Rᴴ) *ᵥ v)) := by
    rw [← dotProduct_sub, ← sub_mulVec, hres, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hconj_quad : star v ⬝ᵥ (Rᴴ *ᵥ v) = conj (star v ⬝ᵥ (R *ᵥ v)) := by
    calc star v ⬝ᵥ (Rᴴ *ᵥ v) = star (R *ᵥ v) ⬝ᵥ v := by rw [dotProduct_mulVec, ← star_mulVec]
      _ = ∑ j, conj ((R *ᵥ v) j) * v j := rfl
      _ = ∑ j, conj (conj (v j) * (R *ᵥ v) j) :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, conj_conj, mul_comm]
      _ = conj (star v ⬝ᵥ (R *ᵥ v)) := (map_sum _ _ _).symm
  have hnorm_sum : star v ⬝ᵥ ((R * Rᴴ) *ᵥ v) = ((∑ j, ‖(R *ᵥ v) j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hA.sum_norm_conjTranspose_inv_sub_smul_one_mulVec_sq hz v]
    simpa [conjTranspose_conjTranspose] using (sum_norm_mulVec_sq_ofReal Rᴴ v).symm
  rw [hconj_quad, hnorm_sum, Complex.sub_conj] at hquad
  have him := congrArg Complex.im hquad
  simp only [sub_im, conj_im, mul_assoc, mul_im, ofReal_re, ofReal_im, I_re, I_im] at him
  linarith

/-- Imaginary part `(-(R i i)⁻¹).im = z.im * (1 + ∑ j, ‖(R⁽ⁱ⁾ *ᵥ aᵢ) j‖ ^ 2)` for `z.im ≠ 0`. -/
theorem im_neg_inv_inv_sub_smul_one_apply_self (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (i : n) :
    (-((A - z • 1)⁻¹ i i)⁻¹).im = z.im * (1 + ∑ j : {a // a ≠ i},
      ‖(((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
          fun a : {a // a ≠ i} ↦ A a i) j‖ ^ 2) := by
  have hAii_im : (A i i).im = 0 := by simpa [Complex.conj_eq_iff_im] using hA.apply i i
  have hward := (hA.submatrix ((↑) : MinorIdx n i → n)).im_star_dotProduct_inv_sub_smul_one_mulVec
    hz (minorCol A i)
  change (-((A - z • 1)⁻¹ i i)⁻¹).im =
    z.im * (1 + ∑ j : MinorIdx n i, ‖((pMinor A i - z • 1)⁻¹ *ᵥ minorCol A i) j‖ ^ 2)
  rw [show -((A - z • 1)⁻¹ i i)⁻¹ =
      z - A i i + star (minorCol A i) ⬝ᵥ ((pMinor A i - z • 1)⁻¹ *ᵥ minorCol A i) by
    rw [hA.inv_inv_sub_smul_one_apply_self (by simpa using hz) i, Matrix.minorResolvent_def]; ring,
    add_im, sub_im, hAii_im, sub_zero, hward]; ring

private lemma norm_star_dotProduct_sq_inv_sub_smul_one_mulVec_le {m : Type*} [Fintype m]
    [DecidableEq m] {B : Matrix m m ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (v : m → ℂ) :
    ‖star v ⬝ᵥ (((B - z • 1)⁻¹ * (B - z • 1)⁻¹) *ᵥ v)‖ ≤ ∑ j, ‖((B - z • 1)⁻¹ *ᵥ v) j‖ ^ 2 := by
  let R := (B - z • 1)⁻¹
  let x : EuclideanSpace ℂ m := WithLp.toLp 2 (Rᴴ *ᵥ v)
  let y : EuclideanSpace ℂ m := WithLp.toLp 2 (R *ᵥ v)
  have hinner : ⟪x, y⟫_ℂ = star v ⬝ᵥ ((R * R) *ᵥ v) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_mulVec,
      conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec]
  have hnx : ‖x‖ ^ 2 = ∑ j, ‖(R *ᵥ v) j‖ ^ 2 :=
    (EuclideanSpace.norm_sq_eq x).trans (hB.sum_norm_conjTranspose_inv_sub_smul_one_mulVec_sq hz v)
  have hny : ‖y‖ ^ 2 = ∑ j, ‖(R *ᵥ v) j‖ ^ 2 := EuclideanSpace.norm_sq_eq y
  have hxy_eq : ‖x‖ = ‖y‖ := by nlinarith [hnx.trans hny.symm, norm_nonneg x, norm_nonneg y]
  rw [← hinner]; exact (norm_inner_le_norm x y).trans_eq (by rw [hxy_eq, ← sq, hny])

/-- Triangle + Cauchy–Schwarz upper bound on `‖1 + aᵢᴴ (R⁽ⁱ⁾)² aᵢ‖`. -/
theorem norm_one_add_star_dotProduct_minor_sq_le (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (i : n) :
    ‖(1 : ℂ) + star (fun a : {a // a ≠ i} ↦ A a i) ⬝ᵥ
        ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *
          ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) *ᵥ
            fun a : {a // a ≠ i} ↦ A a i)‖ ≤
      1 + ∑ j : {a // a ≠ i}, ‖(((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) -
        z • 1)⁻¹ *ᵥ fun a : {a // a ≠ i} ↦ A a i) j‖ ^ 2 := by
  refine (norm_add_le 1 _).trans ?_; rw [norm_one]
  exact add_le_add_right (norm_star_dotProduct_sq_inv_sub_smul_one_mulVec_le
    (hA.submatrix ((↑) : MinorIdx n i → n)) hz (minorCol A i)) 1

/-- Sharp rank-one Cauchy interlacing bound `‖R.trace - R⁽ⁱ⁾.trace‖ ≤ (z.im)⁻¹` for `0 < z.im`. -/
theorem norm_trace_inv_sub_smul_one_sub_minor_le (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (i : n) :
    ‖(A - z • 1)⁻¹.trace -
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹.trace‖ ≤
      (z.im)⁻¹ := by
  set S : ℝ := 1 + ∑ j : MinorIdx n i, ‖((pMinor A i - z • 1)⁻¹ *ᵥ minorCol A i) j‖ ^ 2
  have hS_pos : 0 < S := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlow : z.im * S ≤ ‖((A - z • 1)⁻¹ i i)⁻¹‖ :=
    (hA.im_neg_inv_inv_sub_smul_one_apply_self hz.ne' i).symm.trans_le
      ((le_abs_self _).trans ((abs_im_le_norm _).trans_eq (norm_neg _)))
  have hRii_le : ‖(A - z • 1)⁻¹ i i‖ ≤ (z.im * S)⁻¹ := by
    rw [norm_inv] at hlow
    have him_pos := hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) i
    exact (le_inv_comm₀ (mul_pos hz hS_pos) (norm_pos_iff.mpr fun h0 ↦ by simp [h0] at him_pos)).mp
      hlow
  rw [hA.trace_inv_sub_smul_one_sub_minor hz.ne' i, norm_mul]
  exact (mul_le_mul hRii_le (hA.norm_one_add_star_dotProduct_minor_sq_le hz.ne' i)
    (norm_nonneg _) (inv_nonneg.mpr (mul_pos hz hS_pos).le)).trans_eq
    (by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hS_pos.ne', mul_one])

/-- Normalized leave-one-out trace bound `‖(card n)⁻¹ * R⁽ⁱ⁾.trace - m_A‖ ≤ (card n * z.im)⁻¹`. -/
theorem norm_normalized_minor_trace_sub_le (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (i : n) :
    ‖((Fintype.card n : ℂ)⁻¹) *
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹.trace -
        ((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace‖ ≤ ((Fintype.card n : ℝ) * z.im)⁻¹ := by
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, norm_sub_rev, mul_inv]
  exact mul_le_mul_of_nonneg_left (hA.norm_trace_inv_sub_smul_one_sub_minor_le hz i)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Spectral-measure form of the normalized leave-one-out trace bound for `[Nonempty n]`. -/
theorem norm_normalized_minor_trace_sub_resolventTransform_spectralMeasure_le [Nonempty n]
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (i : n) :
    ‖((Fintype.card n : ℂ)⁻¹) *
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹.trace -
        resolventTransform (A.spectralMeasure hA : Measure ℝ) z‖ ≤
      ((Fintype.card n : ℝ) * z.im)⁻¹ := by
  rw [Matrix.resolventTransform_spectralMeasure A hA
    (hA.notMem_spectrum_of_im_ne_zero (by simpa using hz.ne')),
    Matrix.normalizedResolventTrace_def]
  exact hA.norm_normalized_minor_trace_sub_le hz i

/-- Diagonal resolvent entry in terms of `Matrix.schurFluctuation` for `z.im ≠ 0`. -/
theorem inv_sub_smul_one_apply_self_eq_schurFluctuation (hA : A.IsHermitian) (v : ℝ≥0) {z : ℂ}
    (hz : z.im ≠ 0) (i : n) :
    (A - z • 1)⁻¹ i i = (A.schurFluctuation v z i - z -
      (v : ℂ) * (((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace))⁻¹ := by
  rw [hA.inv_sub_smul_one_apply_self_eq (by simpa using hz) i, Matrix.minorResolvent_def,
    Matrix.schurFluctuation_def]
  congr 1; ring

/-- Exact self-consistent semicircle residual identity for Hermitian `A` on `[Nonempty n]`. -/
theorem semicircleResidual_normalized_trace_eq [Nonempty n] (hA : A.IsHermitian) (v : ℝ≥0)
    {z : ℂ} (hz : z.im ≠ 0) :
    ProbabilityTheory.semicircleResidual 0 v z (((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace) =
      ((Fintype.card n : ℂ)⁻¹) * ∑ i, A.schurFluctuation v z i * (A - z • 1)⁻¹ i i := by
  set mA : ℂ := ((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace
  have hrow (i : n) : ((v : ℂ) * mA + z) * (A - z • 1)⁻¹ i i + 1 =
      A.schurFluctuation v z i * (A - z • 1)⁻¹ i i := by
    have hRii_ne : (A - z • 1)⁻¹ i i ≠ 0 := by
      rcases lt_or_gt_of_ne hz with hneg | hpos
      · have him_c := hA.im_inv_sub_smul_one_apply_self_pos
          (z := conj z) (by simpa using neg_pos.mpr hneg) i
        rw [← hA.conjTranspose_inv_sub_smul_one z, conjTranspose_apply] at him_c
        exact fun h0 ↦ by simp [h0] at him_c
      · have him := hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hpos) i
        exact fun h0 ↦ by simp [h0] at him
    have hmul : ((A - z • 1)⁻¹ i i)⁻¹ * (A - z • 1)⁻¹ i i = 1 := inv_mul_cancel₀ hRii_ne
    rw [hA.inv_inv_sub_smul_one_apply_self (by simpa using hz) i, Matrix.minorResolvent_def] at hmul
    rw [Matrix.schurFluctuation_def]
    change ((v : ℂ) * mA + z) * (A - z • 1)⁻¹ i i + 1 = (A i i -
      (star (minorCol A i) ⬝ᵥ ((pMinor A i - z • 1)⁻¹ *ᵥ minorCol A i) - (v : ℂ) * mA)) *
        (A - z • 1)⁻¹ i i
    linear_combination -hmul
  have hsum : ∑ i : n, (((v : ℂ) * mA + z) * (A - z • 1)⁻¹ i i + 1) =
      ∑ i : n, A.schurFluctuation v z i * (A - z • 1)⁻¹ i i :=
    Finset.sum_congr rfl fun i _ ↦ hrow i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum
  have htr : ∑ i : n, (A - z • 1)⁻¹ i i = (A - z • 1)⁻¹.trace := rfl
  rw [htr] at hsum; rw [← hsum, ProbabilityTheory.semicircleResidual_def]
  simp only [ofReal_zero, sub_zero]
  have hcard_inv : (Fintype.card n : ℂ)⁻¹ * (Fintype.card n : ℂ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hmA_def : (Fintype.card n : ℂ)⁻¹ * (A - z • 1)⁻¹.trace = mA := rfl
  linear_combination -hcard_inv - ((v : ℂ) * mA + z) * hmA_def

/-- Upper bound `‖semicircleResidual 0 v z m_A‖ ≤ (card n * z.im)⁻¹ * ∑ i, ‖schurFluctuation‖`. -/
theorem norm_semicircleResidual_normalized_trace_le [Nonempty n] (hA : A.IsHermitian) (v : ℝ≥0)
    {z : ℂ} (hz : 0 < z.im) :
    ‖ProbabilityTheory.semicircleResidual 0 v z (((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace)‖ ≤
      ((Fintype.card n : ℝ) * z.im)⁻¹ * ∑ i, ‖A.schurFluctuation v z i‖ := by
  rw [hA.semicircleResidual_normalized_trace_eq v hz.ne', norm_mul, norm_inv,
    Complex.norm_natCast, mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc ‖∑ i, A.schurFluctuation v z i * (A - z • 1)⁻¹ i i‖
      ≤ ∑ i, ‖A.schurFluctuation v z i‖ * ‖(A - z • 1)⁻¹ i i‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    _ ≤ ∑ i, ‖A.schurFluctuation v z i‖ * (z.im)⁻¹ := Finset.sum_le_sum fun i _ ↦ by
        have hop := hA.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz.ne')
        rw [RCLike.im_eq_complex_im, abs_of_pos hz] at hop
        exact mul_le_mul_of_nonneg_left ((Matrix.norm_apply_le_l2_opNorm _ i i).trans hop)
          (norm_nonneg _)
    _ = (z.im)⁻¹ * ∑ i, ‖A.schurFluctuation v z i‖ := by rw [← Finset.sum_mul, mul_comm]

/-- Spectral-measure formulation of `semicircleResidual_normalized_trace_eq` for `z.im ≠ 0`. -/
theorem semicircleResidual_resolventTransform_spectralMeasure_eq [Nonempty n] (hA : A.IsHermitian)
    (v : ℝ≥0) {z : ℂ} (hz : z.im ≠ 0) :
    ProbabilityTheory.semicircleResidual 0 v z
        (resolventTransform (A.spectralMeasure hA : Measure ℝ) z) =
      ((Fintype.card n : ℂ)⁻¹) * ∑ i, A.schurFluctuation v z i * (A - z • 1)⁻¹ i i := by
  rw [Matrix.resolventTransform_spectralMeasure A hA
    (hA.notMem_spectrum_of_im_ne_zero (by simpa using hz)),
    Matrix.normalizedResolventTrace_def]
  exact hA.semicircleResidual_normalized_trace_eq v hz

/-- Active `Fin 2` witness for Hermitian Schur leave-one-out trace interlacing and self-consistent
semicircle residual bounds on `A = 1` at `z = I`. -/
theorem exists_schur_leave_one_out_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (v : ℝ≥0) (z : ℂ) (i : Fin 2),
      A.IsHermitian ∧ 0 < v ∧ 0 < z.im ∧
      ‖(A - z • 1)⁻¹.trace -
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹.trace‖ ≤
        (z.im)⁻¹ ∧
      ‖ProbabilityTheory.semicircleResidual 0 v z
        (((Fintype.card (Fin 2) : ℂ)⁻¹) * (A - z • 1)⁻¹.trace)‖ ≤
        ((Fintype.card (Fin 2) : ℝ) * z.im)⁻¹ * ∑ j, ‖A.schurFluctuation v z j‖ := by
  have hz : 0 < I.im := by simp
  exact ⟨1, 1, I, 0, Matrix.isHermitian_one, zero_lt_one, hz,
    Matrix.isHermitian_one.norm_trace_inv_sub_smul_one_sub_minor_le hz 0,
    Matrix.isHermitian_one.norm_semicircleResidual_normalized_trace_le 1 hz⟩
end LeaveOneOutTrace
end Matrix.IsHermitian

/-! ### Expectation and variance of off-diagonal random quadratic forms -/

namespace ProbabilityTheory
section RandomQuadraticFormDefs
variable {Ω m : Type*} [Fintype m]
/-- Full random quadratic form `∑ j, ∑ k, star (ξ j ω) * M j k * ξ k ω`. -/
def randomQuadForm (M : Matrix m m ℂ) (ξ : m → Ω → ℂ) (ω : Ω) : ℂ :=
  ∑ j, ∑ k, star (ξ j ω) * M j k * ξ k ω

/-- Definitional expansion of `ProbabilityTheory.randomQuadForm`. -/
theorem randomQuadForm_def (M : Matrix m m ℂ) (ξ : m → Ω → ℂ) (ω : Ω) :
    randomQuadForm M ξ ω = ∑ j, ∑ k, star (ξ j ω) * M j k * ξ k ω := (rfl)

/-- The random quadratic form of the zero matrix vanishes identically. -/
@[simp, grind =] theorem randomQuadForm_zero_left (ξ : m → Ω → ℂ) (ω : Ω) :
    randomQuadForm (0 : Matrix m m ℂ) ξ ω = 0 := by simp [randomQuadForm_def]

/-- The random quadratic form of the zero vector vanishes identically. -/
@[simp, grind =] theorem randomQuadForm_zero_right (M : Matrix m m ℂ) (ω : Ω) :
    randomQuadForm M (0 : m → Ω → ℂ) ω = 0 := by simp [randomQuadForm_def]
section OffDiag
variable [DecidableEq m]
/-- Off-diagonal quadratic form `∑ j, ∑ k ∈ Finset.univ.erase j, star (ξ j ω) * M j k * ξ k ω`. -/
def offDiagQuadForm (M : Matrix m m ℂ) (ξ : m → Ω → ℂ) (ω : Ω) : ℂ :=
  ∑ j, ∑ k ∈ Finset.univ.erase j, star (ξ j ω) * M j k * ξ k ω

/-- Definitional expansion of `ProbabilityTheory.offDiagQuadForm`. -/
theorem offDiagQuadForm_def (M : Matrix m m ℂ) (ξ : m → Ω → ℂ) (ω : Ω) :
    offDiagQuadForm M ξ ω = ∑ j, ∑ k ∈ Finset.univ.erase j, star (ξ j ω) * M j k * ξ k ω := (rfl)

/-- The off-diagonal quadratic form of the zero matrix vanishes identically. -/
@[simp, grind =] theorem offDiagQuadForm_zero_left (ξ : m → Ω → ℂ) (ω : Ω) :
    offDiagQuadForm (0 : Matrix m m ℂ) ξ ω = 0 := by simp [offDiagQuadForm_def]

/-- The off-diagonal quadratic form of the zero vector vanishes identically. -/
@[simp, grind =] theorem offDiagQuadForm_zero_right (M : Matrix m m ℂ) (ω : Ω) :
    offDiagQuadForm M (0 : m → Ω → ℂ) ω = 0 := by simp [offDiagQuadForm_def]

/-- Decomposition of `randomQuadForm` into its diagonal sum and `offDiagQuadForm`. -/
theorem randomQuadForm_eq_sum_diag_add_offDiagQuadForm (M : Matrix m m ℂ) (ξ : m → Ω → ℂ)
    (ω : Ω) :
    randomQuadForm M ξ ω = (∑ j, star (ξ j ω) * M j j * ξ j ω) + offDiagQuadForm M ξ ω := by
  rw [randomQuadForm_def, offDiagQuadForm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦
    (Finset.add_sum_erase Finset.univ (fun k ↦ star (ξ j ω) * M j k * ξ k ω)
      (Finset.mem_univ j)).symm
end OffDiag
end RandomQuadraticFormDefs
section RandomQuadraticFormHelpers
variable {Ω m : Type*} [MeasurableSpace Ω] {P : Measure Ω}
private lemma memLp_two_mul_of_memLp_four {f g : Ω → ℂ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  exact hf.fun_mul hg

private lemma memLp_two_quad_entry (M : Matrix m m ℂ) {ξ : m → Ω → ℂ}
    (h4 : ∀ j, MemLp (ξ j) 4 P) (j k : m) :
    MemLp (fun ω ↦ star (ξ j ω) * M j k * ξ k ω) 2 P := by
  have hconst : MemLp (fun ω ↦ M j k * (star (ξ j ω) * ξ k ω)) 2 P :=
    (memLp_two_mul_of_memLp_four (h4 j).star (h4 k)).const_mul (M j k)
  rwa [show (fun ω ↦ M j k * (star (ξ j ω) * ξ k ω)) =
    fun ω ↦ star (ξ j ω) * M j k * ξ k ω from funext fun _ ↦ by ring] at hconst

private lemma integrable_mul_of_memLp_two {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  memLp_one_iff_integrable.mp (hf.fun_mul hg : MemLp (fun ω ↦ f ω * g ω) 1 P)

private lemma integral_star_eq_zero {f : Ω → ℂ} (hf : ∫ ω, f ω ∂P = 0) :
    ∫ ω, star (f ω) ∂P = 0 := by
  simpa [Complex.star_def, hf] using (integral_conj (f := f) (μ := P))

private lemma integral_offDiag_entry_eq_zero (M : Matrix m m ℂ) {ξ : m → Ω → ℂ}
    (hindep : iIndepFun ξ P) (hmean : ∀ j, ∫ ω, ξ j ω ∂P = 0) (h4 : ∀ j, MemLp (ξ j) 4 P)
    {j k : m} (hjk : k ≠ j) : ∫ ω, star (ξ j ω) * M j k * ξ k ω ∂P = 0 := by
  have hind_star : IndepFun (fun ω ↦ star (ξ j ω)) (ξ k) P :=
    (hindep.indepFun hjk.symm).comp Complex.continuous_conj.measurable measurable_id
  have hprod0 : ∫ ω, star (ξ j ω) * ξ k ω ∂P = 0 := by
    rw [hind_star.integral_fun_mul_eq_mul_integral (h4 j).star.aestronglyMeasurable
      (h4 k).aestronglyMeasurable, integral_star_eq_zero (hmean j), zero_mul]
  rw [show (fun ω ↦ star (ξ j ω) * M j k * ξ k ω) = fun ω ↦ M j k * (star (ξ j ω) * ξ k ω) from
    funext fun _ ↦ by ring, integral_const_mul, hprod0, mul_zero]

private lemma integral_triple_isolated {ξ : m → Ω → ℂ} (hindep : iIndepFun ξ P)
    (h4 : ∀ j, MemLp (ξ j) 4 P) {a b c r : m} (har : r ≠ a) (hbr : r ≠ b) (hcr : r ≠ c)
    {g₁ g₂ g₃ g₄ : ℂ → ℂ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hg₃ : Measurable g₃)
    (hg₄ : Measurable g₄) (ha₁ : AEStronglyMeasurable (fun ω ↦ g₁ (ξ a ω)) P)
    (ha₂ : AEStronglyMeasurable (fun ω ↦ g₂ (ξ b ω)) P)
    (ha₃ : AEStronglyMeasurable (fun ω ↦ g₃ (ξ c ω)) P)
    (ha₄ : AEStronglyMeasurable (fun ω ↦ g₄ (ξ r ω)) P) (h0 : ∫ ω, g₄ (ξ r ω) ∂P = 0) :
    ∫ ω, (g₁ (ξ a ω) * g₂ (ξ b ω) * g₃ (ξ c ω)) * g₄ (ξ r ω) ∂P = 0 := by
  classical
  have hind_tuple := hindep.indepFun_finset₀ {a, b, c} {r}
    (Finset.disjoint_singleton_right.mpr (by simp [har, hbr, hcr]))
    fun s ↦ (h4 s).aestronglyMeasurable.aemeasurable
  let φ : (({a, b, c} : Finset m) → ℂ) → ℂ := fun u ↦
    g₁ (u ⟨a, by simp⟩) * g₂ (u ⟨b, by simp⟩) * g₃ (u ⟨c, by simp⟩)
  let ψ : (({r} : Finset m) → ℂ) → ℂ := fun u ↦ g₄ (u ⟨r, by simp⟩)
  have hφ : Measurable φ := ((hg₁.comp (measurable_pi_apply _)).mul
    (hg₂.comp (measurable_pi_apply _))).mul (hg₃.comp (measurable_pi_apply _))
  have hψ : Measurable ψ := hg₄.comp (measurable_pi_apply _)
  have hind_prod : IndepFun (fun ω ↦ g₁ (ξ a ω) * g₂ (ξ b ω) * g₃ (ξ c ω))
      (fun ω ↦ g₄ (ξ r ω)) P := by
    simpa [Function.comp_def, φ, ψ] using hind_tuple.comp hφ hψ
  rw [hind_prod.integral_fun_mul_eq_mul_integral ((ha₁.mul ha₂).mul ha₃) ha₄, h0, mul_zero]

private lemma integral_fourfold_zero_of_unpaired {ξ : m → Ω → ℂ}
    (hindep : iIndepFun ξ P) (hmean : ∀ j, ∫ ω, ξ j ω ∂P = 0) (h4 : ∀ j, MemLp (ξ j) 4 P)
    {j k j' k' : m} (hj'k' : k' ≠ j')
    (hne_same : ¬ (j' = j ∧ k' = k)) (hne_swap : ¬ (j' = k ∧ k' = j)) :
    ∫ ω, (star (ξ j ω) * ξ k ω) * (ξ j' ω * star (ξ k' ω)) ∂P = 0 := by
  have hmc : Measurable (star : ℂ → ℂ) := Complex.continuous_conj.measurable
  have ha (r : m) := (h4 r).aestronglyMeasurable
  have has (r : m) := (h4 r).star.aestronglyMeasurable
  by_cases hj'j : j' = j
  · subst hj'j
    rw [show (fun ω ↦ (star (ξ j' ω) * ξ k ω) * (ξ j' ω * star (ξ k' ω))) =
      fun ω ↦ (star (ξ j' ω) * ξ k ω * ξ j' ω) * star (ξ k' ω) from funext fun _ ↦ by ring]
    exact integral_triple_isolated (a := j') (b := k) (c := j') (r := k')
      (g₁ := star) (g₂ := id) (g₃ := id) (g₄ := star) hindep h4
      hj'k' (fun h ↦ hne_same ⟨rfl, h⟩) hj'k'
      hmc measurable_id measurable_id hmc (has j') (ha k) (ha j') (has k')
      (integral_star_eq_zero (hmean k'))
  · by_cases hj'k : j' = k
    · subst hj'k
      rw [show (fun ω ↦ (star (ξ j ω) * ξ j' ω) * (ξ j' ω * star (ξ k' ω))) =
        fun ω ↦ (star (ξ j ω) * ξ j' ω * ξ j' ω) * star (ξ k' ω) from funext fun _ ↦ by ring]
      exact integral_triple_isolated (a := j) (b := j') (c := j') (r := k')
        (g₁ := star) (g₂ := id) (g₃ := id) (g₄ := star) hindep h4
        (fun h ↦ hne_swap ⟨rfl, h⟩) hj'k' hj'k'
        hmc measurable_id measurable_id hmc (has j) (ha j') (ha j') (has k')
        (integral_star_eq_zero (hmean k'))
    · rw [show (fun ω ↦ (star (ξ j ω) * ξ k ω) * (ξ j' ω * star (ξ k' ω))) =
        fun ω ↦ (star (ξ j ω) * ξ k ω * star (ξ k' ω)) * ξ j' ω from funext fun _ ↦ by ring]
      exact integral_triple_isolated (a := j) (b := k) (c := k') (r := j')
        (g₁ := star) (g₂ := id) (g₃ := star) (g₄ := id) hindep h4
        hj'j hj'k hj'k'.symm
        hmc measurable_id hmc measurable_id (has j) (ha k) (has k') (ha j') (hmean j')

private lemma integral_same_pair {ξ : m → Ω → ℂ} {σSq : ℝ} (hindep : iIndepFun ξ P)
    (hvar : ∀ j, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P = σSq) (h4 : ∀ j, MemLp (ξ j) 4 P) {j k : m} (hjk : k ≠ j) :
    ∫ ω, (star (ξ j ω) * ξ k ω) * (ξ j ω * star (ξ k ω)) ∂P = ((σSq ^ 2 : ℝ) : ℂ) := by
  have hsq_meas : Measurable (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hind_sq : IndepFun (fun ω ↦ ((‖ξ j ω‖ ^ 2 : ℝ) : ℂ)) (fun ω ↦ ((‖ξ k ω‖ ^ 2 : ℝ) : ℂ)) P :=
    (hindep.indepFun hjk.symm).comp hsq_meas hsq_meas
  have haesm (r : m) : AEStronglyMeasurable (fun ω ↦ ((‖ξ r ω‖ ^ 2 : ℝ) : ℂ)) P :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable ((h4 r).aestronglyMeasurable.norm.pow 2)
  have hnorm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [show (fun ω ↦ (star (ξ j ω) * ξ k ω) * (ξ j ω * star (ξ k ω))) =
      fun ω ↦ ((‖ξ j ω‖ ^ 2 : ℝ) : ℂ) * ((‖ξ k ω‖ ^ 2 : ℝ) : ℂ) from funext fun ω ↦ by
        linear_combination (star (ξ k ω) * ξ k ω) * hnorm_sq (ξ j ω) +
          ((‖ξ j ω‖ ^ 2 : ℝ) : ℂ) * hnorm_sq (ξ k ω),
    hind_sq.integral_fun_mul_eq_mul_integral (haesm j) (haesm k),
    integral_complex_ofReal, integral_complex_ofReal, hvar j, hvar k]; push_cast; ring

private lemma norm_integral_swap_pair_le {ξ : m → Ω → ℂ} {σSq : ℝ} (hindep : iIndepFun ξ P)
    (hvar : ∀ j, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P = σSq) (h4 : ∀ j, MemLp (ξ j) 4 P) {j k : m} (hjk : k ≠ j) :
    ‖∫ ω, (star (ξ j ω) * ξ k ω) * (ξ k ω * star (ξ j ω)) ∂P‖ ≤ σSq ^ 2 := by
  have hind_sq : IndepFun (fun ω ↦ star (ξ j ω) ^ 2) (fun ω ↦ ξ k ω ^ 2) P :=
    (hindep.indepFun hjk.symm).comp (Complex.continuous_conj.pow 2).measurable
      (continuous_pow 2).measurable
  have hbj : ‖∫ ω, star (ξ j ω) ^ 2 ∂P‖ ≤ σSq :=
    (norm_integral_le_integral_norm _).trans_eq ((integral_congr_ae
      (Filter.Eventually.of_forall fun _ ↦ by simp [norm_pow])).trans (hvar j))
  have hbk : ‖∫ ω, ξ k ω ^ 2 ∂P‖ ≤ σSq :=
    (norm_integral_le_integral_norm _).trans_eq ((integral_congr_ae
      (Filter.Eventually.of_forall fun _ ↦ by simp [norm_pow])).trans (hvar k))
  rw [show (fun ω ↦ (star (ξ j ω) * ξ k ω) * (ξ k ω * star (ξ j ω))) =
      fun ω ↦ star (ξ j ω) ^ 2 * ξ k ω ^ 2 from funext fun _ ↦ by ring,
    hind_sq.integral_fun_mul_eq_mul_integral ((h4 j).star.aestronglyMeasurable.pow 2)
      ((h4 k).aestronglyMeasurable.pow 2), norm_mul]
  exact (mul_le_mul hbj hbk (norm_nonneg _) ((norm_nonneg _).trans hbj)).trans_eq (sq σSq).symm

/-- Under `MemLp (ξ j) 4 P`, `randomQuadForm M ξ` belongs to `L²(P)`. -/
theorem memLp_randomQuadForm [Fintype m] (M : Matrix m m ℂ) {ξ : m → Ω → ℂ}
    (h4 : ∀ j, MemLp (ξ j) 4 P) : MemLp (randomQuadForm M ξ) 2 P :=
  memLp_finsetSum Finset.univ fun j _ ↦
    memLp_finsetSum Finset.univ fun k _ ↦ memLp_two_quad_entry M h4 j k

/-- Under `MemLp (ξ j) 4 P`, `offDiagQuadForm M ξ` belongs to `L²(P)`. -/
theorem memLp_offDiagQuadForm [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) {ξ : m → Ω → ℂ}
    (h4 : ∀ j, MemLp (ξ j) 4 P) : MemLp (offDiagQuadForm M ξ) 2 P :=
  memLp_finsetSum Finset.univ fun j _ ↦
    memLp_finsetSum (Finset.univ.erase j) fun k _ ↦ memLp_two_quad_entry M h4 j k
end RandomQuadraticFormHelpers
section RandomQuadraticFormMoments
variable {Ω m : Type*} [MeasurableSpace Ω] [Fintype m] {P : Measure Ω}
/-- Under `MemLp (ξ j) 4 P`, `randomQuadForm M ξ` is integrable on any finite measure space. -/
theorem integrable_randomQuadForm [IsFiniteMeasure P] (M : Matrix m m ℂ) {ξ : m → Ω → ℂ}
    (h4 : ∀ j, MemLp (ξ j) 4 P) : Integrable (randomQuadForm M ξ) P :=
  (memLp_randomQuadForm M h4).integrable one_le_two
section DecidableMoments
variable [DecidableEq m]
/-- Under `MemLp (ξ j) 4 P`, `offDiagQuadForm M ξ` is integrable on any finite measure space. -/
theorem integrable_offDiagQuadForm [IsFiniteMeasure P] (M : Matrix m m ℂ) {ξ : m → Ω → ℂ}
    (h4 : ∀ j, MemLp (ξ j) 4 P) : Integrable (offDiagQuadForm M ξ) P :=
  (memLp_offDiagQuadForm M h4).integrable one_le_two

/-- Centered mutually independent `L⁴` variables give `∫ ω, offDiagQuadForm M ξ ω ∂P = 0`. -/
theorem integral_offDiagQuadForm (M : Matrix m m ℂ) {ξ : m → Ω → ℂ}
    (hindep : iIndepFun ξ P) (hmean : ∀ j, ∫ ω, ξ j ω ∂P = 0) (h4 : ∀ j, MemLp (ξ j) 4 P) :
    ∫ ω, offDiagQuadForm M ξ ω ∂P = 0 := by
  let := hindep.isProbabilityMeasure
  change ∫ ω, (∑ j, ∑ k ∈ Finset.univ.erase j, star (ξ j ω) * M j k * ξ k ω) ∂P = 0
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ (memLp_two_quad_entry M h4 j k).integrable one_le_two]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_finsetSum (Finset.univ.erase j) fun k _ ↦
    (memLp_two_quad_entry M h4 j k).integrable one_le_two]
  exact Finset.sum_eq_zero fun k hk ↦
    integral_offDiag_entry_eq_zero M hindep hmean h4 (Finset.mem_erase.mp hk).1
end DecidableMoments
/-- Expectation `∫ ω, randomQuadForm M ξ ω ∂P = σSq * M.trace` for centered `L⁴` variables. -/
theorem integral_randomQuadForm (M : Matrix m m ℂ) {ξ : m → Ω → ℂ} {σSq : ℝ}
    (hindep : iIndepFun ξ P) (hmean : ∀ j, ∫ ω, ξ j ω ∂P = 0)
    (hvar : ∀ j, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P = σSq) (h4 : ∀ j, MemLp (ξ j) 4 P) :
    ∫ ω, randomQuadForm M ξ ω ∂P = (σSq : ℂ) * M.trace := by
  classical
  let := hindep.isProbabilityMeasure
  have hdecomp : randomQuadForm M ξ =
      (fun ω ↦ ∑ j, star (ξ j ω) * M j j * ξ j ω) + offDiagQuadForm M ξ :=
    funext (randomQuadForm_eq_sum_diag_add_offDiagQuadForm M ξ)
  have hint_diag : Integrable (fun ω ↦ ∑ j, star (ξ j ω) * M j j * ξ j ω) P :=
    integrable_finsetSum _ fun j _ ↦ (memLp_two_quad_entry M h4 j j).integrable one_le_two
  change ∫ ω, (randomQuadForm M ξ) ω ∂P = _
  rw [hdecomp, Pi.add_def, integral_add hint_diag (integrable_offDiagQuadForm M h4),
    integral_offDiagQuadForm M hindep hmean h4, add_zero,
    integral_finsetSum Finset.univ fun j _ ↦ (memLp_two_quad_entry M h4 j j).integrable one_le_two]
  have hdiag (j : m) : ∫ ω, star (ξ j ω) * M j j * ξ j ω ∂P = M j j * (σSq : ℂ) := by
    rw [show (fun ω ↦ star (ξ j ω) * M j j * ξ j ω) =
        fun ω ↦ M j j * ((‖ξ j ω‖ ^ 2 : ℝ) : ℂ) from funext fun ω ↦ by
      have hsq : star (ξ j ω) * ξ j ω = ((‖ξ j ω‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      linear_combination M j j * hsq, integral_const_mul, integral_complex_ofReal, hvar j]
  simp_rw [hdiag, ← Finset.sum_mul, mul_comm]; rfl
section DecidableMoments
variable [DecidableEq m]
private lemma sum_offDiag_filter {M : Type*} [AddCommMonoid M] (f : m × m → M) :
    (∑ p ∈ Finset.univ.filter (fun p : m × m ↦ p.2 ≠ p.1), f p) =
      ∑ j, ∑ k ∈ Finset.univ.erase j, f (j, k) := by
  rw [show Finset.univ.filter (fun p : m × m ↦ p.2 ≠ p.1) =
    (Finset.univ ×ˢ Finset.univ).filter (fun p : m × m ↦ p.2 ≠ p.1) by ext ⟨j, k⟩; simp,
    Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, show Finset.univ.filter (· ≠ j) = Finset.univ.erase j by ext; simp]

/-- Second-moment (variance) upper bound for `offDiagQuadForm` in centered independent `L⁴`
variables with common second moment `σSq`. -/
theorem integral_norm_offDiagQuadForm_sq_le (M : Matrix m m ℂ) {ξ : m → Ω → ℂ} {σSq : ℝ}
    (hindep : iIndepFun ξ P) (hmean : ∀ j, ∫ ω, ξ j ω ∂P = 0)
    (hvar : ∀ j, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P = σSq) (h4 : ∀ j, MemLp (ξ j) 4 P) :
    ∫ ω, ‖offDiagQuadForm M ξ ω‖ ^ 2 ∂P ≤
      2 * σSq ^ 2 * ∑ j, ∑ k ∈ Finset.univ.erase j, ‖M j k‖ ^ 2 := by
  let S : Finset (m × m) := Finset.univ.filter fun p ↦ p.2 ≠ p.1
  let term : m × m → Ω → ℂ := fun p ω ↦ M p.1 p.2 * (star (ξ p.1 ω) * ξ p.2 ω)
  have hoff_eq (ω : Ω) : offDiagQuadForm M ξ ω = ∑ p ∈ S, term p ω := by
    rw [offDiagQuadForm_def, sum_offDiag_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp only [term]; ring
  have hterm_lp (p : m × m) : MemLp (term p) 2 P := by
    have h := memLp_two_quad_entry M h4 p.1 p.2
    rwa [show (fun ω ↦ star (ξ p.1 ω) * M p.1 p.2 * ξ p.2 ω) = term p from
      funext fun _ ↦ by dsimp only [term]; ring] at h
  have hpair_int (p q : m × m) : Integrable (fun ω ↦ term p ω * conj (term q ω)) P :=
    integrable_mul_of_memLp_two (hterm_lp p) (hterm_lp q).star
  have hcomplex_eq : ((∫ ω, ‖offDiagQuadForm M ξ ω‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ q ∈ S, ∫ ω, term p ω * conj (term q ω) ∂P := by
    rw [← integral_complex_ofReal, show (fun ω ↦ ((‖offDiagQuadForm M ξ ω‖ ^ 2 : ℝ) : ℂ)) =
        fun ω ↦ ∑ p ∈ S, ∑ q ∈ S, term p ω * conj (term q ω) from funext fun ω ↦ by
        rw [hoff_eq ω, Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_sum, Finset.mul_sum],
      integral_finsetSum S fun p _ ↦ integrable_finsetSum S fun q _ ↦ hpair_int p q]
    exact Finset.sum_congr rfl fun p _ ↦ integral_finsetSum S fun q _ ↦ hpair_int p q
  rw [show ∫ ω, ‖offDiagQuadForm M ξ ω‖ ^ 2 ∂P =
      ‖∑ p ∈ S, ∑ q ∈ S, ∫ ω, term p ω * conj (term q ω) ∂P‖ by
      simpa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] using
        congrArg norm hcomplex_eq,
    ← sum_offDiag_filter (fun p ↦ ‖M p.1 p.2‖ ^ 2)]
  have hpair_mul (p q : m × m) : (fun ω ↦ term p ω * conj (term q ω)) =
      fun ω ↦ (M p.1 p.2 * conj (M q.1 q.2)) *
        ((star (ξ p.1 ω) * ξ p.2 ω) * (ξ q.1 ω * star (ξ q.2 ω))) := funext fun _ ↦ by
    simp only [term, Complex.star_def, map_mul, conj_conj]; ring
  have hinner_bound (p : m × m) (hp : p ∈ S) :
      ‖∑ q ∈ S, ∫ ω, term p ω * conj (term q ω) ∂P‖ ≤
        σSq ^ 2 * ‖M p.1 p.2‖ ^ 2 + σSq ^ 2 * (‖M p.1 p.2‖ * ‖M p.2 p.1‖) := by
    have hjk : p.2 ≠ p.1 := (Finset.mem_filter.mp hp).2
    let p_swap : m × m := (p.2, p.1)
    have hp_swap : p_swap ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk.symm⟩
    have hp_ne_swap : p_swap ≠ p := fun h ↦ hjk (congrArg Prod.fst h)
    have hvanish (q : m × m) (hq : q ∈ S) (hqp : q ≠ p) (hqswap : q ≠ p_swap) :
        ∫ ω, term p ω * conj (term q ω) ∂P = 0 := by
      rw [hpair_mul p q, integral_const_mul, integral_fourfold_zero_of_unpaired hindep hmean h4
        (Finset.mem_filter.mp hq).2 (fun ⟨h1, h2⟩ ↦ hqp (Prod.ext h1 h2))
        (fun ⟨h1, h2⟩ ↦ hqswap (Prod.ext h1 h2)), mul_zero]
    have hcollapse : (∑ q ∈ S, ∫ ω, term p ω * conj (term q ω) ∂P) =
        (∫ ω, term p ω * conj (term p ω) ∂P) + (∫ ω, term p ω * conj (term p_swap ω) ∂P) := by
      rw [← Finset.add_sum_erase S _ hp]; congr 1
      rw [← Finset.add_sum_erase (S.erase p) _ (Finset.mem_erase.mpr ⟨hp_ne_swap, hp_swap⟩),
        Finset.sum_eq_zero fun q hq ↦ by
          have hq1 := Finset.mem_erase.mp hq; have hq2 := Finset.mem_erase.mp hq1.2
          exact hvanish q hq2.2 hq2.1 hq1.1, add_zero]
    have hsame_val : ‖∫ ω, term p ω * conj (term p ω) ∂P‖ = σSq ^ 2 * ‖M p.1 p.2‖ ^ 2 := by
      rw [hpair_mul p p, integral_const_mul, integral_same_pair hindep hvar h4 hjk, norm_mul,
        norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg σSq)]; ring
    have hswap_val : ‖∫ ω, term p ω * conj (term p_swap ω) ∂P‖ ≤
        σSq ^ 2 * (‖M p.1 p.2‖ * ‖M p.2 p.1‖) := by
      rw [hpair_mul p p_swap, integral_const_mul, norm_mul, norm_mul, RCLike.norm_conj,
        mul_comm (σSq ^ 2)]
      exact mul_le_mul_of_nonneg_left (norm_integral_swap_pair_le hindep hvar h4 hjk)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hcollapse]; exact (norm_add_le _ _).trans (by rw [hsame_val]; linarith [hswap_val])
  have hswap_sum : (∑ p ∈ S, ‖M p.2 p.1‖ ^ 2) = ∑ p ∈ S, ‖M p.1 p.2‖ ^ 2 :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  calc ‖∑ p ∈ S, ∑ q ∈ S, ∫ ω, term p ω * conj (term q ω) ∂P‖
      ≤ ∑ p ∈ S, (σSq ^ 2 * ‖M p.1 p.2‖ ^ 2 + σSq ^ 2 * (‖M p.1 p.2‖ * ‖M p.2 p.1‖)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hinner_bound)
    _ ≤ ∑ p ∈ S, (σSq ^ 2 * ‖M p.1 p.2‖ ^ 2 +
          σSq ^ 2 * ((‖M p.1 p.2‖ ^ 2 + ‖M p.2 p.1‖ ^ 2) / 2)) :=
        Finset.sum_le_sum fun p _ ↦ add_le_add_right
          (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖M p.1 p.2‖ - ‖M p.2 p.1‖)])
            (sq_nonneg σSq)) _
    _ = 2 * σSq ^ 2 * ∑ p ∈ S, ‖M p.1 p.2‖ ^ 2 := by
        simp_rw [show ∀ p : m × m,
            σSq ^ 2 * ‖M p.1 p.2‖ ^ 2 + σSq ^ 2 * ((‖M p.1 p.2‖ ^ 2 + ‖M p.2 p.1‖ ^ 2) / 2) =
              (3 / 2 * σSq ^ 2) * ‖M p.1 p.2‖ ^ 2 + (1 / 2 * σSq ^ 2) * ‖M p.2 p.1‖ ^ 2
          from fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum, hswap_sum]; ring
end DecidableMoments
end RandomQuadraticFormMoments

/-! ### Non-vacuity and non-tautology witnesses -/
/-- Active positive witness for quantitative semicircle stability at `a = 0`, `v = 1`, `z = I`. -/
theorem exists_semicircle_stability_witness :
    ∃ (a : ℝ) (v : ℝ≥0) (z w : ℂ), 0 < v ∧ 0 < z.im ∧ 0 ≤ w.im ∧
      (v : ℝ) * ‖w - resolventTransform (semicircleReal a v) z‖ ≤
        ‖semicircleStabilityDenom a v z‖ / 2 ∧
      semicircleResidual a v z w = 0 ∧ (semicircleUnstableRoot a v z).im < 0 := by
  have hz : 0 < I.im := by simp
  refine ⟨0, 1, I, resolventTransform (semicircleReal 0 1) I, zero_lt_one, hz,
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le, ?_,
    semicircleResidual_at_resolventTransform hz, im_semicircleUnstableRoot_neg zero_lt_one hz⟩
  rw [sub_self, norm_zero, mul_zero]; exact div_nonneg (norm_nonneg _) zero_le_two

/-- Non-tautology witness where `semicircleResidual a v z w ≠ 0` in the upper half-plane. -/
theorem exists_semicircleResidual_ne_zero :
    ∃ (a : ℝ) (v : ℝ≥0) (z w : ℂ),
      0 < v ∧ 0 < z.im ∧ 0 ≤ w.im ∧ semicircleResidual a v z w ≠ 0 := by
  refine ⟨0, 1, I, 0, zero_lt_one, by simp, le_rfl, ?_⟩
  rw [semicircleResidual_zero_right]; exact one_ne_zero

/-- Active `Fin 2` witness on `(Fin 2 → Bool)` for off-diagonal random quadratic-form expectation
and variance bounds with `σSq = 1` and nonzero off-diagonal matrix `M`. -/
theorem exists_offDiagQuadForm_variance_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (P : ProbabilityMeasure (Fin 2 → Bool))
      (ξ : Fin 2 → (Fin 2 → Bool) → ℂ),
      M 0 1 ≠ 0 ∧ iIndepFun ξ (P : Measure (Fin 2 → Bool)) ∧
      (∀ j, ∫ ω, ξ j ω ∂(P : Measure (Fin 2 → Bool)) = 0) ∧
      (∀ j, ∫ ω, ‖ξ j ω‖ ^ 2 ∂(P : Measure (Fin 2 → Bool)) = (1 : ℝ)) ∧
      (∀ j, MemLp (ξ j) 4 (P : Measure (Fin 2 → Bool))) ∧
      ∫ ω, offDiagQuadForm M ξ ω ∂(P : Measure (Fin 2 → Bool)) = 0 ∧
      ∫ ω, ‖offDiagQuadForm M ξ ω‖ ^ 2 ∂(P : Measure (Fin 2 → Bool)) ≤
        2 * (1 : ℝ) ^ 2 * ∑ j, ∑ k ∈ Finset.univ.erase j, ‖M j k‖ ^ 2 := by
  let μ0 : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have hμ0_univ : μ0 Set.univ = 1 := by
    simp only [μ0, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    norm_num [ENNReal.inv_mul_cancel]
  let : IsProbabilityMeasure μ0 := ⟨hμ0_univ⟩
  let P0 : Measure (Fin 2 → Bool) := Measure.pi fun _ ↦ μ0
  let P : ProbabilityMeasure (Fin 2 → Bool) := ⟨P0, inferInstance⟩
  let sgn : Bool → ℂ := fun b ↦ if b then 1 else -1
  let ξ : Fin 2 → (Fin 2 → Bool) → ℂ := fun j ω ↦ sgn (ω j)
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun j k ↦ if j = 0 ∧ k = 1 then 1 else 0
  have hcoe : (P : Measure (Fin 2 → Bool)) = P0 := rfl
  have hindep : iIndepFun ξ (P : Measure (Fin 2 → Bool)) := by
    rw [hcoe]; exact iIndepFun_pi fun _ ↦ (measurable_of_countable sgn).aemeasurable
  have hnorm_one (j : Fin 2) (ω : Fin 2 → Bool) : ‖ξ j ω‖ = 1 := by
    dsimp only [ξ, sgn]; split_ifs <;> simp
  have h4 (j : Fin 2) : MemLp (ξ j) 4 (P : Measure (Fin 2 → Bool)) :=
    MemLp.of_bound ((measurable_of_countable sgn).comp (measurable_pi_apply j)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ (hnorm_one j ω).le)
  have hmean (j : Fin 2) : ∫ ω, ξ j ω ∂(P : Measure (Fin 2 → Bool)) = 0 := by
    rw [hcoe]
    have hmap : ∫ ω, sgn (ω j) ∂P0 = ∫ b, sgn b ∂μ0 := by
      rw [← (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μ0) j).map_eq,
        integral_map (measurable_pi_apply j).aemeasurable
          (measurable_of_countable sgn).aestronglyMeasurable]
    rw [hmap, integral_smul_measure,
      integral_add_measure (integrable_dirac (by simp [sgn])) (integrable_dirac (by simp [sgn])),
      integral_dirac _ true, integral_dirac _ false]; simp [sgn]
  have hvar (j : Fin 2) : ∫ ω, ‖ξ j ω‖ ^ 2 ∂(P : Measure (Fin 2 → Bool)) = 1 := by simp [hnorm_one]
  exact ⟨M, P, ξ, by simp [M], hindep, hmean, hvar, h4,
    integral_offDiagQuadForm M hindep hmean h4,
    integral_norm_offDiagQuadForm_sq_le M hindep hmean hvar h4⟩
end ProbabilityTheory
end

