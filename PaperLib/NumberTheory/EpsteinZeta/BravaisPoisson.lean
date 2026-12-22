module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Shifted Gaussian Fourier Transform and Bravais Lattice Poisson Summation

Multi-dimensional shifted Gaussian Fourier transforms, integer-lattice Jacobi--Poisson summation,
and Poisson summation over general non-degenerate real Bravais lattices `A ℤ^n` and dual lattices
`A⁻¹ᵀ ℤ^n`.

## Main declarations

* `MeasureTheory.integral_cexp_neg_pi_norm_sub_sq_mul_cexp_neg_two_pi_I_inner`: Fourier transform of
  a shifted isotropic Gaussian on `EuclideanSpace ℝ (Fin n)`.
* `MeasureTheory.integral_cexp_neg_pi_sum_sub_sq_mul_cexp_neg_two_pi_I_sum`: coordinate-space form
  of the shifted isotropic Gaussian Fourier transform on `Fin n → ℝ`.
* `Complex.tsum_exp_neg_pi_norm_sub_sq_int`: complex multi-dimensional shifted Gaussian
  Jacobi--Poisson summation on `Fin n → ℤ`.
* `Real.tsum_exp_neg_pi_norm_sub_sq_int`: real cosine form of multi-dimensional shifted Gaussian
  Jacobi--Poisson summation on `Fin n → ℤ`.
* `Matrix.summable_bravais_gaussian_primal`: absolute summability of the shifted Gaussian series
  over a non-degenerate primal Bravais lattice `A ℤ^n`.
* `Matrix.summable_bravais_gaussian_dual`: absolute summability of the oscillatory dual-lattice
  Gaussian series over `A⁻¹ᵀ ℤ^n`.
* `Matrix.bravais_gaussian_poisson_summation`: Poisson summation identity relating a shifted
  isotropic Gaussian sum over `A ℤ^n` to its dual sum over `A⁻¹ᵀ ℤ^n`.
* `Matrix.bravais_gaussian_poisson_summation_euclidean`: `EuclideanSpace ℝ (Fin n)` form of
  Bravais lattice Gaussian Poisson summation.

## References

* Andreas A. Buchheit, Jonathan K. Busse, Torsten Keßler, Filipp N. Rybakov, *Zeta expansion for
  long-range interactions under periodic boundary conditions with applications to
  micromagnetics*, arXiv:2509.26274 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix

/-! ### Private helpers for product sums and 1D shifted Jacobi--Poisson summation -/

private lemma re_ofReal_mul_I (x : ℝ) : (((x : ℝ) : ℂ) * Complex.I).re = 0 := by simp

private lemma summable_pi_prod_of_summable_norm {n : ℕ} {f : Fin n → ℤ → ℂ}
    (hf : ∀ i, Summable fun k ↦ ‖f i k‖) :
    Summable fun m : Fin n → ℤ ↦ ∏ i, f i (m i) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    have hpair := summable_mul_of_summable_norm (hf 0) (ih fun j ↦ hf j.succ).norm
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)).summable_iff]
    exact hpair.congr fun p ↦ by simp [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ]

private lemma tsum_pi_prod_of_summable_norm {n : ℕ} {f : Fin n → ℤ → ℂ}
    (hf : ∀ i, Summable fun k ↦ ‖f i k‖) :
    (∑' m : Fin n → ℤ, ∏ i, f i (m i)) = ∏ i, ∑' k : ℤ, f i k := by
  induction n with
  | zero => rw [Fin.prod_univ_zero, tsum_fintype]; simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)).tsum_eq]
    simp only [Fin.consEquiv_apply]
    have hcongr :
        (∑' p : ℤ × (Fin n → ℤ),
            ∏ i : Fin (n + 1), f i (Fin.cons (α := fun _ ↦ ℤ) p.1 p.2 i)) =
          ∑' p : ℤ × (Fin n → ℤ), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) :=
      tsum_congr fun p ↦ by simp [Fin.prod_univ_succ]
    have hrest : Summable fun m : Fin n → ℤ ↦ ‖∏ j : Fin n, f j.succ (m j)‖ :=
      (summable_pi_prod_of_summable_norm fun j ↦ hf j.succ).norm
    rw [hcongr, ← tsum_mul_tsum_of_summable_norm (hf 0) hrest,
      ih (fun j ↦ hf j.succ), Fin.prod_univ_succ]

private lemma summable_norm_cexp_neg_pi_mul_sub_sq_int (u : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℤ ↦ ‖Complex.exp (-Real.pi * c * ((k : ℝ) - u) ^ 2)‖ := by
  have ha : (-(Real.pi : ℂ) * (c : ℂ)).re < 0 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    nlinarith [Real.pi_pos]
  have hdom :=
    (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact (a := -(Real.pi : ℂ) * (c : ℂ))
      ha (2 * Real.pi * (c : ℂ) * (u : ℂ)) (-2)).isBigO
  have hdom' := hdom.const_mul_left ‖Complex.exp (-Real.pi * (c : ℂ) * (u : ℂ) ^ 2)‖
  have hint := (summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    (hdom'.comp_tendsto Int.tendsto_coe_cofinite)).norm
  refine hint.congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  have hcast : -Real.pi * (c : ℂ) * (((k : ℝ) : ℂ) - (u : ℂ)) ^ 2 =
      (-Real.pi * (c : ℂ) * (u : ℂ) ^ 2) +
        (-(Real.pi : ℂ) * (c : ℂ) * (k : ℝ) ^ 2 + 2 * Real.pi * (c : ℂ) * (u : ℂ) * (k : ℝ)) := by
    push_cast; ring
  conv_rhs => rw [hcast, Complex.exp_add, norm_mul]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

private lemma summable_exp_neg_mul_sq_int {α : ℝ} (hα : 0 < α) :
    Summable fun r : ℤ ↦ Real.exp (-α * (r : ℝ) ^ 2) := by
  refine (summable_norm_cexp_neg_pi_mul_sub_sq_int 0 (div_pos hα Real.pi_pos)).congr fun r ↦ ?_
  have harg :
      -Real.pi * (α / Real.pi : ℝ) * (((r : ℝ) - 0 : ℝ) : ℂ) ^ 2 =
        ((-α * (r : ℝ) ^ 2 : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp; ring
  simp only [sub_zero, Complex.ofReal_zero] at harg ⊢
  rw [harg, Complex.norm_exp, Complex.ofReal_re]

private lemma cexp_neg_pi_mul_sub_sq_tsum_int (u : ℝ) {c : ℝ} (hc : 0 < c) :
    ∑' k : ℤ, Complex.exp (-Real.pi * c * ((k : ℝ) - u) ^ 2) =
      (c : ℂ) ^ (-(1 / 2 : ℂ)) *
        ∑' l : ℤ,
          Complex.exp (-2 * Real.pi * Complex.I * (l : ℝ) * u) *
            Complex.exp (-Real.pi / c * (l : ℝ) ^ 2) := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hsplit : ∀ k : ℤ,
      Complex.exp (-Real.pi * c * ((k : ℝ) - u) ^ 2) =
        Complex.exp (-Real.pi * (c : ℂ) * (u : ℂ) ^ 2) *
          Complex.exp
            (-Real.pi * (c : ℂ) * (k : ℂ) ^ 2 + 2 * Real.pi * ((c * u : ℝ) : ℂ) * (k : ℂ)) := by
    intro k
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hsplit, tsum_mul_left]
  rw [Complex.tsum_exp_neg_quadratic (a := (c : ℂ)) (by simpa using hc) ((c * u : ℝ) : ℂ)]
  have hpow : (1 : ℂ) / (c : ℂ) ^ (1 / 2 : ℂ) = (c : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [one_div, Complex.cpow_neg]
  rw [hpow, mul_left_comm, ← tsum_mul_left]
  congr 2 with l
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; field_simp
  linear_combination -(c : ℂ) ^ 2 * (u : ℂ) ^ 2 * Complex.I_sq

/-! ### Shifted multi-dimensional Gaussian Fourier transform -/

namespace MeasureTheory

/-- **Shifted $n$-dimensional Gaussian Fourier transform**: for `r ξ : EuclideanSpace ℝ (Fin n)`
and `0 < lam`, `0 < t`,
`∫ x, exp (-π * ‖x - r‖ ^ 2 * t ^ 2 / lam ^ 2) * exp (-2 * π * I * inner ℝ ξ x)
  = (lam / t) ^ n * exp (-2 * π * I * inner ℝ ξ r) * exp (-π * ‖ξ‖ ^ 2 * lam ^ 2 / t ^ 2)`. -/
theorem integral_cexp_neg_pi_norm_sub_sq_mul_cexp_neg_two_pi_I_inner {n : ℕ}
    (r ξ : EuclideanSpace ℝ (Fin n)) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-Real.pi * ‖x - r‖ ^ 2 * t ^ 2 / lam ^ 2) *
          Complex.exp (-2 * Real.pi * Complex.I * inner ℝ ξ x) =
      ((lam / t : ℝ) : ℂ) ^ n * Complex.exp (-2 * Real.pi * Complex.I * inner ℝ ξ r) *
        Complex.exp (-Real.pi * ‖ξ‖ ^ 2 * lam ^ 2 / t ^ 2) := by
  let b : ℂ := ((Real.pi * t ^ 2 / lam ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by dsimp only [b]; rw [Complex.ofReal_re]; positivity
  have htrans :
      (∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-Real.pi * ‖x - r‖ ^ 2 * t ^ 2 / lam ^ 2) *
          Complex.exp (-2 * Real.pi * Complex.I * inner ℝ ξ x)) =
      Complex.exp (-2 * Real.pi * Complex.I * inner ℝ ξ r) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          Complex.exp (-b * ‖y‖ ^ 2 + (-2 * Real.pi * Complex.I) * inner ℝ ξ y) := by
    rw [← integral_const_mul, ← integral_add_right_eq_self _ r]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right, inner_add_right, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp [b]; push_cast; ring
  rw [htrans,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb
      (-2 * Real.pi * Complex.I) ξ,
    Fintype.card_fin]
  have hpref : ((Real.pi : ℂ) / b) ^ ((n : ℂ) / 2) = ((lam / t : ℝ) : ℂ) ^ n := by
    have hdiv : (Real.pi : ℂ) / b = (((lam / t) ^ 2 : ℝ) : ℂ) := by
      dsimp [b]; rw [← Complex.ofReal_div]; congr 1; field_simp
    rw [hdiv, ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (sq_nonneg _), ← Complex.ofReal_pow]
    congr 1
    rw [← Real.rpow_natCast (lam / t) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hexp :
      (-2 * Real.pi * Complex.I) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (4 * b) =
        -Real.pi * (‖ξ‖ : ℂ) ^ 2 * (lam : ℂ) ^ 2 / (t : ℂ) ^ 2 := by
    dsimp [b]; push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hlam' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    field_simp; rw [Complex.I_sq]; ring
  rw [hpref, hexp]; ring

/-- Coordinate-space form of the shifted $n$-dimensional Gaussian Fourier transform on
`Fin n → ℝ`. -/
theorem integral_cexp_neg_pi_sum_sub_sq_mul_cexp_neg_two_pi_I_sum {n : ℕ}
    (r ξ : Fin n → ℝ) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    ∫ x : Fin n → ℝ,
        Complex.exp (-Real.pi * (∑ i, (x i - r i) ^ 2) * t ^ 2 / lam ^ 2) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i, ξ i * x i) =
      ((lam / t : ℝ) : ℂ) ^ n * Complex.exp (-2 * Real.pi * Complex.I * ∑ i, ξ i * r i) *
        Complex.exp (-Real.pi * (∑ i, ξ i ^ 2) * lam ^ 2 / t ^ 2) := by
  let re : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 r
  let ξe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ξ
  have hnorm_sub : ∀ x : Fin n → ℝ, ‖WithLp.toLp 2 x - re‖ ^ 2 = ∑ i, (x i - r i) ^ 2 := by
    intro x; rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [re, Real.norm_eq_abs, sq_abs]
  have hnorm_ξ : ‖ξe‖ ^ 2 = ∑ i, ξ i ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [ξe, Real.norm_eq_abs, sq_abs]
  have hinner : ∀ x : Fin n → ℝ, inner ℝ ξe (WithLp.toLp 2 x) = ∑ i, ξ i * x i := by
    intro x; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [ξe, mul_comm]
  have hinner_r : inner ℝ ξe re = ∑ i, ξ i * r i := hinner r
  have hint := integral_cexp_neg_pi_norm_sub_sq_mul_cexp_neg_two_pi_I_inner re ξe hlam ht
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding] at hint
  have hmap_lhs :
      (∫ x : Fin n → ℝ,
          Complex.exp (-Real.pi * ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) x - re‖ ^ 2 *
            t ^ 2 / lam ^ 2) *
            Complex.exp (-2 * Real.pi * Complex.I *
              inner ℝ ξe (MeasurableEquiv.toLp 2 (Fin n → ℝ) x))) =
        ∫ x : Fin n → ℝ,
          Complex.exp (-Real.pi * (∑ i, (x i - r i) ^ 2) * t ^ 2 / lam ^ 2) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i, ξ i * x i) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [MeasurableEquiv.toLp_apply, ← Complex.ofReal_pow, hnorm_sub x, hinner x])
  change (∫ x : Fin n → ℝ,
      Complex.exp (-Real.pi * ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) x - re‖ ^ 2 *
        t ^ 2 / lam ^ 2) *
        Complex.exp (-2 * Real.pi * Complex.I *
          inner ℝ ξe (MeasurableEquiv.toLp 2 (Fin n → ℝ) x))) = _ at hint
  rw [hmap_lhs, ← Complex.ofReal_pow (‖ξe‖) 2, hnorm_ξ, hinner_r] at hint
  exact hint

end MeasureTheory

/-! ### Multi-dimensional shifted Gaussian Jacobi--Poisson summation -/

namespace Complex

/-- **Multi-dimensional shifted Gaussian Jacobi--Poisson summation**: for `y : Fin n → ℝ` and
`0 < c`,
`∑' m : Fin n → ℤ, exp (-π * c * ∑ i, (m i - y i) ^ 2)
  = c ^ (-n / 2) * ∑' l : Fin n → ℤ,
      exp (-2 * π * I * ∑ i, l i * y i) * exp (-π / c * ∑ i, l i ^ 2)`. -/
theorem tsum_exp_neg_pi_norm_sub_sq_int {n : ℕ} (y : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    ∑' m : Fin n → ℤ, Complex.exp (-Real.pi * c * ∑ i, ((m i : ℝ) - y i) ^ 2) =
      (c : ℂ) ^ (-(n : ℂ) / 2) *
        ∑' l : Fin n → ℤ,
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i, (l i : ℝ) * y i) *
            Complex.exp (-Real.pi / c * ∑ i, (l i : ℝ) ^ 2) := by
  let f : Fin n → ℤ → ℂ := fun i k ↦ Complex.exp (-Real.pi * c * ((k : ℝ) - y i) ^ 2)
  let g : Fin n → ℤ → ℂ := fun i l ↦
    Complex.exp (-2 * Real.pi * Complex.I * (l : ℝ) * y i) *
      Complex.exp (-Real.pi / c * (l : ℝ) ^ 2)
  have hf : ∀ i, Summable fun k ↦ ‖f i k‖ := fun i ↦
    summable_norm_cexp_neg_pi_mul_sub_sq_int (y i) hc
  have hg : ∀ i, Summable fun l ↦ ‖g i l‖ := fun i ↦ by
    refine (summable_norm_cexp_neg_pi_mul_sub_sq_int 0 (inv_pos.mpr hc)).congr fun l ↦ ?_
    dsimp [g]
    have hnorm1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (y i : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, show -2 * Real.pi * Complex.I * (l : ℂ) * (y i : ℂ) =
        ((-2 * Real.pi * (l : ℝ) * y i : ℝ) : ℂ) * Complex.I by push_cast; ring,
        re_ofReal_mul_I, Real.exp_zero]
    rw [norm_mul, hnorm1, one_mul]; congr 2; push_cast; ring
  have hlhs :
      (∑' m : Fin n → ℤ, Complex.exp (-Real.pi * c * ∑ i, ((m i : ℝ) - y i) ^ 2)) =
        ∏ i : Fin n, ∑' k : ℤ, f i k := by
    rw [← tsum_pi_prod_of_summable_norm hf]
    refine tsum_congr fun m ↦ ?_
    dsimp [f]; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]
  have hrhs :
      (∑' l : Fin n → ℤ,
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i, (l i : ℝ) * y i) *
          Complex.exp (-Real.pi / c * ∑ i, (l i : ℝ) ^ 2)) =
        ∏ i : Fin n, ∑' l : ℤ, g i l := by
    rw [← tsum_pi_prod_of_summable_norm hg]
    refine tsum_congr fun l ↦ ?_
    dsimp [g]; rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]; congr 2
    · push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    · push_cast; rw [Finset.mul_sum]
  have h1d : ∀ i : Fin n, (∑' k : ℤ, f i k) = (c : ℂ) ^ (-(1 / 2 : ℂ)) * ∑' l : ℤ, g i l :=
    fun i ↦ cexp_neg_pi_mul_sub_sq_tsum_int (y i) hc
  rw [hlhs, hrhs]
  simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow hc.le, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_cpow hc.le]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  congr 1; ring

end Complex

namespace Real

/-- **Real multi-dimensional shifted Gaussian Jacobi--Poisson summation**: for `y : Fin n → ℝ` and
`0 < c`,
`∑' m : Fin n → ℤ, exp (-π * c * ∑ i, (m i - y i) ^ 2)
  = c ^ (-n / 2) * ∑' l : Fin n → ℤ, cos (2 * π * ∑ i, l i * y i) * exp (-π / c * ∑ i, l i ^ 2)`. -/
theorem tsum_exp_neg_pi_norm_sub_sq_int {n : ℕ} (y : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    ∑' m : Fin n → ℤ, Real.exp (-Real.pi * c * ∑ i, ((m i : ℝ) - y i) ^ 2) =
      c ^ (-(n : ℝ) / 2) *
        ∑' l : Fin n → ℤ,
          Real.cos (2 * Real.pi * ∑ i, (l i : ℝ) * y i) *
            Real.exp (-Real.pi / c * ∑ i, (l i : ℝ) ^ 2) := by
  have h := congr_arg Complex.re (Complex.tsum_exp_neg_pi_norm_sub_sq_int y hc)
  have hsum1 : Summable fun m : Fin n → ℤ ↦
      Complex.exp (-Real.pi * (c : ℂ) * ((∑ i, ((m i : ℝ) - y i) ^ 2 : ℝ) : ℂ)) := by
    refine Summable.of_norm ((summable_pi_prod_of_summable_norm fun i ↦
      summable_norm_cexp_neg_pi_mul_sub_sq_int (y i) hc).norm.congr fun m ↦ ?_)
    rw [← Complex.exp_sum]; congr 2; push_cast; rw [Finset.mul_sum]
  have hsum2 : Summable fun l : Fin n → ℤ ↦
      Complex.exp (-2 * Real.pi * Complex.I * ((∑ i, (l i : ℝ) * y i : ℝ) : ℂ)) *
        Complex.exp (-Real.pi / (c : ℂ) * ((∑ i, (l i : ℝ) ^ 2 : ℝ) : ℂ)) := by
    refine Summable.of_norm ?_
    have hg : ∀ _i : Fin n, Summable fun k : ℤ ↦ ‖Complex.exp (-Real.pi / c * (k : ℝ) ^ 2)‖ :=
      fun _ ↦ (summable_norm_cexp_neg_pi_mul_sub_sq_int 0 (inv_pos.mpr hc)).congr fun k ↦ by
        congr 2; push_cast; ring
    refine (summable_pi_prod_of_summable_norm hg).norm.congr fun l ↦ ?_
    have hnorm1 :
        ‖Complex.exp (-2 * Real.pi * Complex.I * ((∑ i, (l i : ℝ) * y i : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, show -2 * Real.pi * Complex.I * ((∑ i, (l i : ℝ) * y i : ℝ) : ℂ) =
        ((-2 * Real.pi * ∑ i, (l i : ℝ) * y i : ℝ) : ℂ) * Complex.I by push_cast; ring,
        re_ofReal_mul_I, Real.exp_zero]
    rw [norm_mul, hnorm1, one_mul, ← Complex.exp_sum]; congr 2; push_cast; rw [Finset.mul_sum]
  have hpref :
      (c : ℂ) ^ (-(n : ℂ) / 2) = ((c ^ (-(n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, ← Complex.ofReal_cpow hc.le]
  rw [Complex.re_tsum hsum1, hpref, Complex.re_ofReal_mul, Complex.re_tsum hsum2] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine tsum_congr fun m ↦ ?_
    have harg :
        -Real.pi * (c : ℂ) * ((∑ i, ((m i : ℝ) - y i) ^ 2 : ℝ) : ℂ) =
          ((-Real.pi * c * ∑ i, ((m i : ℝ) - y i) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [harg, Complex.exp_ofReal_re]
  · congr 1; refine tsum_congr fun l ↦ ?_
    have hphase :
        -2 * Real.pi * Complex.I * ((∑ i, (l i : ℝ) * y i : ℝ) : ℂ) =
          ((-2 * Real.pi * ∑ i, (l i : ℝ) * y i : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hgauss :
        -Real.pi / (c : ℂ) * ((∑ i, (l i : ℝ) ^ 2 : ℝ) : ℂ) =
          ((-Real.pi / c * ∑ i, (l i : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hphase, hgauss, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, add_mul, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_assoc (Complex.ofReal (Real.sin _)) Complex.I, mul_comm Complex.I, ← mul_assoc,
      ← Complex.ofReal_mul, re_ofReal_mul_I, add_zero]
    rw [show (-2 * Real.pi * ∑ i, (l i : ℝ) * y i) = -(2 * Real.pi * ∑ i, (l i : ℝ) * y i) by ring,
      Real.cos_neg]

end Real

/-! ### Private inductive $n$-dimensional Gaussian Poisson summation -/

private def gaussQuad {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℂ)
    (η : Fin n → ℂ) (d : ℂ) (u : Fin n → ℝ) : ℂ :=
  Complex.exp
    (-∑ i : Fin k, ((M.mulVec u i : ℂ) + b i) ^ 2 + ∑ j : Fin n, η j * (u j : ℂ) + d)

private lemma exists_pos_norm_le_mulVec {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (hM : Function.Injective M.mulVec) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Fin n → ℝ, δ ^ 2 * ∑ j, (u j) ^ 2 ≤ ∑ i, (M.mulVec u i) ^ 2 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.mulVecLin M
  have hL : Function.Injective L := hM
  let e : (Fin n → ℝ) ≃L[ℝ] LinearMap.range L :=
    (LinearEquiv.ofInjective L hL).toContinuousLinearEquiv
  let c : ℝ := (‖(e.symm : LinearMap.range L →L[ℝ] (Fin n → ℝ))‖ + 1)⁻¹
  have hc : 0 < c := by positivity
  refine ⟨c / Real.sqrt ((n : ℝ) + 1), by positivity, fun u ↦ ?_⟩
  have hu_le : c * ‖u‖ ≤ ‖M.mulVec u‖ := by
    have h1 : ‖u‖ = ‖e.symm (e u)‖ := by simp
    have h2 : ‖e.symm (e u)‖ ≤ ‖(e.symm : LinearMap.range L →L[ℝ] (Fin n → ℝ))‖ * ‖e u‖ :=
      (e.symm : LinearMap.range L →L[ℝ] (Fin n → ℝ)).le_opNorm (e u)
    have h3 : ‖e u‖ = ‖M.mulVec u‖ := rfl
    rw [h3] at h2
    have h4 : ‖u‖ ≤ (‖(e.symm : LinearMap.range L →L[ℝ] (Fin n → ℝ))‖ + 1) * ‖M.mulVec u‖ := by
      nlinarith [norm_nonneg (M.mulVec u)]
    calc
      c * ‖u‖ ≤ c * ((‖(e.symm : LinearMap.range L →L[ℝ] (Fin n → ℝ))‖ + 1) * ‖M.mulVec u‖) :=
        mul_le_mul_of_nonneg_left h4 hc.le
      _ = ‖M.mulVec u‖ := by
        dsimp [c]
        field_simp
  have hsum_u : ∑ j : Fin n, (u j) ^ 2 ≤ ((n : ℝ) + 1) * ‖u‖ ^ 2 := by
    calc
      ∑ j : Fin n, (u j) ^ 2 ≤ ∑ _j : Fin n, ‖u‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj : |u j| ≤ ‖u‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm u j
        nlinarith [abs_nonneg (u j), norm_nonneg u, sq_abs (u j)]
      _ = (n : ℝ) * ‖u‖ ^ 2 := by simp
      _ ≤ ((n : ℝ) + 1) * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
  have hsum_Mu : ‖M.mulVec u‖ ^ 2 ≤ ∑ i : Fin k, (M.mulVec u i) ^ 2 := by
    have hnonneg : 0 ≤ Real.sqrt (∑ i : Fin k, (M.mulVec u i) ^ 2) := Real.sqrt_nonneg _
    have hpi : ‖M.mulVec u‖ ≤ Real.sqrt (∑ i : Fin k, (M.mulVec u i) ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg hnonneg]
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (M.mulVec u j)) (Finset.mem_univ i))
    calc
      ‖M.mulVec u‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin k, (M.mulVec u i) ^ 2)) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg])
      _ = ∑ i : Fin k, (M.mulVec u i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  calc
    (c / Real.sqrt ((n : ℝ) + 1)) ^ 2 * ∑ j : Fin n, (u j) ^ 2
        = (c ^ 2 / ((n : ℝ) + 1)) * ∑ j : Fin n, (u j) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity)]
    _ ≤ (c ^ 2 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_u (by positivity)
    _ = (c * ‖u‖) ^ 2 := by
          field_simp
    _ ≤ ‖M.mulVec u‖ ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)])
    _ ≤ ∑ i : Fin k, (M.mulVec u i) ^ 2 := hsum_Mu

private lemma exists_gaussQuad_exp_bound {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (hM : Function.Injective M.mulVec) (b : Fin k → ℂ) (η : Fin n → ℂ) (d : ℂ) :
    ∃ (C α : ℝ), 0 < α ∧
      ∀ u : Fin n → ℝ, ‖gaussQuad M b η d u‖ ≤ C * Real.exp (-α * ∑ j, (u j) ^ 2) := by
  obtain ⟨δ, hδ, hMδ⟩ := exists_pos_norm_le_mulVec M hM
  let α : ℝ := δ ^ 2 / 4
  have hα : 0 < α := by positivity
  let K : ℝ := ∑ i : Fin k, ((b i).re ^ 2 + (b i).im ^ 2) +
    (∑ j : Fin n, (η j).re ^ 2) / δ ^ 2 + d.re
  refine ⟨Real.exp K, α, hα, fun u ↦ ?_⟩
  dsimp [gaussQuad]
  rw [Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hre :
      (-∑ i : Fin k, ((M.mulVec u i : ℂ) + b i) ^ 2 + ∑ j : Fin n, η j * (u j : ℂ) + d).re =
        -∑ i : Fin k, ((M.mulVec u i + (b i).re) ^ 2 - (b i).im ^ 2) +
          ∑ j : Fin n, (η j).re * u j + d.re := by
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, sq]
  rw [hre]
  have hsq1 : ∀ i : Fin k,
      -((M.mulVec u i + (b i).re) ^ 2 - (b i).im ^ 2) ≤
        -(1 / 2 : ℝ) * (M.mulVec u i) ^ 2 + ((b i).re ^ 2 + (b i).im ^ 2) := by
    intro i
    nlinarith [sq_nonneg (M.mulVec u i + 2 * (b i).re)]
  have hsq2 : ∀ j : Fin n,
      (η j).re * u j ≤ (δ ^ 2 / 4) * (u j) ^ 2 + (η j).re ^ 2 / δ ^ 2 := by
    intro j
    have h0 : 0 ≤ (δ * u j - 2 * (η j).re / δ) ^ 2 := sq_nonneg _
    have hδ0 : δ ≠ 0 := hδ.ne'
    have hid :
        (δ * u j - 2 * (η j).re / δ) ^ 2 =
          4 * ((δ ^ 2 / 4) * (u j) ^ 2 + (η j).re ^ 2 / δ ^ 2 - (η j).re * u j) := by
      field_simp
      ring
    linarith
  have hs1 :
      -∑ i : Fin k, ((M.mulVec u i + (b i).re) ^ 2 - (b i).im ^ 2) ≤
        -(1 / 2 : ℝ) * ∑ i : Fin k, (M.mulVec u i) ^ 2 +
          ∑ i : Fin k, ((b i).re ^ 2 + (b i).im ^ 2) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hsq1 i
  have hs2 :
      ∑ j : Fin n, (η j).re * u j ≤
        (δ ^ 2 / 4) * ∑ j : Fin n, (u j) ^ 2 + (∑ j : Fin n, (η j).re ^ 2) / δ ^ 2 := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hsq2 j
  have hquad := hMδ u
  dsimp [K, α]
  linarith

private lemma summable_norm_gaussQuad {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (hM : Function.Injective M.mulVec) (b : Fin k → ℂ) (η : Fin n → ℂ) (d : ℂ) :
    Summable fun m : Fin n → ℤ ↦ ‖gaussQuad M b η d (fun j ↦ (m j : ℝ))‖ := by
  obtain ⟨C, α, hα, hbound⟩ := exists_gaussQuad_exp_bound M hM b η d
  have h1d : ∀ _j : Fin n,
      Summable fun r : ℤ ↦ ‖((Real.exp (-α * (r : ℝ) ^ 2) : ℝ) : ℂ)‖ := by
    intro _
    simpa only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)] using
      summable_exp_neg_mul_sq_int hα
  have hprod := (summable_pi_prod_of_summable_norm h1d).norm.mul_left C
  refine hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  refine (hbound fun j ↦ (m j : ℝ)).trans (le_of_eq ?_)
  congr 1
  rw [← Complex.ofReal_prod, Complex.norm_real,
    Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _),
    ← Real.exp_sum, Finset.mul_sum]

private lemma integrable_gaussQuad {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (hM : Function.Injective M.mulVec) (b : Fin k → ℂ) (η : Fin n → ℂ) (d : ℂ) :
    Integrable (gaussQuad M b η d) := by
  obtain ⟨C, α, hα, hbound⟩ := exists_gaussQuad_exp_bound M hM b η d
  have hint1 : ∀ _j : Fin n, Integrable fun x : ℝ ↦ Real.exp (-α * x ^ 2) :=
    fun _ ↦ integrable_exp_neg_mul_sq hα
  have hint_prod : Integrable fun u : Fin n → ℝ ↦ C * ∏ j : Fin n, Real.exp (-α * (u j) ^ 2) :=
    (Integrable.fintype_prod hint1).const_mul C
  refine hint_prod.mono' (Continuous.aestronglyMeasurable (by unfold gaussQuad; fun_prop)) ?_
  filter_upwards with u
  refine (hbound u).trans (le_of_eq ?_)
  congr 1
  rw [← Real.exp_sum, Finset.mul_sum]

private noncomputable def gaussProjMat {k : ℕ} (c₀ : Fin k → ℝ) (s : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ (if j = i then 1 else 0) - s⁻¹ * c₀ i * c₀ j

private lemma gaussProjMat_mulVec {k : ℕ} (c₀ : Fin k → ℝ) (s : ℝ) (w : Fin k → ℝ) :
    (gaussProjMat c₀ s).mulVec w = fun i ↦ w i - (s⁻¹ * ∑ j : Fin k, c₀ j * w j) * c₀ i := by
  ext i
  simp only [gaussProjMat, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private def headCol {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ) : Fin k → ℝ :=
  fun i ↦ M i 0

private def tailCols {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun i j ↦ M i j.succ

private def headColNormSq {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ) : ℝ :=
  ∑ i : Fin k, (headCol M i) ^ 2

private def reducedMat {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ) :
    Matrix (Fin k) (Fin n) ℝ :=
  gaussProjMat (headCol M) (headColNormSq M) * tailCols M

private def headBiasCoeff {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ) (b : Fin k → ℂ) : ℂ :=
  (∑ i : Fin k, (headCol M i : ℂ) * b i) / (headColNormSq M : ℂ)

private def reducedBias {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ) (b : Fin k → ℂ) :
    Fin k → ℂ :=
  fun i ↦ b i - headBiasCoeff M b * (headCol M i : ℂ)

private def reducedLinear {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (η : Fin (n + 1) → ℂ) (ξ₀ : ℝ) : Fin n → ℂ :=
  fun j ↦
    η j.succ -
      ((η 0 - 2 * Real.pi * Complex.I * (ξ₀ : ℂ)) / (headColNormSq M : ℂ)) *
        ∑ i : Fin k, (headCol M i : ℂ) * (tailCols M i j : ℂ)

private def reducedConst {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (b : Fin k → ℂ) (d : ℂ) : ℂ :=
  d - (headColNormSq M : ℂ) * headBiasCoeff M b ^ 2

private lemma headColNormSq_pos {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hM : Function.Injective M.mulVec) : 0 < headColNormSq M := by
  have hc₀_ne : headCol M ≠ 0 := by
    intro h0
    have heq : M.mulVec (Fin.cons 1 0) = M.mulVec 0 := by
      ext i
      have h0i : M i 0 = 0 := congr_fun h0 i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h0i]
    exact one_ne_zero (congr_fun (hM heq) 0)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc₀_ne
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

private lemma gaussProjMat_mul_injective {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hM : Function.Injective M.mulVec) :
    Function.Injective (reducedMat M).mulVec := by
  intro u₁ u₂ hu
  have hdiff : (reducedMat M).mulVec (u₁ - u₂) = 0 := by
    rw [Matrix.mulVec_sub, hu, sub_self]
  let w : Fin k → ℝ := (tailCols M).mulVec (u₁ - u₂)
  let t₀ : ℝ := (headColNormSq M)⁻¹ * ∑ j : Fin k, headCol M j * w j
  have hPw : ∀ i : Fin k, w i - t₀ * headCol M i = 0 := by
    intro i
    have hi := congr_fun hdiff i
    dsimp [reducedMat] at hi
    rw [← Matrix.mulVec_mulVec, gaussProjMat_mulVec] at hi
    exact hi
  have hfull : M.mulVec (Fin.cons (-t₀) (u₁ - u₂)) = M.mulVec 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have hi := hPw i
    dsimp [w, Matrix.mulVec, dotProduct, headCol, tailCols] at hi ⊢
    linear_combination hi
  have hcons := hM hfull
  ext j
  have hj := congr_fun hcons j.succ
  simp only [Fin.cons_succ, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hj
  exact hj

private lemma headCol_tailCols_dot {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (u' : Fin n → ℝ) :
    (∑ j : Fin n, (∑ i : Fin k, (headCol M i : ℂ) * (tailCols M i j : ℂ)) * (u' j : ℂ)) =
      ∑ i : Fin k, (headCol M i : ℂ) * ((tailCols M).mulVec u' i : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, tailCols, Matrix.of_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private noncomputable def gaussQuadConsRem {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (b : Fin k → ℂ) (η : Fin (n + 1) → ℂ) (u' : Fin n → ℝ) : ℂ :=
  let cw : ℂ := ∑ i : Fin k, (headCol M i : ℂ) * ((tailCols M).mulVec u' i : ℂ)
  let cb : ℂ := ∑ i : Fin k, (headCol M i : ℂ) * b i
  (cw ^ 2 + 2 * cw * cb - η 0 * cw) / (headColNormSq M : ℂ)

private lemma gaussQuad_cons_split {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hM : Function.Injective M.mulVec) (b : Fin k → ℂ) (η : Fin (n + 1) → ℂ) (d : ℂ)
    (u' : Fin n → ℝ) (u₀ : ℝ) :
    gaussQuad M b η d (Fin.cons u₀ u') =
      gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η 0) (reducedConst M b d) u' *
        Complex.exp
          (-(headColNormSq M : ℂ) * (u₀ : ℂ) ^ 2 +
            (η 0 - 2 * ∑ i : Fin k, (headCol M i : ℂ) * (((tailCols M).mulVec u' i : ℂ) + b i)) *
              (u₀ : ℂ) -
            gaussQuadConsRem M b η u') := by
  have hs_pos : 0 < headColNormSq M := headColNormSq_pos M hM
  have hs_ne : (headColNormSq M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  dsimp [gaussQuad, gaussQuadConsRem]
  rw [← Complex.exp_add]
  congr 1
  have hcol : ∀ i : Fin k,
      (M.mulVec (Fin.cons u₀ u') i : ℂ) =
        (headCol M i : ℂ) * (u₀ : ℂ) + ((tailCols M).mulVec u' i : ℂ) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      headCol, tailCols, Matrix.of_apply, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sum]
  have hcol'_c : ∀ i : Fin k,
      ((reducedMat M).mulVec u' i : ℂ) =
        ((tailCols M).mulVec u' i : ℂ) -
          ((∑ j : Fin k, (headCol M j : ℂ) * ((tailCols M).mulVec u' j : ℂ)) /
            (headColNormSq M : ℂ)) * (headCol M i : ℂ) := by
    intro i; dsimp [reducedMat]; rw [← Matrix.mulVec_mulVec, gaussProjMat_mulVec]; push_cast; ring
  have hs_sum : (∑ i : Fin k, (headCol M i : ℂ) ^ 2) = (headColNormSq M : ℂ) := by
    dsimp [headColNormSq]; push_cast; rfl
  have hsum_left :
      (∑ i : Fin k, ((M.mulVec (Fin.cons u₀ u') i : ℂ) + b i) ^ 2) =
        (headColNormSq M : ℂ) * (u₀ : ℂ) ^ 2 +
          2 * (u₀ : ℂ) *
            ∑ i : Fin k, (headCol M i : ℂ) * (((tailCols M).mulVec u' i : ℂ) + b i) +
          ∑ i : Fin k, (((tailCols M).mulVec u' i : ℂ) + b i) ^ 2 := by
    have hexp0 : ∀ i : Fin k,
        ((M.mulVec (Fin.cons u₀ u') i : ℂ) + b i) ^ 2 =
          (u₀ : ℂ) ^ 2 * (headCol M i : ℂ) ^ 2 +
            2 * (u₀ : ℂ) * ((headCol M i : ℂ) * (((tailCols M).mulVec u' i : ℂ) + b i)) +
            (((tailCols M).mulVec u' i : ℂ) + b i) ^ 2 := by
      intro i; rw [hcol]; ring
    simp_rw [hexp0]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hs_sum]
    ring
  simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [hsum_left]
  dsimp [reducedLinear, reducedConst, headBiasCoeff]
  simp only [mul_zero, sub_zero, sub_mul, Finset.sum_sub_distrib]
  have heta_rew :
      (∑ x : Fin n,
          ((η 0 / (headColNormSq M : ℂ)) *
              ∑ i : Fin k, (headCol M i : ℂ) * (tailCols M i x : ℂ)) * (u' x : ℂ)) =
        (η 0 / (headColNormSq M : ℂ)) *
          ∑ i : Fin k, (headCol M i : ℂ) * ((tailCols M).mulVec u' i : ℂ) := by
    simp_rw [mul_assoc]; rw [← Finset.mul_sum, headCol_tailCols_dot]
  rw [heta_rew]
  have hsplit_b :
      (∑ i : Fin k, (headCol M i : ℂ) * (((tailCols M).mulVec u' i : ℂ) + b i)) =
        (∑ i : Fin k, (headCol M i : ℂ) * ((tailCols M).mulVec u' i : ℂ)) +
          ∑ i : Fin k, (headCol M i : ℂ) * b i := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hquad_id :
      (∑ i : Fin k, (((reducedMat M).mulVec u' i : ℂ) + reducedBias M b i) ^ 2) =
        (∑ i : Fin k, (((tailCols M).mulVec u' i : ℂ) + b i) ^ 2) -
          (∑ i : Fin k, (headCol M i : ℂ) ^ 2) *
            (((∑ j : Fin k, (headCol M j : ℂ) * ((tailCols M).mulVec u' j : ℂ)) +
                ∑ j : Fin k, (headCol M j : ℂ) * b j) / (headColNormSq M : ℂ)) ^ 2 := by
    have hexp1 : ∀ i : Fin k,
        (((reducedMat M).mulVec u' i : ℂ) + reducedBias M b i) ^ 2 =
          (((tailCols M).mulVec u' i : ℂ) + b i) ^ 2 -
            2 * (((∑ j : Fin k, (headCol M j : ℂ) * ((tailCols M).mulVec u' j : ℂ)) +
                ∑ j : Fin k, (headCol M j : ℂ) * b j) / (headColNormSq M : ℂ)) *
              ((headCol M i : ℂ) * (((tailCols M).mulVec u' i : ℂ) + b i)) +
            (((∑ j : Fin k, (headCol M j : ℂ) * ((tailCols M).mulVec u' j : ℂ)) +
                ∑ j : Fin k, (headCol M j : ℂ) * b j) / (headColNormSq M : ℂ)) ^ 2 *
              (headCol M i : ℂ) ^ 2 := by
      intro i; rw [hcol'_c]; dsimp [reducedBias, headBiasCoeff]; ring
    simp_rw [hexp1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hs_sum, hsplit_b]
    field_simp; ring
  rw [hquad_id, hs_sum, hsplit_b]; field_simp; ring

private def gauss1dFourier (s : ℝ) (z₀ : ℂ) (ξ₀ : ℝ) : ℂ :=
  (Real.pi / (s : ℂ)) ^ (1 / 2 : ℂ) *
    Complex.exp ((z₀ - 2 * Real.pi * Complex.I * (ξ₀ : ℂ)) ^ 2 / (4 * (s : ℂ)))

private lemma integral_gaussQuad_cons_aux {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hM : Function.Injective M.mulVec) (b : Fin k → ℂ) (η : Fin (n + 1) → ℂ) (d : ℂ)
    (ξ₀ : ℝ) (u' : Fin n → ℝ) :
    (∫ u₀ : ℝ,
        gaussQuad M b η d (Fin.cons u₀ u') *
          Complex.exp (-2 * Real.pi * Complex.I * ξ₀ * u₀)) =
      (gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η 0) (reducedConst M b d) u' *
          Complex.exp (-gaussQuadConsRem M b η u')) *
        ((Real.pi / (headColNormSq M : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp
            (((η 0 - 2 * ∑ i : Fin k, (headCol M i : ℂ) * (((tailCols M).mulVec u' i : ℂ) + b i)) -
                2 * Real.pi * Complex.I * (ξ₀ : ℂ)) ^ 2 /
              (4 * (headColNormSq M : ℂ)))) := by
  have hs_pos : 0 < headColNormSq M := headColNormSq_pos M hM
  have hint_eq :
      (∫ u₀ : ℝ,
          gaussQuad M b η d (Fin.cons u₀ u') *
            Complex.exp (-2 * Real.pi * Complex.I * ξ₀ * u₀)) =
        (gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η 0) (reducedConst M b d) u' *
            Complex.exp (-gaussQuadConsRem M b η u')) *
          ∫ u₀ : ℝ,
            Complex.exp
              (-(headColNormSq M : ℂ) * (u₀ : ℂ) ^ 2 +
                ((η 0 -
                    2 * ∑ i : Fin k, (headCol M i : ℂ) * (((tailCols M).mulVec u' i : ℂ) + b i)) -
                  2 * Real.pi * Complex.I * (ξ₀ : ℂ)) * (u₀ : ℂ) + 0) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ ↦ ?_)
    dsimp only
    rw [gaussQuad_cons_split M hM b η d u' u₀, mul_assoc, ← Complex.exp_add,
      mul_assoc (gaussQuad _ _ _ _ u'), ← Complex.exp_add]
    congr 2; ring
  rw [hint_eq, integral_cexp_quadratic (b := -(headColNormSq M : ℂ))
    (by simp only [Complex.neg_re, Complex.ofReal_re]; exact neg_lt_zero.mpr hs_pos), neg_neg,
    mul_neg, div_neg, sub_neg_eq_add, zero_add]

private lemma reducedLinear_sum_sub {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (η : Fin (n + 1) → ℂ) (ξ₀ : ℝ) (u' : Fin n → ℝ) :
    (∑ j : Fin n, reducedLinear M η ξ₀ j * (u' j : ℂ)) -
        (∑ j : Fin n, reducedLinear M η 0 j * (u' j : ℂ)) =
      (2 * Real.pi * Complex.I * (ξ₀ : ℂ) / (headColNormSq M : ℂ)) *
        ∑ i : Fin k, (headCol M i : ℂ) * ((tailCols M).mulVec u' i : ℂ) := by
  dsimp [reducedLinear]
  simp only [mul_zero, sub_zero, sub_mul, Finset.sum_sub_distrib]
  have h1 :
      (∑ x : Fin n,
          ((η 0 / (headColNormSq M : ℂ)) *
              ∑ i : Fin k, (headCol M i : ℂ) * (tailCols M i x : ℂ)) * (u' x : ℂ)) =
        (η 0 / (headColNormSq M : ℂ)) *
          ∑ i : Fin k, (headCol M i : ℂ) * ((tailCols M).mulVec u' i : ℂ) := by
    simp_rw [mul_assoc]; rw [← Finset.mul_sum, headCol_tailCols_dot]
  have h2 :
      (∑ x : Fin n,
          (((η 0 - 2 * Real.pi * Complex.I * (ξ₀ : ℂ)) / (headColNormSq M : ℂ)) *
              ∑ i : Fin k, (headCol M i : ℂ) * (tailCols M i x : ℂ)) * (u' x : ℂ)) =
        ((η 0 - 2 * Real.pi * Complex.I * (ξ₀ : ℂ)) / (headColNormSq M : ℂ)) *
          ∑ i : Fin k, (headCol M i : ℂ) * ((tailCols M).mulVec u' i : ℂ) := by
    simp_rw [mul_assoc]; rw [← Finset.mul_sum, headCol_tailCols_dot]
  rw [h1, h2, sub_div]; ring

private lemma fourier_gaussQuad_cons {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hM : Function.Injective M.mulVec) (b : Fin k → ℂ) (η : Fin (n + 1) → ℂ) (d : ℂ)
    (ξ₀ : ℝ) (u' : Fin n → ℝ) :
    (∫ u₀ : ℝ,
        gaussQuad M b η d (Fin.cons u₀ u') *
          Complex.exp (-2 * Real.pi * Complex.I * ξ₀ * u₀)) =
      gauss1dFourier (headColNormSq M) (η 0 - 2 * ∑ i : Fin k, (headCol M i : ℂ) * b i) ξ₀ *
        gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η ξ₀) (reducedConst M b d)
          u' := by
  have hs_pos : 0 < headColNormSq M := headColNormSq_pos M hM
  have hs_ne : (headColNormSq M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hexp_combine : ∀ (A B C P : ℂ),
      (Complex.exp A * Complex.exp B) * (P * Complex.exp C) = P * Complex.exp (A + B + C) := by
    intro A B C P
    calc (Complex.exp A * Complex.exp B) * (P * Complex.exp C)
        = P * (Complex.exp A * Complex.exp B * Complex.exp C) := by ring
      _ = P * Complex.exp (A + B + C) := by rw [← Complex.exp_add, ← Complex.exp_add]
  rw [integral_gaussQuad_cons_aux M hM b η d ξ₀ u']
  dsimp only [gauss1dFourier, gaussQuad, gaussQuadConsRem]
  rw [hexp_combine]
  conv_rhs => rw [mul_assoc, ← Complex.exp_add]
  congr 2
  have hdiff_c :
      (∑ i : Fin k, (headCol M i : ℂ) * (((tailCols M).mulVec u' i : ℂ) + b i)) =
        (∑ i : Fin k, (headCol M i : ℂ) * ((tailCols M).mulVec u' i : ℂ)) +
          ∑ i : Fin k, (headCol M i : ℂ) * b i := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have h_eta_diff := reducedLinear_sum_sub M η ξ₀ u'
  have h0_eq :
      (∑ j : Fin n, reducedLinear M η 0 j * (u' j : ℂ)) =
        (∑ j : Fin n, reducedLinear M η ξ₀ j * (u' j : ℂ)) -
          ((∑ j : Fin n, reducedLinear M η ξ₀ j * (u' j : ℂ)) -
            ∑ j : Fin n, reducedLinear M η 0 j * (u' j : ℂ)) := by ring
  rw [hdiff_c, h0_eq, h_eta_diff]; field_simp; ring

private lemma norm_gauss1dFourier_le {s : ℝ} (hs : 0 < s) (z₀ : ℂ) (ξ₀ : ℝ) :
    ‖gauss1dFourier s z₀ ξ₀‖ ≤
      (‖(Real.pi / (s : ℂ)) ^ (1 / 2 : ℂ)‖ * Real.exp ((z₀.re ^ 2 + z₀.im ^ 2) / (4 * s))) *
        Real.exp (-(Real.pi ^ 2 / (2 * s)) * ξ₀ ^ 2) := by
  dsimp [gauss1dFourier]
  rw [norm_mul, Complex.norm_exp, mul_assoc ‖(Real.pi / (s : ℂ)) ^ (1 / 2 : ℂ)‖, ← Real.exp_add]
  gcongr
  have hdiv_re :
      ((z₀ - 2 * Real.pi * Complex.I * (ξ₀ : ℂ)) ^ 2 / (4 * (s : ℂ))).re =
        (z₀.re ^ 2 - (z₀.im - 2 * Real.pi * ξ₀) ^ 2) / (4 * s) := by
    have h4s : (4 * (s : ℂ)) = ((4 * s : ℝ) : ℂ) := by push_cast; rfl
    have hz_part :
        z₀ - 2 * Real.pi * Complex.I * (ξ₀ : ℂ) =
          (z₀.re : ℂ) + ((z₀.im - 2 * Real.pi * ξ₀ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [sub_eq_add_neg]
    rw [h4s, Complex.div_ofReal_re, hz_part, sq, Complex.mul_re]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hdiv_re]
  have hs0 : s ≠ 0 := hs.ne'
  have hnum :
      z₀.re ^ 2 - (z₀.im - 2 * Real.pi * ξ₀) ^ 2 ≤
        z₀.re ^ 2 + z₀.im ^ 2 - 2 * Real.pi ^ 2 * ξ₀ ^ 2 := by
    nlinarith [sq_nonneg (z₀.im - Real.pi * ξ₀)]
  have hdiv :
      (z₀.re ^ 2 - (z₀.im - 2 * Real.pi * ξ₀) ^ 2) / (4 * s) ≤
        (z₀.re ^ 2 + z₀.im ^ 2 - 2 * Real.pi ^ 2 * ξ₀ ^ 2) / (4 * s) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  refine hdiv.trans (le_of_eq ?_)
  field_simp; ring

private lemma summable_norm_gauss1d_fourier {s : ℝ} (hs : 0 < s) (z₀ : ℂ) :
    Summable fun l₀ : ℤ ↦ ‖gauss1dFourier s z₀ (l₀ : ℝ)‖ := by
  have hβ : 0 < Real.pi ^ 2 / (2 * s) := by positivity
  let K : ℝ := ‖(Real.pi / (s : ℂ)) ^ (1 / 2 : ℂ)‖ * Real.exp ((z₀.re ^ 2 + z₀.im ^ 2) / (4 * s))
  exact ((summable_exp_neg_mul_sq_int hβ).mul_left K).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun l₀ ↦ norm_gauss1dFourier_le hs z₀ (l₀ : ℝ)

private lemma fourier_gaussQuad_cons_factor {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hM : Function.Injective M.mulVec) (b : Fin k → ℂ) (η : Fin (n + 1) → ℂ) (d : ℂ)
    (ξ₀ : ℝ) (ξ' : Fin n → ℝ) :
    (∫ u : Fin (n + 1) → ℝ,
        gaussQuad M b η d u *
          Complex.exp
            (-2 * Real.pi * Complex.I * ∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * u j)) =
      gauss1dFourier (headColNormSq M) (η 0 - 2 * ∑ i : Fin k, (headCol M i : ℂ) * b i) ξ₀ *
        ∫ u' : Fin n → ℝ,
          gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η ξ₀)
            (reducedConst M b d) u' *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ j, ξ' j * u' j) := by
  have hint_phase : Integrable (fun u : Fin (n + 1) → ℝ ↦
      gaussQuad M b η d u *
        Complex.exp
          (-2 * Real.pi * Complex.I * ∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * u j)) volume := by
    have hmeas : AEStronglyMeasurable
        (fun u : Fin (n + 1) → ℝ ↦
          gaussQuad M b η d u *
            Complex.exp
              (-2 * Real.pi * Complex.I * ∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * u j)) volume :=
      Continuous.aestronglyMeasurable (by unfold gaussQuad; fun_prop)
    refine Integrable.mono (integrable_gaussQuad M hM b η d) hmeas
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-2 * (Real.pi : ℂ) * Complex.I *
        ((∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * u j : ℝ) : ℂ)).re = 0 := by
      rw [show -2 * (Real.pi : ℂ) * Complex.I *
          ((∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * u j : ℝ) : ℂ) =
        ((-2 * Real.pi * ∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * u j : ℝ) : ℂ) *
          Complex.I by push_cast; ring, re_ofReal_mul_I]
    have hcast : (-2 * (Real.pi : ℂ) * Complex.I *
        ∑ j, (Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j : ℂ) * (u j : ℂ)) =
        (-2 * (Real.pi : ℂ) * Complex.I *
          ((∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * u j : ℝ) : ℂ)) := by push_cast; rfl
    simp only [Complex.ofReal_sum, Complex.ofReal_mul] at hre ⊢
    rw [hre, Real.exp_zero, mul_one]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have he_mp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have he_symm : ∀ (u₀ : ℝ) (u' : Fin n → ℝ), e.symm (u₀, u') = Fin.cons u₀ u' :=
    fun u₀ u' ↦ by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  let g : (ℝ × (Fin n → ℝ)) → ℂ := fun p ↦
    gaussQuad M b η d (e.symm p) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * e.symm p j)
  have hcomp : g ∘ e = fun u : Fin (n + 1) → ℝ ↦
      gaussQuad M b η d u *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * u j) := by
    ext u; simp [g]
  have hphase_prod : Integrable
      (Function.uncurry fun (u₀ : ℝ) (u' : Fin n → ℝ) ↦
        gaussQuad M b η d (Fin.cons u₀ u') *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * Fin.cons (α := fun _ ↦ ℝ) u₀ u' j))
      (volume.prod volume) := by
    have hg : Integrable g volume := by
      rw [← he_mp.integrable_comp_emb e.measurableEmbedding, hcomp]; exact hint_phase
    rw [← Measure.volume_eq_prod]
    exact hg.congr (Filter.Eventually.of_forall fun ⟨u₀, u'⟩ ↦ by
      dsimp only [Function.uncurry, g]; rw [he_symm])
  have hcomp_int :
      (∫ u : Fin (n + 1) → ℝ,
          gaussQuad M b η d u *
            Complex.exp
              (-2 * Real.pi * Complex.I * ∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * u j)) =
        ∫ p : ℝ × (Fin n → ℝ),
          (Function.uncurry fun (u₀ : ℝ) (u' : Fin n → ℝ) ↦
            gaussQuad M b η d (Fin.cons u₀ u') *
              Complex.exp (-2 * Real.pi * Complex.I *
                ∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * Fin.cons (α := fun _ ↦ ℝ) u₀ u' j)) p := by
    have h1 := he_mp.integral_comp e.measurableEmbedding g
    have h1_lhs : (∫ x, g (e x)) = ∫ u : Fin (n + 1) → ℝ, gaussQuad M b η d u *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * u j) :=
      integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [g])
    rw [← h1_lhs, h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ⟨u₀, u'⟩ ↦ by
      dsimp only [Function.uncurry, g]; rw [he_symm])
  rw [hcomp_int, Measure.volume_eq_prod (α := ℝ) (β := Fin n → ℝ), integral_prod_symm _ hphase_prod]
  have hinner : ∀ u' : Fin n → ℝ,
      (∫ u₀ : ℝ, gaussQuad M b η d (Fin.cons u₀ u') *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * Fin.cons (α := fun _ ↦ ℝ) u₀ u' j)) =
        gauss1dFourier (headColNormSq M) (η 0 - 2 * ∑ i : Fin k, (headCol M i : ℂ) * b i) ξ₀ *
          (gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η ξ₀)
              (reducedConst M b d) u' *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ j, ξ' j * u' j)) := fun u' ↦ by
    have h1 : (∫ u₀ : ℝ, gaussQuad M b η d (Fin.cons u₀ u') *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ j, Fin.cons (α := fun _ ↦ ℝ) ξ₀ ξ' j * Fin.cons (α := fun _ ↦ ℝ) u₀ u' j)) =
        (∫ u₀ : ℝ, gaussQuad M b η d (Fin.cons u₀ u') *
            Complex.exp (-2 * Real.pi * Complex.I * ξ₀ * u₀)) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ j, ξ' j * u' j) := by
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ ↦ ?_)
      dsimp only
      conv_rhs => rw [mul_assoc, ← Complex.exp_add]
      congr 2; simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; push_cast; ring
    rw [h1, fourier_gaussQuad_cons M hM b η d ξ₀ u', mul_assoc]
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u' ↦ hinner u')

private lemma exists_fourier_gaussQuad_exp_bound_step {k n : ℕ}
    (M : Matrix (Fin k) (Fin (n + 1)) ℝ) (hM : Function.Injective M.mulVec)
    (b : Fin k → ℂ) (η : Fin (n + 1) → ℂ) (d : ℂ)
    {C₂ α₂ : ℝ} (hα₂ : 0 < α₂)
    (hbound₂ : ∀ ξ' : Fin n → ℝ,
      ‖∫ u' : Fin n → ℝ,
          gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η 0)
            (reducedConst M b d) u' *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ j, ξ' j * u' j)‖ ≤
        C₂ * Real.exp (-α₂ * ∑ j, (ξ' j) ^ 2)) :
    ∃ (C γ : ℝ), 0 < γ ∧
      ∀ ξ : Fin (n + 1) → ℝ,
        ‖∫ u : Fin (n + 1) → ℝ,
            gaussQuad M b η d u *
              Complex.exp (-2 * Real.pi * Complex.I * ∑ j, ξ j * u j)‖ ≤
          C * Real.exp (-γ * ∑ j, (ξ j) ^ 2) := by
  have hs_pos : 0 < headColNormSq M := headColNormSq_pos M hM
  have hs_ne : (headColNormSq M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  let z₀ : ℂ := η 0 - 2 * ∑ i : Fin k, (headCol M i : ℂ) * b i
  let C₁ : ℝ :=
    ‖(Real.pi / (headColNormSq M : ℂ)) ^ (1 / 2 : ℂ)‖ *
      Real.exp ((z₀.re ^ 2 + z₀.im ^ 2) / (4 * headColNormSq M))
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  let α₁ : ℝ := Real.pi ^ 2 / (2 * headColNormSq M)
  have hα₁ : 0 < α₁ := by positivity
  let v : Fin n → ℝ := fun j ↦
    (∑ i : Fin k, headCol M i * tailCols M i j) / headColNormSq M
  let V : ℝ := ∑ j : Fin n, (v j) ^ 2
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let α₂' : ℝ := min α₂ (α₁ / (2 * (V + 1)))
  have hα₂' : 0 < α₂' := lt_min hα₂ (by positivity)
  let γ : ℝ := min (α₁ / 2) (α₂' / 2)
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  have hC₂ : 0 ≤ C₂ := by
    have h0 := hbound₂ 0
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  refine ⟨C₁ * C₂, γ, hγ, fun ξ ↦ ?_⟩
  have hξ_eq : ξ = Fin.cons (ξ 0) (fun j ↦ ξ j.succ) := by
    ext j; refine Fin.cases ?_ ?_ j <;> simp
  rw [hξ_eq, fourier_gaussQuad_cons_factor M hM b η d (ξ 0) (fun j ↦ ξ j.succ), norm_mul]
  have hb1 : ‖gauss1dFourier (headColNormSq M) z₀ (ξ 0)‖ ≤ C₁ * Real.exp (-α₁ * (ξ 0) ^ 2) :=
    norm_gauss1dFourier_le hs_pos z₀ (ξ 0)
  have hshift :
      (∫ u' : Fin n → ℝ,
          gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η (ξ 0))
            (reducedConst M b d) u' *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ j, ξ j.succ * u' j)) =
        ∫ u' : Fin n → ℝ,
          gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η 0)
            (reducedConst M b d) u' *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (ξ j.succ - ξ 0 * v j) * u' j) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u' ↦ ?_)
    have heta_d := reducedLinear_sum_sub M η (ξ 0) u'
    have hdot_v : (∑ j : Fin n, (v j : ℂ) * (u' j : ℂ)) =
        (∑ i : Fin k, (headCol M i : ℂ) * ((tailCols M).mulVec u' i : ℂ)) /
          (headColNormSq M : ℂ) := by
      dsimp [v]; push_cast; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, headCol_tailCols_dot]
    dsimp only [gaussQuad]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hsub_u : (∑ j : Fin n, (ξ j.succ - ξ 0 * v j) * u' j) =
        (∑ j : Fin n, ξ j.succ * u' j) - ξ 0 * ∑ j : Fin n, v j * u' j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have heta_eq : (∑ j : Fin n, reducedLinear M η (ξ 0) j * (u' j : ℂ)) =
        (∑ j : Fin n, reducedLinear M η 0 j * (u' j : ℂ)) +
          ((∑ j : Fin n, reducedLinear M η (ξ 0) j * (u' j : ℂ)) -
            ∑ j : Fin n, reducedLinear M η 0 j * (u' j : ℂ)) := by ring
    rw [heta_eq, heta_d, hsub_u]; push_cast; rw [hdot_v]; ring
  rw [hshift]
  have hb2 :
      ‖∫ u' : Fin n → ℝ,
          gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η 0)
            (reducedConst M b d) u' *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (ξ j.succ - ξ 0 * v j) * u' j)‖ ≤
        C₂ * Real.exp (-α₂' * ∑ j, (ξ j.succ - ξ 0 * v j) ^ 2) := by
    refine (hbound₂ fun j ↦ ξ j.succ - ξ 0 * v j).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₂
    have hsum_nn : 0 ≤ ∑ j, (ξ j.succ - ξ 0 * v j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [min_le_left α₂ (α₁ / (2 * (V + 1)))]
  calc
    ‖gauss1dFourier (headColNormSq M) z₀ (ξ 0)‖ *
        ‖∫ u' : Fin n → ℝ,
            gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η 0)
              (reducedConst M b d) u' *
              Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (ξ j.succ - ξ 0 * v j) * u' j)‖
      ≤ (C₁ * Real.exp (-α₁ * (ξ 0) ^ 2)) *
          (C₂ * Real.exp (-α₂' * ∑ j, (ξ j.succ - ξ 0 * v j) ^ 2)) :=
        mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
    _ = (C₁ * C₂) * Real.exp (-α₁ * (ξ 0) ^ 2 + -α₂' * ∑ j, (ξ j.succ - ξ 0 * v j) ^ 2) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
    _ ≤ (C₁ * C₂) * Real.exp (-γ * ∑ j, (Fin.cons (ξ 0) (fun j ↦ ξ j.succ) j) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hC₁ hC₂)
        rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
        have hsq_split :
            (1 / 2 : ℝ) * ∑ j : Fin n, (ξ j.succ) ^ 2 - (ξ 0) ^ 2 * V ≤
              ∑ j : Fin n, (ξ j.succ - ξ 0 * v j) ^ 2 := by
          dsimp [V]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          nlinarith [sq_nonneg (ξ j.succ - 2 * ξ 0 * v j)]
        have hα₂'_le : α₂' ≤ α₁ / (2 * (V + 1)) := min_le_right _ _
        have hα₂'_V : α₂' * V ≤ α₁ / 2 := by
          have h1 : α₂' * (2 * (V + 1)) ≤ α₁ := (le_div_iff₀ (by positivity)).mp hα₂'_le
          nlinarith [sq_nonneg (ξ 0)]
        have hγ1 : γ ≤ α₁ / 2 := min_le_left _ _
        have hγ2 : γ ≤ α₂' / 2 := min_le_right _ _
        have hsum_succ_nn : 0 ≤ ∑ j : Fin n, (ξ j.succ) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith [sq_nonneg (ξ 0)]

private lemma exists_fourier_gaussQuad_exp_bound {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (hM : Function.Injective M.mulVec) (b : Fin k → ℂ) (η : Fin n → ℂ) (d : ℂ) :
    ∃ (C α : ℝ), 0 < α ∧
      ∀ ξ : Fin n → ℝ,
        ‖∫ u : Fin n → ℝ,
            gaussQuad M b η d u *
              Complex.exp (-2 * Real.pi * Complex.I * ∑ j, ξ j * u j)‖ ≤
          C * Real.exp (-α * ∑ j, (ξ j) ^ 2) := by
  induction n generalizing k b d with
  | zero =>
    refine ⟨‖gaussQuad M b η d default‖, 1, zero_lt_one, fun ξ ↦ ?_⟩
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac default :=
      (Measure.pi_of_empty (fun _ : Fin 0 ↦ (volume : Measure ℝ))).trans
        (congr_arg Measure.dirac (Subsingleton.elim _ _))
    rw [hvol, integral_dirac]
    simp only [Fin.sum_univ_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Real.exp_zero, le_refl]
  | succ n ih =>
    obtain ⟨C₂, α₂, hα₂, hbound₂⟩ := ih (reducedMat M) (gaussProjMat_mul_injective M hM)
      (reducedBias M b) (reducedLinear M η 0) (reducedConst M b d)
    exact exists_fourier_gaussQuad_exp_bound_step M hM b η d hα₂ hbound₂

private lemma summable_norm_fourier_gaussQuad {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (hM : Function.Injective M.mulVec) (b : Fin k → ℂ) (η : Fin n → ℂ) (d : ℂ) :
    Summable fun l : Fin n → ℤ ↦
      ‖∫ u : Fin n → ℝ,
          gaussQuad M b η d u *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (l j : ℝ) * u j)‖ := by
  obtain ⟨C, α, hα, hbound⟩ := exists_fourier_gaussQuad_exp_bound M hM b η d
  have h1d : ∀ _j : Fin n,
      Summable fun r : ℤ ↦ ‖((Real.exp (-α * (r : ℝ) ^ 2) : ℝ) : ℂ)‖ := by
    intro _
    simpa only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)] using
      summable_exp_neg_mul_sq_int hα
  have hprod := (summable_pi_prod_of_summable_norm h1d).norm.mul_left C
  refine hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun l ↦ ?_
  refine (hbound fun j ↦ (l j : ℝ)).trans (le_of_eq ?_)
  congr 1
  rw [← Complex.ofReal_prod, Complex.norm_real,
    Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _),
    ← Real.exp_sum, Finset.mul_sum]

private lemma tsum_gaussQuad_cons_row {k n : ℕ} (M : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (hM : Function.Injective M.mulVec) (b : Fin k → ℂ) (η : Fin (n + 1) → ℂ) (d : ℂ)
    (u' : Fin n → ℝ) :
    (∑' m₀ : ℤ, gaussQuad M b η d (Fin.cons (m₀ : ℝ) u')) =
      ∑' l₀ : ℤ,
        gauss1dFourier (headColNormSq M) (η 0 - 2 * ∑ i : Fin k, (headCol M i : ℂ) * b i)
            (l₀ : ℝ) *
          gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η (l₀ : ℝ))
            (reducedConst M b d) u' := by
  have hs_pos : 0 < headColNormSq M := headColNormSq_pos M hM
  let c_lin : ℂ :=
    η 0 - 2 * ∑ i : Fin k, (headCol M i : ℂ) * (((tailCols M).mulVec u' i : ℂ) + b i)
  let g1 : ℝ → ℂ := fun u₀ ↦
    Complex.exp (-(headColNormSq M : ℂ) * (u₀ : ℂ) ^ 2 + c_lin * (u₀ : ℂ))
  have h_lhs :
      (∑' m₀ : ℤ, gaussQuad M b η d (Fin.cons (m₀ : ℝ) u')) =
        (gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η 0)
            (reducedConst M b d) u' * Complex.exp (-gaussQuadConsRem M b η u')) *
          ∑' m₀ : ℤ, g1 (m₀ : ℝ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m₀ ↦ ?_
    rw [gaussQuad_cons_split M hM b η d u' (m₀ : ℝ), mul_assoc, ← Complex.exp_add]
    congr 2; dsimp [c_lin]; ring
  have ha_re : 0 < ((headColNormSq M : ℂ) / (Real.pi : ℂ)).re := by
    have : (headColNormSq M : ℂ) / (Real.pi : ℂ) =
        ((headColNormSq M / Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]; exact div_pos hs_pos Real.pi_pos
  have hg1_sum :
      (∑' m₀ : ℤ, g1 (m₀ : ℝ)) =
        (Real.pi / (headColNormSq M : ℂ)) ^ (1 / 2 : ℂ) *
          ∑' l₀ : ℤ,
            Complex.exp
              ((c_lin - 2 * Real.pi * Complex.I * (l₀ : ℝ)) ^ 2 /
                (4 * (headColNormSq M : ℂ))) := by
    have hcongr :
        (fun m₀ : ℤ ↦ g1 (m₀ : ℝ)) =
          fun m₀ : ℤ ↦
            Complex.exp
              (-Real.pi * ((headColNormSq M : ℂ) / (Real.pi : ℂ)) * (m₀ : ℂ) ^ 2 +
                2 * Real.pi * (c_lin / (2 * Real.pi)) * (m₀ : ℂ)) := by
      ext m₀; dsimp [g1]; congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp
    rw [hcongr, Complex.tsum_exp_neg_quadratic ha_re (c_lin / (2 * Real.pi))]
    have hpref :
        (1 : ℂ) / ((headColNormSq M : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) =
          (Real.pi / (headColNormSq M : ℂ)) ^ (1 / 2 : ℂ) := by
      have hs_pi : (headColNormSq M : ℂ) / (Real.pi : ℂ) =
          ((headColNormSq M / Real.pi : ℝ) : ℂ) := by push_cast; rfl
      have hpi_s : (Real.pi : ℂ) / (headColNormSq M : ℂ) =
          ((Real.pi / headColNormSq M : ℝ) : ℂ) := by push_cast; rfl
      rw [hs_pi, hpi_s, ← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div,
        ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_div,
        ← Complex.ofReal_cpow (by positivity)]
      congr 1; rw [one_div, ← Real.inv_rpow (by positivity), inv_div]
    rw [hpref]; congr 2 with l₀; congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hs0 : (headColNormSq M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
  rw [h_lhs, hg1_sum, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l₀ ↦ ?_
  have h1 := integral_gaussQuad_cons_aux M hM b η d (l₀ : ℝ) u'
  have h2 := fourier_gaussQuad_cons M hM b η d (l₀ : ℝ) u'
  dsimp [c_lin]
  calc
    (gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η 0) (reducedConst M b d) u' *
          Complex.exp (-gaussQuadConsRem M b η u')) *
        (Real.pi / (headColNormSq M : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp
        (((η 0 - 2 * ∑ i, (headCol M i : ℂ) * (((tailCols M).mulVec u' i : ℂ) + b i)) -
            2 * Real.pi * Complex.I * (l₀ : ℝ)) ^ 2 /
          (4 * (headColNormSq M : ℂ)))
      = (gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η 0) (reducedConst M b d) u' *
            Complex.exp (-gaussQuadConsRem M b η u')) *
          ((Real.pi / (headColNormSq M : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp
              (((η 0 - 2 * ∑ i, (headCol M i : ℂ) * (((tailCols M).mulVec u' i : ℂ) + b i)) -
                  2 * Real.pi * Complex.I * (l₀ : ℝ)) ^ 2 /
                (4 * (headColNormSq M : ℂ)))) := by ring
    _ = _ := h1.symm.trans h2

private lemma tsum_gaussQuad_eq_tsum_fourier {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (hM : Function.Injective M.mulVec) (b : Fin k → ℂ) (η : Fin n → ℂ) (d : ℂ) :
    (∑' m : Fin n → ℤ, gaussQuad M b η d (fun j ↦ (m j : ℝ))) =
      ∑' l : Fin n → ℤ,
        ∫ u : Fin n → ℝ,
          gaussQuad M b η d u *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (l j : ℝ) * u j) := by
  induction n generalizing k b d with
  | zero =>
    rw [tsum_fintype, tsum_fintype, Fintype.sum_unique, Fintype.sum_unique]
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac default :=
      (Measure.pi_of_empty (fun _ : Fin 0 ↦ (volume : Measure ℝ))).trans
        (congr_arg Measure.dirac (Subsingleton.elim _ _))
    rw [hvol, integral_dirac]
    simp only [Fin.sum_univ_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    have hs_pos : 0 < headColNormSq M := headColNormSq_pos M hM
    have hs_ne : (headColNormSq M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    let z₀ : ℂ := η 0 - 2 * ∑ i : Fin k, (headCol M i : ℂ) * b i
    have hΦ_norm : Summable fun l₀ : ℤ ↦ ‖gauss1dFourier (headColNormSq M) z₀ (l₀ : ℝ)‖ :=
      summable_norm_gauss1d_fourier hs_pos z₀
    have h_int_factor : ∀ (l₀ : ℤ) (l' : Fin n → ℤ),
        (∫ u : Fin (n + 1) → ℝ,
            gaussQuad M b η d u *
              Complex.exp
                (-2 * Real.pi * Complex.I *
                  ∑ j, (Fin.cons (α := fun _ ↦ ℤ) l₀ l' j : ℝ) * u j)) =
          gauss1dFourier (headColNormSq M) z₀ (l₀ : ℝ) *
            ∫ u' : Fin n → ℝ,
              gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η (l₀ : ℝ))
                (reducedConst M b d) u' *
                Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (l' j : ℝ) * u' j) := by
      intro l₀ l'
      have hcongr_j : ∀ j : Fin (n + 1),
          (Fin.cons (α := fun _ ↦ ℤ) l₀ l' j : ℝ) =
            Fin.cons (α := fun _ ↦ ℝ) (l₀ : ℝ) (fun j ↦ (l' j : ℝ)) j :=
        fun j ↦ by refine Fin.cases ?_ ?_ j <;> simp
      refine (integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)).trans
        (fourier_gaussQuad_cons_factor M hM b η d (l₀ : ℝ) (fun j ↦ (l' j : ℝ)))
      simp_rw [hcongr_j]
    have hnorm_indep : ∀ (l₀ : ℤ) (m' : Fin n → ℤ),
        ‖gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η (l₀ : ℝ))
            (reducedConst M b d) (fun j ↦ (m' j : ℝ))‖ =
          ‖gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η 0)
            (reducedConst M b d) (fun j ↦ (m' j : ℝ))‖ := by
      intro l₀ m'
      dsimp [gaussQuad]; rw [Complex.norm_exp, Complex.norm_exp]
      have hdiff :
          (-∑ i : Fin k, (((reducedMat M).mulVec (fun j ↦ (m' j : ℝ)) i : ℂ) +
              reducedBias M b i) ^ 2 +
            ∑ j : Fin n, reducedLinear M η (l₀ : ℝ) j * (m' j : ℂ) + reducedConst M b d) -
          (-∑ i : Fin k, (((reducedMat M).mulVec (fun j ↦ (m' j : ℝ)) i : ℂ) +
              reducedBias M b i) ^ 2 +
            ∑ j : Fin n, reducedLinear M η 0 j * (m' j : ℂ) + reducedConst M b d) =
          ((2 * Real.pi * (l₀ : ℝ) / headColNormSq M *
              ∑ i : Fin k, headCol M i * (tailCols M).mulVec (fun j ↦ (m' j : ℝ)) i : ℝ) : ℂ) *
            Complex.I := by
        have hsub := reducedLinear_sum_sub M η (l₀ : ℝ) (fun j ↦ (m' j : ℝ))
        have heq_sub :
            (-∑ i : Fin k, (((reducedMat M).mulVec (fun j ↦ (m' j : ℝ)) i : ℂ) +
                reducedBias M b i) ^ 2 +
              ∑ j : Fin n, reducedLinear M η (l₀ : ℝ) j * (m' j : ℂ) + reducedConst M b d) -
            (-∑ i : Fin k, (((reducedMat M).mulVec (fun j ↦ (m' j : ℝ)) i : ℂ) +
                reducedBias M b i) ^ 2 +
              ∑ j : Fin n, reducedLinear M η 0 j * (m' j : ℂ) + reducedConst M b d) =
            (∑ j : Fin n, reducedLinear M η (l₀ : ℝ) j * (m' j : ℂ)) -
              (∑ j : Fin n, reducedLinear M η 0 j * (m' j : ℂ)) := by ring
        rw [heq_sub]; push_cast at hsub ⊢; rw [hsub]; ring
      have hre_eq := congr_arg Complex.re hdiff
      rw [Complex.sub_re, re_ofReal_mul_I, sub_eq_zero] at hre_eq
      rw [hre_eq]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)).tsum_eq,
      ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)).tsum_eq]
    simp only [Fin.consEquiv_apply]
    have hsum_m : Summable (Function.uncurry fun (m₀ : ℤ) (m' : Fin n → ℤ) ↦
        gaussQuad M b η d (fun j ↦ (Fin.cons (α := fun _ ↦ ℤ) m₀ m' j : ℝ))) := by
      have h1 := Summable.of_norm (summable_norm_gaussQuad M hM b η d)
      rwa [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)).summable_iff] at h1
    have hsum_mid : Summable (Function.uncurry fun (m' : Fin n → ℤ) (l₀ : ℤ) ↦
        gauss1dFourier (headColNormSq M) z₀ (l₀ : ℝ) *
          gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η (l₀ : ℝ))
            (reducedConst M b d) (fun j ↦ (m' j : ℝ))) := by
      rw [← summable_norm_iff]
      have hm'_norm := summable_norm_gaussQuad (reducedMat M) (gaussProjMat_mul_injective M hM)
        (reducedBias M b) (reducedLinear M η 0) (reducedConst M b d)
      exact (summable_mul_of_summable_norm hm'_norm hΦ_norm).norm.congr fun p ↦ by
        simp only [Function.uncurry, norm_mul, mul_comm, hnorm_indep]
    have hsum_rhs : Summable (Function.uncurry fun (l₀ : ℤ) (l' : Fin n → ℤ) ↦
        gauss1dFourier (headColNormSq M) z₀ (l₀ : ℝ) *
          ∫ u' : Fin n → ℝ,
            gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η (l₀ : ℝ))
              (reducedConst M b d) u' *
              Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (l' j : ℝ) * u' j)) := by
      have h1 := Summable.of_norm (summable_norm_fourier_gaussQuad M hM b η d)
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)).summable_iff] at h1
      exact h1.congr fun p ↦ h_int_factor p.1 p.2
    have hstep1 : ∀ m' : Fin n → ℤ,
        (∑' m₀ : ℤ, gaussQuad M b η d (fun j ↦ (Fin.cons (α := fun _ ↦ ℤ) m₀ m' j : ℝ))) =
          ∑' l₀ : ℤ, gauss1dFourier (headColNormSq M) z₀ (l₀ : ℝ) *
            gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η (l₀ : ℝ))
              (reducedConst M b d) (fun j ↦ (m' j : ℝ)) := fun m' ↦ by
      have hcongr : (fun m₀ : ℤ ↦
          gaussQuad M b η d (fun j ↦ (Fin.cons (α := fun _ ↦ ℤ) m₀ m' j : ℝ))) =
          fun m₀ : ℤ ↦ gaussQuad M b η d (Fin.cons (m₀ : ℝ) (fun j ↦ (m' j : ℝ))) := by
        ext m₀; congr 1; ext j; refine Fin.cases ?_ ?_ j <;> simp
      rw [hcongr, tsum_gaussQuad_cons_row M hM b η d]
    have hrhs_congr :
        (∑' p : ℤ × (Fin n → ℤ), ∫ u : Fin (n + 1) → ℝ, gaussQuad M b η d u *
            Complex.exp (-2 * Real.pi * Complex.I *
              ∑ j, (Fin.cons (α := fun _ ↦ ℤ) p.1 p.2 j : ℝ) * u j)) =
          ∑' p : ℤ × (Fin n → ℤ),
            (Function.uncurry fun (l₀ : ℤ) (l' : Fin n → ℤ) ↦
              gauss1dFourier (headColNormSq M) z₀ (l₀ : ℝ) *
                ∫ u' : Fin n → ℝ,
                  gaussQuad (reducedMat M) (reducedBias M b) (reducedLinear M η (l₀ : ℝ))
                    (reducedConst M b d) u' *
                    Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (l' j : ℝ) * u' j)) p :=
      tsum_congr fun p ↦ h_int_factor p.1 p.2
    change (∑' p : ℤ × (Fin n → ℤ),
      (Function.uncurry fun (m₀ : ℤ) (m' : Fin n → ℤ) ↦
        gaussQuad M b η d (fun j ↦ (Fin.cons (α := fun _ ↦ ℤ) m₀ m' j : ℝ))) p) = _
    rw [hsum_m.tsum_prod]; dsimp only [Function.uncurry]
    rw [← hsum_m.tsum_comm, hrhs_congr, hsum_rhs.tsum_prod]; dsimp only [Function.uncurry]
    simp_rw [hstep1]
    rw [← hsum_mid.tsum_comm]
    refine tsum_congr fun l₀ ↦ ?_
    rw [tsum_mul_left, tsum_mul_left, ih (reducedMat M) (gaussProjMat_mul_injective M hM)
      (reducedBias M b) (reducedLinear M η (l₀ : ℝ)) (reducedConst M b d)]

/-! ### Bravais lattice Gaussian Poisson summation -/

private lemma bravais_smul_mulVec_injective {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) {c : ℝ} (hc : 0 < c) :
    Function.Injective (c • A).mulVec := by
  have hA_inj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hA))
  intro u₁ u₂ hu
  apply hA_inj
  have : c • A.mulVec u₁ = c • A.mulVec u₂ := by simpa [Matrix.smul_mulVec] using hu
  exact smul_right_injective _ hc.ne' this

private lemma gaussQuad_bravais_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) {lam t : ℝ} (u : Fin n → ℝ) :
    gaussQuad ((Real.sqrt Real.pi * t / lam) • A)
        (fun i ↦ -(((Real.sqrt Real.pi * t / lam) * r i : ℝ) : ℂ)) 0 0 u =
      Complex.exp (-Real.pi * (∑ i, (A.mulVec u i - r i) ^ 2) * t ^ 2 / lam ^ 2) := by
  dsimp [gaussQuad]; congr 1
  simp only [zero_mul, Finset.sum_const_zero, add_zero, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul]
  have hc2 :
      ((Real.sqrt Real.pi * t / lam : ℝ) : ℂ) ^ 2 = ((Real.pi * t ^ 2 / lam ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]; congr 1; rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  have hterm : ∀ i : Fin n,
      (((Real.sqrt Real.pi * t / lam * A.mulVec u i : ℝ) : ℂ) +
          -(((Real.sqrt Real.pi * t / lam) * r i : ℝ) : ℂ)) ^ 2 =
        ((Real.sqrt Real.pi * t / lam : ℝ) : ℂ) ^ 2 *
          (((A.mulVec u i - r i : ℝ) : ℂ)) ^ 2 := by
    intro i; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, hc2]; push_cast; ring

namespace Matrix

/-- Absolute summability of the shifted Gaussian series over a non-degenerate primal Bravais
lattice `A ℤ^n`. -/
theorem summable_bravais_gaussian_primal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) (r : Fin n → ℝ) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    Summable fun m : Fin n → ℤ ↦
      Complex.exp
        (-Real.pi * (∑ i, (A.mulVec (fun j ↦ (m j : ℝ)) i - r i) ^ 2) * t ^ 2 / lam ^ 2) := by
  let c : ℝ := Real.sqrt Real.pi * t / lam
  have hc : 0 < c := by positivity
  let b : Fin n → ℂ := fun i ↦ -((c * r i : ℝ) : ℂ)
  have hM := bravais_smul_mulVec_injective A hA hc
  refine (Summable.of_norm (summable_norm_gaussQuad (c • A) hM b 0 0)).congr fun m ↦ ?_
  exact gaussQuad_bravais_eq A r (fun j ↦ (m j : ℝ))

/-- Absolute summability of the oscillatory Gaussian series over the dual Bravais lattice
`A⁻¹ᵀ ℤ^n`. -/
theorem summable_bravais_gaussian_dual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) (r : Fin n → ℝ) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    Summable fun l : Fin n → ℤ ↦
      Complex.exp
        (-2 * Real.pi * Complex.I * ∑ i, (A⁻¹ᵀ.mulVec (fun j ↦ (l j : ℝ)) i) * r i) *
        Complex.exp
          (-Real.pi * (∑ i, (A⁻¹ᵀ.mulVec (fun j ↦ (l j : ℝ)) i) ^ 2) * lam ^ 2 / t ^ 2) := by
  have hAinv : A⁻¹ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hA
  refine Summable.of_norm ?_
  refine (Summable.norm (summable_bravais_gaussian_primal A⁻¹ᵀ hAinv 0 ht hlam)).congr fun l ↦ ?_
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp]
  have hre :
      (-2 * Real.pi * Complex.I *
        ((∑ i, (A⁻¹ᵀ.mulVec (fun j ↦ (l j : ℝ)) i) * r i : ℝ) : ℂ)).re = 0 := by
    have :
        -2 * Real.pi * Complex.I *
            ((∑ i, (A⁻¹ᵀ.mulVec (fun j ↦ (l j : ℝ)) i) * r i : ℝ) : ℂ) =
          ((-2 * Real.pi * ∑ i, (A⁻¹ᵀ.mulVec (fun j ↦ (l j : ℝ)) i) * r i : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
    rw [this, re_ofReal_mul_I]
  rw [hre, Real.exp_zero, one_mul]; congr 2; simp only [Pi.zero_apply, sub_zero]

/-- **Bravais lattice Gaussian Poisson summation**: for an invertible `n × n` real matrix `A`,
`r : Fin n → ℝ`, and `0 < lam`, `0 < t`,
`∑' m : Fin n → ℤ, exp (-π * ∑ i, (A m - r)_i ^ 2 * t ^ 2 / lam ^ 2)
  = ((lam / t) ^ n / |det A|) * ∑' l : Fin n → ℤ,
      exp (-2 * π * I * ∑ i, (A⁻¹ᵀ l)_i * r_i) *
        exp (-π * ∑ i, (A⁻¹ᵀ l)_i ^ 2 * lam ^ 2 / t ^ 2)`. -/
theorem bravais_gaussian_poisson_summation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) (r : Fin n → ℝ) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    ∑' m : Fin n → ℤ,
        Complex.exp
          (-Real.pi * (∑ i, (A.mulVec (fun j ↦ (m j : ℝ)) i - r i) ^ 2) * t ^ 2 / lam ^ 2) =
      (((lam / t) ^ n / |A.det| : ℝ) : ℂ) *
        ∑' l : Fin n → ℤ,
          Complex.exp
            (-2 * Real.pi * Complex.I * ∑ i, (A⁻¹ᵀ.mulVec (fun j ↦ (l j : ℝ)) i) * r i) *
            Complex.exp
              (-Real.pi * (∑ i, (A⁻¹ᵀ.mulVec (fun j ↦ (l j : ℝ)) i) ^ 2) * lam ^ 2 / t ^ 2) := by
  have hc : 0 < Real.sqrt Real.pi * t / lam := by positivity
  have hM := bravais_smul_mulVec_injective A hA hc
  have hpois := tsum_gaussQuad_eq_tsum_fourier _ hM
    (fun i ↦ -(((Real.sqrt Real.pi * t / lam) * r i : ℝ) : ℂ)) 0 0
  simp_rw [gaussQuad_bravais_eq] at hpois
  rw [hpois, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  let y : Fin n → ℝ := fun j ↦ (l j : ℝ)
  let ξ : Fin n → ℝ := A⁻¹ᵀ.mulVec y
  have hdot : ∀ u : Fin n → ℝ, ∑ j, y j * u j = ∑ i, ξ i * A.mulVec u i := by
    intro u
    have hinv : Aᵀ * A⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A (Ne.isUnit hA), Matrix.transpose_one]
    have hy : Aᵀ.mulVec ξ = y := by dsimp [ξ]; rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    calc
      ∑ j, y j * u j = dotProduct (Aᵀ.mulVec ξ) u := by rw [hy]; rfl
      _ = dotProduct (ξ ᵥ* A) u := by rw [Matrix.mulVec_transpose]
      _ = dotProduct ξ (A.mulVec u) := (Matrix.dotProduct_mulVec ξ A u).symm
      _ = ∑ i, ξ i * A.mulVec u i := rfl
  let f : (Fin n → ℝ) → ℂ := fun x ↦
    Complex.exp (-Real.pi * (∑ i, (x i - r i) ^ 2) * t ^ 2 / lam ^ 2) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i, ξ i * x i)
  have hint_eq :
      (∫ u : Fin n → ℝ,
          Complex.exp (-Real.pi * (∑ i, (A.mulVec u i - r i) ^ 2) * t ^ 2 / lam ^ 2) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (l j : ℝ) * u j)) =
        ∫ u : Fin n → ℝ, f (A.mulVec u) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp [f]; congr 3
    have hdot_u := hdot u; dsimp [y] at hdot_u
    have hc' : (((∑ j, (l j : ℝ) * u j : ℝ) : ℂ)) = ((∑ i, ξ i * A.mulVec u i : ℝ) : ℂ) :=
      congr_arg Complex.ofReal hdot_u
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hc'
  rw [hint_eq]
  let T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := A.mulVecLin
  have hT_det : LinearMap.det T = A.det := Matrix.det_mulVecLin A
  have hT_ne : LinearMap.det T ≠ 0 := by rwa [hT_det]
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := (T.equivOfDetNeZero hT_ne).toContinuousLinearEquiv
  have he_apply : ∀ u : Fin n → ℝ, e u = A.mulVec u := fun u ↦ Matrix.mulVecLin_apply A u
  have hcov : (∫ u : Fin n → ℝ, f (A.mulVec u)) = |A.det|⁻¹ * ∫ x : Fin n → ℝ, f x := by
    have h1 :
        (∫ u : Fin n → ℝ, f (A.mulVec u)) =
          ∫ u : Fin n → ℝ, f (e.toHomeomorph.toMeasurableEquiv u) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); simp [he_apply]
    rw [h1, ← integral_map_equiv e.toHomeomorph.toMeasurableEquiv f]
    have hmap : Measure.map (e.toHomeomorph.toMeasurableEquiv) volume =
        ENNReal.ofReal (|A.det|⁻¹) • volume := by
      have hm := Measure.map_linearMap_addHaar_pi_eq_smul_addHaar (f := T) hT_ne volume
      rw [hT_det, abs_inv] at hm; exact hm
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)),
      Complex.real_smul]
  rw [hcov, integral_cexp_neg_pi_sum_sub_sq_mul_cexp_neg_two_pi_I_sum r ξ hlam ht]
  dsimp [ξ, y]; push_cast; ring

/-- `EuclideanSpace ℝ (Fin n)` form of Bravais lattice Gaussian Poisson summation. -/
theorem bravais_gaussian_poisson_summation_euclidean {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) (r : EuclideanSpace ℝ (Fin n)) {lam t : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) :
    ∑' m : Fin n → ℤ,
        Complex.exp
          (-Real.pi * ‖WithLp.toLp 2 (A.mulVec fun j ↦ (m j : ℝ)) - r‖ ^ 2 * t ^ 2 /
            lam ^ 2) =
      (((lam / t) ^ n / |A.det| : ℝ) : ℂ) *
        ∑' l : Fin n → ℤ,
          Complex.exp (-2 * Real.pi * Complex.I *
            inner ℝ (WithLp.toLp 2 (A⁻¹ᵀ.mulVec fun j ↦ (l j : ℝ))) r) *
            Complex.exp (-Real.pi *
              ‖WithLp.toLp 2 (A⁻¹ᵀ.mulVec fun j ↦ (l j : ℝ))‖ ^ 2 * lam ^ 2 / t ^ 2) := by
  have hnorm1 : ∀ m : Fin n → ℤ,
      ‖WithLp.toLp 2 (A.mulVec fun j ↦ (m j : ℝ)) - r‖ ^ 2 =
        ∑ i, (A.mulVec (fun j ↦ (m j : ℝ)) i - r.ofLp i) ^ 2 := by
    intro m; rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hinner1 : ∀ l : Fin n → ℤ,
      inner ℝ (WithLp.toLp 2 (A⁻¹ᵀ.mulVec fun j ↦ (l j : ℝ))) r =
        ∑ i, (A⁻¹ᵀ.mulVec (fun j ↦ (l j : ℝ)) i) * r.ofLp i := by
    intro l; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hnorm2 : ∀ l : Fin n → ℤ,
      ‖WithLp.toLp 2 (A⁻¹ᵀ.mulVec fun j ↦ (l j : ℝ))‖ ^ 2 =
        ∑ i, (A⁻¹ᵀ.mulVec (fun j ↦ (l j : ℝ)) i) ^ 2 := by
    intro l; rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  simp_rw [← Complex.ofReal_pow, hnorm1, hinner1, hnorm2, Complex.ofReal_pow]
  exact bravais_gaussian_poisson_summation A hA (WithLp.ofLp r) hlam ht

end Matrix

end
