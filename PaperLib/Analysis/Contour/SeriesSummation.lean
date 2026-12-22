module

public import TauCeti.Analysis.Contour.Curve.Rectangle
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Addition
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign

/-!
# Contour Summation of Bilateral and Alternating Infinite Series

This module develops contour residue summation of bilateral series $\sum_{n \in \mathbb{Z}} f(n)$
and alternating series $\sum_{n \in \mathbb{Z}} (-1)^n f(n)$ via integration of
$\pi \cot(\pi z)\,f(z)$ and $\frac{\pi}{\sin(\pi z)}\,f(z)$ around expanding half-integer squares
$\mathcal{Q}_N = [-(N + \frac{1}{2}), N + \frac{1}{2}]^2 \subset \mathbb{C}$:

1. **Half-integer squares (`halfIntSquare`, `halfIntSquareBoundary`)**: coordinate, integer, and
   frontier characterizations, and `(N : ℝ) + 1 / 2 ≤ ‖z‖` on $\partial\mathcal{Q}_N$.
2. **Integer residues and uniform bounds**: simple-pole residues at $n \in \mathbb{Z}$ and uniform
   kernel bounds `‖Complex.cot (Real.pi * z)‖ ≤ 2` and `‖(Complex.sin (Real.pi * z))⁻¹‖ ≤ 2` on
   $\partial\mathcal{Q}_N$.
3. **Bilateral and alternating residue summation**: symmetric partial-sum limits over
   $\{n \in [-N, N] : n \notin S\}$ under $z f(z) \to 0$ as $\|z\| \to \infty$, pole-free forms on
   $\mathbb{Z}$, and `tsum` evaluations under `Summable` or $\|z^2 f(z)\| \le M$
   (used downstream in `PaperLib.Analysis.Contour.CosecantSeries`).

## Main declarations

- `TauCeti.Contour.halfIntSquareLower`, `TauCeti.Contour.halfIntSquareUpper`,
  `TauCeti.Contour.halfIntSquare`, `TauCeti.Contour.halfIntSquareBoundary`
- `TauCeti.Contour.mem_halfIntSquare_iff`, `TauCeti.Contour.intCast_mem_halfIntSquare_iff`,
  `TauCeti.Contour.mem_frontier_halfIntSquare_iff`,
  `TauCeti.Contour.le_norm_of_mem_frontier_halfIntSquare`
- `TauCeti.Contour.residue_pi_mul_cot_pi_mul_intCast`,
  `TauCeti.Contour.residue_cot_at_pi_mul_intCast`,
  `TauCeti.Contour.residue_pi_div_sin_pi_mul_intCast`,
  `TauCeti.Contour.residue_pi_mul_cot_pi_mul_mul_intCast`,
  `TauCeti.Contour.residue_pi_div_sin_pi_mul_mul_intCast`
- `TauCeti.Contour.notMem_intCast_of_mem_frontier_halfIntSquare`,
  `TauCeti.Contour.sin_pi_mul_ne_zero_of_mem_frontier_halfIntSquare`,
  `TauCeti.Contour.norm_cot_pi_mul_le_two_of_mem_frontier_halfIntSquare`,
  `TauCeti.Contour.norm_inv_sin_pi_mul_le_two_of_mem_frontier_halfIntSquare`
- `TauCeti.Contour.tendsto_sum_Icc_sdiff_eq_neg_sum_residue_cot`,
  `TauCeti.Contour.tendsto_sum_Icc_neg_one_zpow_sdiff_eq_neg_sum_residue_csc`,
  `TauCeti.Contour.tendsto_sum_Icc_eq_neg_sum_residue_cot`,
  `TauCeti.Contour.tendsto_sum_Icc_neg_one_zpow_eq_neg_sum_residue_csc`
- `TauCeti.Contour.summable_int_of_norm_sq_mul_le`,
  `TauCeti.Contour.summable_int_neg_one_zpow_mul_of_norm_sq_mul_le`,
  `TauCeti.Contour.tsum_int_eq_neg_sum_residue_cot`,
  `TauCeti.Contour.tsum_int_neg_one_zpow_eq_neg_sum_residue_csc`
-/

public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open scoped Interval

namespace TauCeti.Contour

/-! ### Half-integer square contours and geometry -/

/-- Lower-left corner $-(N + \frac{1}{2}) - (N + \frac{1}{2}) i$ of the $N$-th half-integer square
contour $\mathcal{Q}_N$. -/
def halfIntSquareLower (N : ℕ) : ℂ :=
  -((N : ℝ) + 1 / 2) - ((N : ℝ) + 1 / 2) * Complex.I

/-- Defining formula for `halfIntSquareLower`. -/
lemma halfIntSquareLower_def (N : ℕ) :
    halfIntSquareLower N = -((N : ℝ) + 1 / 2) - ((N : ℝ) + 1 / 2) * Complex.I :=
  (rfl)

/-- Real part of the lower-left corner `halfIntSquareLower N`. -/
@[simp, grind =]
lemma halfIntSquareLower_re (N : ℕ) : (halfIntSquareLower N).re = -((N : ℝ) + 1 / 2) := by
  simp [halfIntSquareLower]

/-- Imaginary part of the lower-left corner `halfIntSquareLower N`. -/
@[simp, grind =]
lemma halfIntSquareLower_im (N : ℕ) : (halfIntSquareLower N).im = -((N : ℝ) + 1 / 2) := by
  simp [halfIntSquareLower]

/-- Upper-right corner $(N + \frac{1}{2}) + (N + \frac{1}{2}) i$ of the $N$-th half-integer square
contour $\mathcal{Q}_N$. -/
def halfIntSquareUpper (N : ℕ) : ℂ :=
  ((N : ℝ) + 1 / 2) + ((N : ℝ) + 1 / 2) * Complex.I

/-- Defining formula for `halfIntSquareUpper`. -/
lemma halfIntSquareUpper_def (N : ℕ) :
    halfIntSquareUpper N = ((N : ℝ) + 1 / 2) + ((N : ℝ) + 1 / 2) * Complex.I :=
  (rfl)

/-- Real part of the upper-right corner `halfIntSquareUpper N`. -/
@[simp, grind =]
lemma halfIntSquareUpper_re (N : ℕ) : (halfIntSquareUpper N).re = (N : ℝ) + 1 / 2 := by
  simp [halfIntSquareUpper]

/-- Imaginary part of the upper-right corner `halfIntSquareUpper N`. -/
@[simp, grind =]
lemma halfIntSquareUpper_im (N : ℕ) : (halfIntSquareUpper N).im = (N : ℝ) + 1 / 2 := by
  simp [halfIntSquareUpper]

/-- The closed half-integer square $\mathcal{Q}_N = [-(N + \frac{1}{2}), N + \frac{1}{2}] \times
[-(N + \frac{1}{2}), N + \frac{1}{2}] \subset \mathbb{C}$. -/
def halfIntSquare (N : ℕ) : Set ℂ :=
  Complex.Rectangle (halfIntSquareLower N) (halfIntSquareUpper N)

/-- Defining formula for `halfIntSquare`. -/
lemma halfIntSquare_def (N : ℕ) :
    halfIntSquare N = Complex.Rectangle (halfIntSquareLower N) (halfIntSquareUpper N) :=
  (rfl)

/-- Counterclockwise polygonal boundary parametrization of $\partial\mathcal{Q}_N$ on $[0, 4]$. -/
noncomputable def halfIntSquareBoundary (N : ℕ) : ℝ → ℂ :=
  Complex.rectBoundary (halfIntSquareLower N) (halfIntSquareUpper N)

/-- Defining formula for `halfIntSquareBoundary`. -/
lemma halfIntSquareBoundary_def (N : ℕ) :
    halfIntSquareBoundary N = Complex.rectBoundary (halfIntSquareLower N) (halfIntSquareUpper N) :=
  (rfl)

/-- The boundary parametrization `halfIntSquareBoundary N` starts at `halfIntSquareLower N` at
parameter `0`. -/
@[simp, grind =]
lemma halfIntSquareBoundary_zero (N : ℕ) : halfIntSquareBoundary N 0 = halfIntSquareLower N := by
  simp [halfIntSquareBoundary]

/-- The boundary parametrization `halfIntSquareBoundary N` closes at `halfIntSquareLower N` at
parameter `4`. -/
@[simp, grind =]
lemma halfIntSquareBoundary_four (N : ℕ) : halfIntSquareBoundary N 4 = halfIntSquareLower N := by
  simp [halfIntSquareBoundary]

/-- Membership in `halfIntSquare N` holds if and only if both $|\mathrm{Re}\,z|$ and
$|\mathrm{Im}\,z|$ are at most $N + \frac{1}{2}$. -/
@[simp, grind =]
lemma mem_halfIntSquare_iff {N : ℕ} {z : ℂ} :
    z ∈ halfIntSquare N ↔ |z.re| ≤ (N : ℝ) + 1 / 2 ∧ |z.im| ≤ (N : ℝ) + 1 / 2 := by
  have hle : -((N : ℝ) + 1 / 2) ≤ (N : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  simp only [halfIntSquare, Complex.Rectangle, mem_reProdIm, halfIntSquareLower_re,
    halfIntSquareUpper_re, halfIntSquareLower_im, halfIntSquareUpper_im, uIcc_of_le hle,
    mem_Icc, abs_le]

/-- An integer $n \in \mathbb{Z}$ lies in `halfIntSquare N` if and only if $-N \le n \le N$. -/
@[grind =]
lemma intCast_mem_halfIntSquare_iff {N : ℕ} {n : ℤ} :
    (n : ℂ) ∈ halfIntSquare N ↔ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  rw [mem_halfIntSquare_iff, Finset.mem_Icc]
  simp only [intCast_re, intCast_im, abs_zero, abs_le]
  have h0 : (0 : ℝ) ≤ (N : ℝ) + 1 / 2 := by positivity
  simp only [h0, and_true]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (-(N : ℤ) : ℝ) - 1 < (n : ℝ) := by push_cast; linarith
    have h2' : (n : ℝ) < ((N : ℤ) : ℝ) + 1 := by push_cast; linarith
    have i1 : -(N : ℤ) - 1 < n := by exact_mod_cast h1'
    have i2 : n < (N : ℤ) + 1 := by exact_mod_cast h2'
    omega
  · rintro ⟨h1, h2⟩
    have r1 : (-(N : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    have r2 : (n : ℝ) ≤ ((N : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at r1 r2
    exact ⟨by linarith, by linarith⟩

/-- A complex number lies on `frontier (halfIntSquare N)` if and only if
$\max(|\mathrm{Re}\,z|, |\mathrm{Im}\,z|) = N + \frac{1}{2}$. -/
lemma mem_frontier_halfIntSquare_iff {N : ℕ} {z : ℂ} :
    z ∈ frontier (halfIntSquare N) ↔ max |z.re| |z.im| = (N : ℝ) + 1 / 2 := by
  have hpos : (0 : ℝ) ≤ (N : ℝ) + 1 / 2 := by positivity
  have hle : -((N : ℝ) + 1 / 2) ≤ (N : ℝ) + 1 / 2 := by linarith
  have habs (x : ℝ) : x = -((N : ℝ) + 1 / 2) ∨ x = (N : ℝ) + 1 / 2 ↔ |x| = (N : ℝ) + 1 / 2 := by
    rw [abs_eq hpos, or_comm]
  rw [halfIntSquare, Complex.frontier_rectangle]
  simp only [mem_union, mem_reProdIm, halfIntSquareLower_re, halfIntSquareUpper_re,
    halfIntSquareLower_im, halfIntSquareUpper_im, uIcc_of_le hle, mem_Icc, mem_insert_iff,
    mem_singleton_iff, ← abs_le, habs]
  constructor
  · rintro (⟨hre, him⟩ | ⟨hre, him⟩)
    · rw [him, max_eq_right hre]
    · rw [hre, max_eq_left him]
  · intro hmax
    rcases le_total |z.re| |z.im| with h | h
    · left
      have him : |z.im| = (N : ℝ) + 1 / 2 := by rwa [max_eq_right h] at hmax
      exact ⟨h.trans_eq him, him⟩
    · right
      have hre : |z.re| = (N : ℝ) + 1 / 2 := by rwa [max_eq_left h] at hmax
      exact ⟨hre, h.trans_eq hre⟩

/-- Every point $z$ on `frontier (halfIntSquare N)` satisfies $N + \frac{1}{2} \le \|z\|$. -/
lemma le_norm_of_mem_frontier_halfIntSquare {N : ℕ} {z : ℂ}
    (hz : z ∈ frontier (halfIntSquare N)) : (N : ℝ) + 1 / 2 ≤ ‖z‖ := by
  rw [← mem_frontier_halfIntSquare_iff.mp hz]
  exact max_le (abs_re_le_norm z) (abs_im_le_norm z)

/-! ### Integer residues and uniform half-integer square bounds -/

private lemma cos_pi_mul_intCast (n : ℤ) :
    Complex.cos ((Real.pi : ℂ) * (n : ℂ)) = (-1 : ℂ) ^ n := by
  rw [mul_comm, ← ofReal_intCast, ← ofReal_mul, ← ofReal_cos, Real.cos_int_mul_pi]
  push_cast
  rfl

/-- If $f \colon \mathbb{C} \to \mathbb{C}$ is analytic at an integer $n \in \mathbb{Z}$, then the
residue of $z \mapsto \pi \cot(\pi z)\,f(z)$ at $n$ equals $f(n)$. -/
theorem residue_pi_mul_cot_pi_mul_mul_intCast {f : ℂ → ℂ} (n : ℤ) (hf : AnalyticAt ℂ f (n : ℂ)) :
    residue (fun z : ℂ ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) * f z) (n : ℂ) =
      f (n : ℂ) := by
  have hrew : (fun z : ℂ ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) * f z) =
      fun z : ℂ ↦ ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) * f z) /
        Complex.sin ((Real.pi : ℂ) * z) := by
    ext z
    rw [Complex.cot_eq_cos_div_sin]
    ring
  have hda : HasDerivAt (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w))
      ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * (n : ℂ))) (n : ℂ) := by
    simpa [mul_comm] using ((hasDerivAt_id (n : ℂ)).const_mul (Real.pi : ℂ)).csin
  have hsin : Complex.sin ((Real.pi : ℂ) * (n : ℂ)) = 0 := by
    rw [mul_comm]
    exact Complex.sin_int_mul_pi n
  have hpc : (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * (n : ℂ)) ≠ 0 := by
    rw [cos_pi_mul_intCast]
    exact mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (zpow_ne_zero n (by norm_num))
  have hderiv_ne : deriv (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z)) (n : ℂ) ≠ 0 := by
    rw [hda.deriv]
    exact hpc
  have hcos_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.cos ((Real.pi : ℂ) * w)) (n : ℂ) :=
    Complex.analyticAt_cos.comp_of_eq (AnalyticAt.fun_mul analyticAt_const analyticAt_id) rfl
  have hsin_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w)) (n : ℂ) :=
    Complex.analyticAt_sin.comp_of_eq (AnalyticAt.fun_mul analyticAt_const analyticAt_id) rfl
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) * f z)
      (n : ℂ) :=
    AnalyticAt.fun_mul (AnalyticAt.fun_mul analyticAt_const hcos_an) hf
  rw [hrew, residue_div_of_zero_deriv_ne_zero hg hsin_an hsin hderiv_ne,
    hda.deriv, mul_div_cancel_left₀ _ hpc]

/-- If $f \colon \mathbb{C} \to \mathbb{C}$ is analytic at an integer $n \in \mathbb{Z}$, then the
residue of $z \mapsto \frac{\pi}{\sin(\pi z)}\,f(z)$ at $n$ equals $(-1)^n f(n)$. -/
theorem residue_pi_div_sin_pi_mul_mul_intCast {f : ℂ → ℂ} (n : ℤ) (hf : AnalyticAt ℂ f (n : ℂ)) :
    residue (fun z : ℂ ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) * f z) (n : ℂ) =
      (-1 : ℂ) ^ n * f (n : ℂ) := by
  have hrew : (fun z : ℂ ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) * f z) =
      fun z : ℂ ↦ ((Real.pi : ℂ) * f z) / Complex.sin ((Real.pi : ℂ) * z) := by
    ext z
    ring
  have hda : HasDerivAt (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w))
      ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * (n : ℂ))) (n : ℂ) := by
    simpa [mul_comm] using ((hasDerivAt_id (n : ℂ)).const_mul (Real.pi : ℂ)).csin
  have hsin : Complex.sin ((Real.pi : ℂ) * (n : ℂ)) = 0 := by
    rw [mul_comm]
    exact Complex.sin_int_mul_pi n
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpc : (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * (n : ℂ)) ≠ 0 := by
    rw [cos_pi_mul_intCast]
    exact mul_ne_zero hpi (zpow_ne_zero n (by norm_num))
  have hderiv_ne : deriv (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z)) (n : ℂ) ≠ 0 := by
    rw [hda.deriv]
    exact hpc
  have hsin_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w)) (n : ℂ) :=
    Complex.analyticAt_sin.comp_of_eq (AnalyticAt.fun_mul analyticAt_const analyticAt_id) rfl
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) * f z) (n : ℂ) :=
    AnalyticAt.fun_mul analyticAt_const hf
  rw [hrew, residue_div_of_zero_deriv_ne_zero hg hsin_an hsin hderiv_ne,
    hda.deriv, cos_pi_mul_intCast]
  have hinv : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
    rw [← inv_zpow, inv_neg, inv_one]
  rw [mul_div_mul_left _ _ hpi, div_eq_mul_inv, mul_comm, hinv]

/-- At every integer $n \in \mathbb{Z}$, the periodic kernel $z \mapsto \pi \cot(\pi z)$ has
residue $1$. -/
theorem residue_pi_mul_cot_pi_mul_intCast (n : ℤ) :
    residue (fun z : ℂ ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z)) (n : ℂ) = 1 := by
  simpa using residue_pi_mul_cot_pi_mul_mul_intCast (f := fun _ ↦ 1) n analyticAt_const

/-- At every integer multiple $\pi n$ ($n \in \mathbb{Z}$), $\cot$ has residue $1$. -/
@[simp]
theorem residue_cot_at_pi_mul_intCast (n : ℤ) :
    residue Complex.cot ((Real.pi : ℂ) * (n : ℂ)) = 1 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := residue_pi_mul_cot_pi_mul_intCast n
  rwa [residue_const_mul, residue_comp_const_mul, mul_inv_cancel_left₀ hpi] at h

/-- At every integer $n \in \mathbb{Z}$, the periodic cosecant kernel
$z \mapsto \frac{\pi}{\sin(\pi z)}$ has residue $(-1)^n$. -/
@[simp]
theorem residue_pi_div_sin_pi_mul_intCast (n : ℤ) :
    residue (fun z : ℂ ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) (n : ℂ) =
      (-1 : ℂ) ^ n := by
  simpa using residue_pi_div_sin_pi_mul_mul_intCast (f := fun _ ↦ 1) n analyticAt_const

/-- The frontier of the half-integer square $\mathcal{Q}_N$ avoids every integer $n \in \mathbb{Z}$.
-/
theorem notMem_intCast_of_mem_frontier_halfIntSquare {N : ℕ} {z : ℂ}
    (hz : z ∈ frontier (halfIntSquare N)) (n : ℤ) : z ≠ (n : ℂ) := by
  rintro rfl
  rw [mem_frontier_halfIntSquare_iff, intCast_re, intCast_im, abs_zero,
    max_eq_left (abs_nonneg _), ← Int.cast_abs] at hz
  have hcast : ((2 * |n| : ℤ) : ℝ) = ((2 * (N : ℤ) + 1 : ℤ) : ℝ) := by
    calc ((2 * |n| : ℤ) : ℝ) = 2 * ((|n| : ℤ) : ℝ) := by push_cast; ring
      _ = 2 * ((N : ℝ) + 1 / 2) := by rw [hz]
      _ = ((2 * (N : ℤ) + 1 : ℤ) : ℝ) := by push_cast; ring
  have hi : 2 * |n| = 2 * (N : ℤ) + 1 := Int.cast_injective hcast
  omega

/-- On `frontier (halfIntSquare N)`, $\sin(\pi z)$ never vanishes. -/
theorem sin_pi_mul_ne_zero_of_mem_frontier_halfIntSquare {N : ℕ} {z : ℂ}
    (hz : z ∈ frontier (halfIntSquare N)) : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 :=
  sin_pi_mul_ne_zero (mem_integerComplement_iff.mpr fun ⟨n, hn⟩ ↦
    notMem_intCast_of_mem_frontier_halfIntSquare hz n hn.symm)

private lemma normSq_sin_pi_mul (z : ℂ) :
    Complex.normSq (Complex.sin ((Real.pi : ℂ) * z)) =
      Real.sin (Real.pi * z.re) ^ 2 + Real.sinh (Real.pi * z.im) ^ 2 := by
  have hz : (Real.pi : ℂ) * z = ((Real.pi * z.re : ℝ) : ℂ) + ((Real.pi * z.im : ℝ) : ℂ) * I := by
    nth_rw 1 [← re_add_im z]
    push_cast
    ring
  rw [hz, Complex.sin_add_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sinh,
    ← ofReal_mul, ← ofReal_mul, Complex.normSq_add_mul_I]
  linear_combination Real.sin (Real.pi * z.re) ^ 2 * Real.cosh_sq_sub_sinh_sq (Real.pi * z.im) +
    Real.sinh (Real.pi * z.im) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * z.re)

private lemma normSq_cos_pi_mul (z : ℂ) :
    Complex.normSq (Complex.cos ((Real.pi : ℂ) * z)) =
      Real.cos (Real.pi * z.re) ^ 2 + Real.sinh (Real.pi * z.im) ^ 2 := by
  have hz : (Real.pi : ℂ) * z = ((Real.pi * z.re : ℝ) : ℂ) + ((Real.pi * z.im : ℝ) : ℂ) * I := by
    nth_rw 1 [← re_add_im z]
    push_cast
    ring
  rw [hz, Complex.cos_add_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sinh,
    ← ofReal_mul, ← ofReal_mul, sub_eq_add_neg, ← neg_mul, ← ofReal_neg, Complex.normSq_add_mul_I]
  linear_combination Real.cos (Real.pi * z.re) ^ 2 * Real.cosh_sq_sub_sinh_sq (Real.pi * z.im) +
    Real.sinh (Real.pi * z.im) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * z.re)

private lemma normSq_sin_and_cos_bounds_of_mem_frontier_halfIntSquare {N : ℕ} {z : ℂ}
    (hz : z ∈ frontier (halfIntSquare N)) :
    1 ≤ Complex.normSq (Complex.sin ((Real.pi : ℂ) * z)) ∧
      Complex.normSq (Complex.cos ((Real.pi : ℂ) * z)) ≤
        4 * Complex.normSq (Complex.sin ((Real.pi : ℂ) * z)) := by
  rw [mem_frontier_halfIntSquare_iff] at hz
  rw [normSq_sin_pi_mul, normSq_cos_pi_mul]
  have hpos : (0 : ℝ) ≤ (N : ℝ) + 1 / 2 := by positivity
  rcases max_choice |z.re| |z.im| with hmax | hmax
  · have hre : |z.re| = (N : ℝ) + 1 / 2 := hmax.symm.trans hz
    have hcos0 : Real.cos (Real.pi * z.re) = 0 := by
      rcases (abs_eq hpos).mp hre with h | h
      · rw [h, show Real.pi * ((N : ℝ) + 1 / 2) = Real.pi / 2 + (N : ℝ) * Real.pi by ring,
          Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
      · rw [h, show Real.pi * -((N : ℝ) + 1 / 2) = -(Real.pi / 2 + (N : ℝ) * Real.pi) by ring,
          Real.cos_neg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
    have hsin1 : Real.sin (Real.pi * z.re) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (Real.pi * z.re)
      rw [hcos0] at this
      linarith
    rw [hcos0, hsin1]
    have hsh : 0 ≤ Real.sinh (Real.pi * z.im) ^ 2 := sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  · have him : |z.im| = (N : ℝ) + 1 / 2 := hmax.symm.trans hz
    have hy : 1 ≤ Real.pi * |z.im| := by
      rw [him]
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    have hsh1 : 1 ≤ |Real.sinh (Real.pi * z.im)| := by
      have habs_sh : |Real.sinh (Real.pi * z.im)| = Real.sinh (Real.pi * |z.im|) := by
        rcases le_total 0 z.im with h | h
        · rw [abs_of_nonneg h,
            abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg Real.pi_pos.le h))]
        · have hneg : Real.sinh (Real.pi * z.im) = -Real.sinh (Real.pi * (-z.im)) := by
            rw [mul_neg, Real.sinh_neg, neg_neg]
          rw [abs_of_nonpos h, hneg, abs_neg,
            abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by nlinarith [Real.pi_pos]))]
      rw [habs_sh]
      exact hy.trans (Real.self_le_sinh_iff.mpr (by linarith))
    have hsh_sq : 1 ≤ Real.sinh (Real.pi * z.im) ^ 2 := by
      nlinarith [sq_abs (Real.sinh (Real.pi * z.im)), abs_nonneg (Real.sinh (Real.pi * z.im))]
    have hcos_le : Real.cos (Real.pi * z.re) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hsin_nn : 0 ≤ Real.sin (Real.pi * z.re) ^ 2 := sq_nonneg _
    exact ⟨by linarith, by linarith⟩

/-- Uniform $N$-independent cotangent bound on $\partial\mathcal{Q}_N$: for every $N \in \mathbb{N}$
and $z \in \mathrm{frontier}(\mathcal{Q}_N)$, one has $\|\cot(\pi z)\| \le 2$. -/
theorem norm_cot_pi_mul_le_two_of_mem_frontier_halfIntSquare {N : ℕ} {z : ℂ}
    (hz : z ∈ frontier (halfIntSquare N)) :
    ‖Complex.cot ((Real.pi : ℂ) * z)‖ ≤ 2 := by
  obtain ⟨hsin1, hcos4⟩ := normSq_sin_and_cos_bounds_of_mem_frontier_halfIntSquare hz
  rw [Complex.normSq_eq_norm_sq] at hsin1
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hcos4
  have hsin_pos : 0 < ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
    nlinarith [norm_nonneg (Complex.sin ((Real.pi : ℂ) * z))]
  rw [Complex.cot_eq_cos_div_sin, norm_div, div_le_iff₀ hsin_pos]
  nlinarith [norm_nonneg (Complex.cos ((Real.pi : ℂ) * z))]

/-- Uniform $N$-independent cosecant bound on $\partial\mathcal{Q}_N$: for every $N \in \mathbb{N}$
and $z \in \mathrm{frontier}(\mathcal{Q}_N)$, one has $\|\sin(\pi z)^{-1}\| \le 2$. -/
theorem norm_inv_sin_pi_mul_le_two_of_mem_frontier_halfIntSquare {N : ℕ} {z : ℂ}
    (hz : z ∈ frontier (halfIntSquare N)) :
    ‖(Complex.sin ((Real.pi : ℂ) * z))⁻¹‖ ≤ 2 := by
  obtain ⟨hsin1, -⟩ := normSq_sin_and_cos_bounds_of_mem_frontier_halfIntSquare hz
  rw [Complex.normSq_eq_norm_sq] at hsin1
  have hsin_ge : 1 ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
    nlinarith [norm_nonneg (Complex.sin ((Real.pi : ℂ) * z))]
  rw [norm_inv]
  calc ‖Complex.sin ((Real.pi : ℂ) * z)‖⁻¹ ≤ 1⁻¹ := inv_anti₀ zero_lt_one hsin_ge
    _ ≤ 2 := by norm_num

/-! ### General bilateral and alternating contour residue summation -/

private lemma norm_integral_halfIntSquareBoundary_le {N : ℕ} {g : ℂ → ℂ} {B : ℝ}
    (hg_cont : ContinuousOn g (frontier (halfIntSquare N)))
    (hg_le : ∀ z ∈ frontier (halfIntSquare N), ‖g z‖ ≤ B) :
    ‖∫ t in (0 : ℝ)..4, deriv (halfIntSquareBoundary N) t • g (halfIntSquareBoundary N t)‖ ≤
      8 * ((N : ℝ) + 1 / 2) * B := by
  rw [halfIntSquareBoundary, halfIntSquare] at *
  rw [Complex.integral_rectBoundary hg_cont, halfIntSquareLower_re, halfIntSquareUpper_re,
    halfIntSquareLower_im, halfIntSquareUpper_im]
  set R : ℝ := (N : ℝ) + 1 / 2
  have hR : 0 ≤ R := by positivity
  have hleR : -R ≤ R := by linarith
  have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, abs_of_nonneg (by linarith), two_mul]
  have hhor (y : ℝ) (hy : |y| = R) : ‖∫ x : ℝ in -R..R, g (x + y * I)‖ ≤ B * |R - -R| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ hg_le _ ?_
    rw [uIoc_of_le hleR] at hx
    rw [← halfIntSquare, mem_frontier_halfIntSquare_iff]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, hy, max_eq_right (abs_le.mpr ⟨hx.1.le, hx.2⟩)]
    rfl
  have hver (x : ℝ) (hx : |x| = R) : ‖∫ y : ℝ in -R..R, g (x + y * I)‖ ≤ B * |R - -R| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ hg_le _ ?_
    rw [uIoc_of_le hleR] at hy
    rw [← halfIntSquare, mem_frontier_halfIntSquare_iff]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, hx, max_eq_left (abs_le.mpr ⟨hy.1.le, hy.2⟩)]
    rfl
  have hb1 := hhor (-R) (by rw [abs_neg, abs_of_nonneg hR])
  have hb2 := hhor R (abs_of_nonneg hR)
  have hb3 := hver R (abs_of_nonneg hR)
  have hb4 := hver (-R) (by rw [abs_neg, abs_of_nonneg hR])
  calc
    ‖(∫ x : ℝ in -R..R, g (x + (-R : ℝ) * I)) - (∫ x : ℝ in -R..R, g (x + (R : ℝ) * I)) +
        I • (∫ y : ℝ in -R..R, g ((R : ℝ) + y * I)) -
        I • (∫ y : ℝ in -R..R, g ((-R : ℝ) + y * I))‖
      ≤ ‖∫ x : ℝ in -R..R, g (x + (-R : ℝ) * I)‖ + ‖∫ x : ℝ in -R..R, g (x + (R : ℝ) * I)‖ +
          ‖I • ∫ y : ℝ in -R..R, g ((R : ℝ) + y * I)‖ +
          ‖I • ∫ y : ℝ in -R..R, g ((-R : ℝ) + y * I)‖ := by
        grw [norm_sub_le, norm_add_le, norm_sub_le]
    _ ≤ B * |R - -R| + B * |R - -R| + B * |R - -R| + B * |R - -R| := by
        simp only [norm_smul, norm_I, one_mul]; linarith
    _ = 8 * R * B := by rw [hlen]; ring

private lemma integral_halfIntSquareBoundary_eq_sum_residue_add_sum
    {K : ℂ → ℂ} {ε : ℤ → ℂ}
    (hK_diff : DifferentiableOn ℂ K {z : ℂ | ∀ n : ℤ, z ≠ (n : ℂ)})
    (hK_res : ∀ (n : ℤ) {g : ℂ → ℂ}, AnalyticAt ℂ g (n : ℂ) →
      residue (fun z ↦ K z * g z) (n : ℂ) = ε n * g (n : ℂ))
    {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : DifferentiableOn ℂ f ((↑S : Set ℂ)ᶜ))
    {N : ℕ}
    (hS_in : ∀ s ∈ S, s ∈ Ioo (halfIntSquareLower N).re (halfIntSquareUpper N).re ×ℂ
      Ioo (halfIntSquareLower N).im (halfIntSquareUpper N).im) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
      (∫ t in (0 : ℝ)..4,
        deriv (halfIntSquareBoundary N) t • (K (halfIntSquareBoundary N t) *
          f (halfIntSquareBoundary N t))) =
      (∑ s ∈ S, residue (fun z ↦ K z * f z) s) +
        ∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ (n : ℂ) ∉ S),
          ε n * f (n : ℂ) := by
  classical
  have hf_ana : ∀ z : ℂ, z ∉ S → AnalyticAt ℂ f z := fun z hz ↦
    hf.analyticAt (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)
  set U : Set ℂ := Ioo (-((N : ℝ) + 3 / 4)) ((N : ℝ) + 3 / 4) ×ℂ
    Ioo (-((N : ℝ) + 3 / 4)) ((N : ℝ) + 3 / 4)
  have hQ_sub : halfIntSquare N ⊆ U := fun z hz ↦ by
    rcases mem_halfIntSquare_iff.mp hz with ⟨hr, hi⟩
    rcases abs_le.mp hr with ⟨r1, r2⟩
    rcases abs_le.mp hi with ⟨i1, i2⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set ZN : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ (n : ℂ) ∉ S)
  set T : Finset ℂ := S ∪ ZN.image Int.cast with hT_def
  have hdisj : Disjoint S (ZN.image Int.cast) := by
    rw [Finset.disjoint_right]
    rintro z hz
    rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
    exact (Finset.mem_filter.mp hn).2
  have hU_int : ∀ z ∈ U, ∀ n : ℤ, z = (n : ℂ) → n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    rintro z ⟨⟨r1, r2⟩, -⟩ n rfl
    simp only [intCast_re] at r1 r2
    have j1 : -(N : ℤ) - 1 < n := by
      exact_mod_cast (show (-(N : ℤ) : ℝ) - 1 < n by push_cast; linarith)
    have j2 : n < (N : ℤ) + 1 := by
      exact_mod_cast (show (n : ℝ) < (N : ℤ) + 1 by push_cast; linarith)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hKf_diff : DifferentiableOn ℂ (fun z ↦ K z * f z) (U \ (↑T : Set ℂ)) := by
    refine DifferentiableOn.mul (hK_diff.mono ?_) (hf.mono ?_)
    · rintro z ⟨hzU, hzT⟩ n rfl
      apply hzT
      rw [Finset.mem_coe, hT_def, Finset.mem_union]
      by_cases hnS : (n : ℂ) ∈ S
      · exact Or.inl hnS
      · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hU_int _ hzU n rfl, hnS⟩))
    · rintro z ⟨-, hzT⟩ hzS
      exact hzT (Finset.mem_coe.mpr (Finset.mem_union_left _ hzS))
  have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, halfIntSquareBoundary N t ∉ (↑T : Set ℂ) := by
    intro t _ htT
    have hfr : halfIntSquareBoundary N t ∈ frontier (halfIntSquare N) :=
      Complex.rectBoundary_mem_frontier t
    rcases Finset.mem_union.mp (Finset.mem_coe.mp htT) with hs | hn
    · have hint : halfIntSquareBoundary N t ∈ interior (halfIntSquare N) := by
        rw [halfIntSquare, Complex.interior_rectangle (by simp; linarith) (by simp; linarith)]
        exact hS_in _ hs
      exact disjoint_left.mp disjoint_interior_frontier hint hfr
    · rcases Finset.mem_image.mp hn with ⟨n, -, hn_eq⟩
      exact notMem_intCast_of_mem_frontier_halfIntSquare hfr n hn_eq.symm
  have hcrt := classicalResidueTheorem_nullHomologous (γ := halfIntSquareBoundary N)
    (isOpen_Ioo.reProdIm isOpen_Ioo) hKf_diff
    (Complex.isPiecewiseC1On_rectBoundary _ _).absolutelyContinuousOnInterval
    (fun t _ ↦ hQ_sub (Complex.rectBoundary_mem_rectangle t))
    (by simp) hoff (isNullHomologous_rectBoundary hQ_sub)
  rw [hcrt, smul_eq_mul, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero, Finset.sum_union hdisj]
  congr 1
  · exact Finset.sum_congr rfl fun s hs ↦ by
      rw [halfIntSquareBoundary, windingNumber_rectBoundary_eq_one (hS_in s hs), one_smul]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ Int.cast_injective hab)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hnIcc, hnS⟩ := Finset.mem_filter.mp hn
    have hin := Complex.mem_Ioo_reProdIm_of_mem_rectangle (by simp; linarith) (by simp; linarith)
      (intCast_mem_halfIntSquare_iff.mpr hnIcc)
      (fun hfr ↦ notMem_intCast_of_mem_frontier_halfIntSquare hfr n rfl)
    rw [halfIntSquareBoundary, windingNumber_rectBoundary_eq_one hin, one_smul,
      hK_res n (hf_ana (n : ℂ) hnS)]

private theorem tendsto_sum_Icc_sdiff_eq_neg_sum_residue_of_kernel
    {K : ℂ → ℂ} {ε : ℤ → ℂ}
    (hK_diff : DifferentiableOn ℂ K {z : ℂ | ∀ n : ℤ, z ≠ (n : ℂ)})
    (hK_res : ∀ (n : ℤ) {g : ℂ → ℂ}, AnalyticAt ℂ g (n : ℂ) →
      residue (fun z ↦ K z * g z) (n : ℂ) = ε n * g (n : ℂ))
    {M : ℝ} (hM : 0 ≤ M)
    (hK_bound : ∀ {N : ℕ} {z : ℂ}, z ∈ frontier (halfIntSquare N) → ‖K z‖ ≤ M)
    {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : DifferentiableOn ℂ f ((↑S : Set ℂ)ᶜ))
    (hdecay : Tendsto (fun z : ℂ ↦ z * f z) (Bornology.cobounded ℂ) (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ (n : ℂ) ∉ S),
        ε n * f (n : ℂ))
      atTop (𝓝 (-∑ s ∈ S, residue (fun z ↦ K z * f z) s)) := by
  classical
  set B₀ : ℝ := ∑ s ∈ S, ‖s‖
  set N₀ : ℕ := Nat.ceil B₀
  have hS_in : ∀ {N : ℕ}, N₀ ≤ N → ∀ s ∈ S,
      s ∈ Ioo (halfIntSquareLower N).re (halfIntSquareUpper N).re ×ℂ
        Ioo (halfIntSquareLower N).im (halfIntSquareUpper N).im := by
    intro N hN s hs
    have hs_le : ‖s‖ ≤ (N : ℝ) :=
      (Finset.single_le_sum (fun x _ ↦ norm_nonneg x) hs).trans
        ((Nat.le_ceil B₀).trans (Nat.cast_le.mpr hN))
    simp only [mem_reProdIm, mem_Ioo, halfIntSquareLower_re, halfIntSquareUpper_re,
      halfIntSquareLower_im, halfIntSquareUpper_im, ← abs_lt]
    exact ⟨by linarith [abs_re_le_norm s], by linarith [abs_im_le_norm s]⟩
  have hint_zero : Tendsto (fun N : ℕ ↦
      ∫ t in (0 : ℝ)..4,
        deriv (halfIntSquareBoundary N) t • (K (halfIntSquareBoundary N t) *
          f (halfIntSquareBoundary N t))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set η : ℝ := δ / (16 * (M + 1))
    have hη : 0 < η := div_pos hδ (by positivity)
    have hcob : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, ‖z * f z‖ < η := by
      simpa [dist_zero_right] using Metric.tendsto_nhds.mp hdecay η hη
    rw [Filter.hasBasis_cobounded_norm.eventually_iff] at hcob
    obtain ⟨R₀, -, hR₀⟩ := hcob
    set N₁ : ℕ := max N₀ (Nat.ceil R₀)
    refine ⟨N₁, fun N hN ↦ ?_⟩
    rw [dist_zero_right]
    have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
    have hNR₀ : R₀ ≤ (N : ℝ) + 1 / 2 := by
      have h1 : R₀ ≤ (Nat.ceil R₀ : ℝ) := Nat.le_ceil R₀
      have h2 : (Nat.ceil R₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hN)
      linarith
    have hcont : ContinuousOn (fun z ↦ K z * f z) (frontier (halfIntSquare N)) := by
      refine ContinuousOn.mul (hK_diff.continuousOn.mono ?_) (hf.continuousOn.mono ?_)
      · intro z hz n
        exact notMem_intCast_of_mem_frontier_halfIntSquare hz n
      · intro z hz hzS
        have hin := hS_in hN₀ z hzS
        have hint : z ∈ interior (halfIntSquare N) := by
          rwa [halfIntSquare, Complex.interior_rectangle (by simp; linarith) (by simp; linarith)]
        exact disjoint_left.mp disjoint_interior_frontier hint hz
    have hbound : ∀ z ∈ frontier (halfIntSquare N),
        ‖K z * f z‖ ≤ M * η / ((N : ℝ) + 1 / 2) := by
      intro z hz
      have hznorm : (N : ℝ) + 1 / 2 ≤ ‖z‖ := le_norm_of_mem_frontier_halfIntSquare hz
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hznorm
      have hzf : ‖z * f z‖ ≤ η := (hR₀ (hNR₀.trans hznorm)).le
      have hf_le : ‖f z‖ ≤ η / ((N : ℝ) + 1 / 2) := by
        calc ‖f z‖ = ‖z * f z‖ / ‖z‖ := by rw [norm_mul, mul_div_cancel_left₀ _ hz_pos.ne']
          _ ≤ η / ‖z‖ := div_le_div_of_nonneg_right hzf hz_pos.le
          _ ≤ η / ((N : ℝ) + 1 / 2) :=
            div_le_div_of_nonneg_left hη.le (by positivity) hznorm
      rw [norm_mul, mul_div_assoc]
      exact mul_le_mul (hK_bound hz) hf_le (norm_nonneg _) hM
    have hint_le := norm_integral_halfIntSquareBoundary_le hcont hbound
    have hRpos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
    have hsimp : 8 * ((N : ℝ) + 1 / 2) * (M * η / ((N : ℝ) + 1 / 2)) = 8 * M * η := by
      field_simp [hRpos.ne']
    rw [hsimp] at hint_le
    have hlt : 8 * M * η < δ := by
      have hM1 : 0 < 16 * (M + 1) := by positivity
      calc 8 * M * η = (8 * M) * (δ / (16 * (M + 1))) := rfl
        _ = δ * ((8 * M) / (16 * (M + 1))) := by ring
        _ < δ * 1 := by
          gcongr
          rw [div_lt_one hM1]
          linarith
        _ = δ := mul_one δ
    exact hint_le.trans_lt hlt
  have hscaled : Tendsto (fun N : ℕ ↦
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        (∫ t in (0 : ℝ)..4,
          deriv (halfIntSquareBoundary N) t • (K (halfIntSquareBoundary N t) *
            f (halfIntSquareBoundary N t)))) atTop (𝓝 0) := by
    simpa using hint_zero.const_mul (2 * (Real.pi : ℂ) * I)⁻¹
  have hev : (fun N : ℕ ↦ ∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ (n : ℂ) ∉ S),
      ε n * f (n : ℂ)) =ᶠ[atTop]
      fun N : ℕ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
        (∫ t in (0 : ℝ)..4,
          deriv (halfIntSquareBoundary N) t • (K (halfIntSquareBoundary N t) *
            f (halfIntSquareBoundary N t))) -
        ∑ s ∈ S, residue (fun z ↦ K z * f z) s := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    linear_combination -(integral_halfIntSquareBoundary_eq_sum_residue_add_sum
      hK_diff hK_res hf (hS_in hN))
  refine Tendsto.congr' hev.symm ?_
  simpa using hscaled.sub_const (∑ s ∈ S, residue (fun z ↦ K z * f z) s)

private lemma differentiableOn_pi_mul_cot_pi_mul :
    DifferentiableOn ℂ (fun z : ℂ ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z))
      {z : ℂ | ∀ n : ℤ, z ≠ (n : ℂ)} := by
  have heq : (fun z : ℂ ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z)) =
      fun z : ℂ ↦ ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z)) /
        Complex.sin ((Real.pi : ℂ) * z) := by
    ext z
    rw [Complex.cot_eq_cos_div_sin]
    ring
  rw [heq]
  refine DifferentiableOn.div
    ((differentiable_const _).mul (Complex.differentiable_cos.comp
      ((differentiable_const _).mul differentiable_id))).differentiableOn
    (Complex.differentiable_sin.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn
    fun z hz ↦ sin_pi_mul_ne_zero (mem_integerComplement_iff.mpr fun ⟨n, hn⟩ ↦ hz n hn.symm)

private lemma differentiableOn_pi_div_sin_pi_mul :
    DifferentiableOn ℂ (fun z : ℂ ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z))
      {z : ℂ | ∀ n : ℤ, z ≠ (n : ℂ)} := by
  refine DifferentiableOn.div (differentiableOn_const _)
    (Complex.differentiable_sin.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn
    fun z hz ↦ sin_pi_mul_ne_zero (mem_integerComplement_iff.mpr fun ⟨n, hn⟩ ↦ hz n hn.symm)

/-- **General bilateral contour residue summation (allowing integer poles in `S`).** Let
$S \subset \mathbb{C}$ be finite and $f \colon \mathbb{C} \to \mathbb{C}$ be holomorphic off $S$,
meromorphic on $S$, and satisfy $\lim_{\|z\| \to \infty} z\,f(z) = 0$. Then the symmetric partial
sums of $f(n)$ over integers $n \in [-N, N]$ avoiding $S$ converge as $N \to \infty$ to
$-\sum_{s \in S} \mathrm{Res}_s\bigl(z \mapsto \pi \cot(\pi z)\,f(z)\bigr)$. -/
theorem tendsto_sum_Icc_sdiff_eq_neg_sum_residue_cot {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : DifferentiableOn ℂ f ((↑S : Set ℂ)ᶜ))
    (_hmero : ∀ s ∈ S, MeromorphicAt f s)
    (hdecay : Tendsto (fun z : ℂ ↦ z * f z) (Bornology.cobounded ℂ) (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ (n : ℂ) ∉ S),
        f (n : ℂ))
      atTop (𝓝 (-∑ s ∈ S, residue
        (fun z ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) * f z) s)) := by
  have h := tendsto_sum_Icc_sdiff_eq_neg_sum_residue_of_kernel
    (K := fun z ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z))
    (ε := fun _ ↦ 1)
    differentiableOn_pi_mul_cot_pi_mul
    (fun n _ hg ↦ by rw [one_mul]; exact residue_pi_mul_cot_pi_mul_mul_intCast n hg)
    (M := 2 * Real.pi) (by positivity)
    (fun hz ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (norm_cot_pi_mul_le_two_of_mem_frontier_halfIntSquare hz) Real.pi_pos.le)
    hf hdecay
  simpa only [one_mul] using h

/-- **General alternating contour residue summation (allowing integer poles in `S`).** Let
$S \subset \mathbb{C}$ be finite and $f \colon \mathbb{C} \to \mathbb{C}$ be holomorphic off $S$,
meromorphic on $S$, and satisfy $\lim_{\|z\| \to \infty} z\,f(z) = 0$. Then the symmetric partial
sums of $(-1)^n f(n)$ over integers $n \in [-N, N]$ avoiding $S$ converge as $N \to \infty$ to
$-\sum_{s \in S} \mathrm{Res}_s\bigl(z \mapsto \frac{\pi}{\sin(\pi z)}\,f(z)\bigr)$. -/
theorem tendsto_sum_Icc_neg_one_zpow_sdiff_eq_neg_sum_residue_csc {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : DifferentiableOn ℂ f ((↑S : Set ℂ)ᶜ))
    (_hmero : ∀ s ∈ S, MeromorphicAt f s)
    (hdecay : Tendsto (fun z : ℂ ↦ z * f z) (Bornology.cobounded ℂ) (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ (n : ℂ) ∉ S),
        (-1 : ℂ) ^ n * f (n : ℂ))
      atTop (𝓝 (-∑ s ∈ S, residue
        (fun z ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) * f z) s)) :=
  tendsto_sum_Icc_sdiff_eq_neg_sum_residue_of_kernel
    (K := fun z ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z))
    (ε := fun n ↦ (-1 : ℂ) ^ n)
    differentiableOn_pi_div_sin_pi_mul
    (fun n _ hg ↦ residue_pi_div_sin_pi_mul_mul_intCast n hg)
    (M := 2 * Real.pi) (by positivity)
    (fun hz ↦ by
      rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        mul_comm]
      exact mul_le_mul_of_nonneg_right
        (norm_inv_sin_pi_mul_le_two_of_mem_frontier_halfIntSquare hz) Real.pi_pos.le)
    hf hdecay

/-! ### Pole-free on `ℤ` and unconditional summability forms -/

/-- When $S \cap \mathbb{Z} = \emptyset$, the symmetric partial sums $\sum_{n = -N}^N f(n)$
converge to $-\sum_{s \in S} \mathrm{Res}_s\bigl(z \mapsto \pi \cot(\pi z)\,f(z)\bigr)$. -/
theorem tendsto_sum_Icc_eq_neg_sum_residue_cot {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : DifferentiableOn ℂ f ((↑S : Set ℂ)ᶜ))
    (hmero : ∀ s ∈ S, MeromorphicAt f s)
    (hS_int : ∀ n : ℤ, (n : ℂ) ∉ S)
    (hdecay : Tendsto (fun z : ℂ ↦ z * f z) (Bornology.cobounded ℂ) (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (n : ℂ))
      atTop (𝓝 (-∑ s ∈ S, residue
        (fun z ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) * f z) s)) := by
  have h := tendsto_sum_Icc_sdiff_eq_neg_sum_residue_cot hf hmero hdecay
  have hfilt : ∀ N : ℕ,
      (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ (n : ℂ) ∉ S) =
        Finset.Icc (-(N : ℤ)) (N : ℤ) :=
    fun N ↦ Finset.filter_true_of_mem fun n _ ↦ hS_int n
  simpa only [hfilt] using h

/-- When $S \cap \mathbb{Z} = \emptyset$, the symmetric alternating partial sums
$\sum_{n = -N}^N (-1)^n f(n)$ converge to
$-\sum_{s \in S} \mathrm{Res}_s\bigl(z \mapsto \frac{\pi}{\sin(\pi z)}\,f(z)\bigr)$. -/
theorem tendsto_sum_Icc_neg_one_zpow_eq_neg_sum_residue_csc {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : DifferentiableOn ℂ f ((↑S : Set ℂ)ᶜ))
    (hmero : ∀ s ∈ S, MeromorphicAt f s)
    (hS_int : ∀ n : ℤ, (n : ℂ) ∉ S)
    (hdecay : Tendsto (fun z : ℂ ↦ z * f z) (Bornology.cobounded ℂ) (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℂ) ^ n * f (n : ℂ))
      atTop (𝓝 (-∑ s ∈ S, residue
        (fun z ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) * f z) s)) := by
  have h := tendsto_sum_Icc_neg_one_zpow_sdiff_eq_neg_sum_residue_csc hf hmero hdecay
  have hfilt : ∀ N : ℕ,
      (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ (n : ℂ) ∉ S) =
        Finset.Icc (-(N : ℤ)) (N : ℤ) :=
    fun N ↦ Finset.filter_true_of_mem fun n _ ↦ hS_int n
  simpa only [hfilt] using h

/-- If $\|z^2 f(z)\|$ stays bounded along the cobounded filter on $\mathbb{C}$, then $n \mapsto
f(n)$ is absolutely summable over $\mathbb{Z}$. -/
theorem summable_int_of_norm_sq_mul_le {f : ℂ → ℂ}
    (h : ∃ M : ℝ, ∀ᶠ z : ℂ in Bornology.cobounded ℂ, ‖z ^ 2 * f z‖ ≤ M) :
    Summable fun n : ℤ ↦ f (n : ℂ) := by
  obtain ⟨M, hM⟩ := h
  rw [Filter.hasBasis_cobounded_norm.eventually_iff] at hM
  obtain ⟨R, -, hR⟩ := hM
  set M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  set K : ℕ := max 1 (Nat.ceil R)
  have hbound : ∀ n : ℤ, (K : ℝ) ≤ |(n : ℝ)| → ‖f (n : ℂ)‖ ≤ M' * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_max_left 1 (Nat.ceil R)
    have hn_pos : 0 < |(n : ℝ)| := lt_of_lt_of_le zero_lt_one (hK1.trans hn)
    have hn_sq : 0 < (n : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_pos hn_pos 2
    have hR_le : R ≤ ‖(n : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact (Nat.le_ceil R).trans ((Nat.cast_le.mpr (le_max_right 1 _)).trans hn)
    have h1 := hR hR_le
    rw [norm_mul, norm_pow, Complex.norm_intCast, sq_abs] at h1
    have h2 : (n : ℝ) ^ 2 * ‖f (n : ℂ)‖ ≤ M' := h1.trans (le_max_left M 0)
    calc ‖f (n : ℂ)‖ = ((n : ℝ) ^ 2 * ‖f (n : ℂ)‖) / (n : ℝ) ^ 2 := by
          rw [mul_div_cancel_left₀ _ hn_sq.ne']
      _ ≤ M' / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right h2 hn_sq.le
      _ = M' * (1 / (n : ℝ) ^ 2) := by ring
  have hp : Summable (fun n : ℤ ↦ M' * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left M'
  refine Summable.of_norm ?_
  have hsub : Summable (fun n : ℤ ↦ if (K : ℝ) ≤ |(n : ℝ)| then ‖f (n : ℂ)‖ else 0) :=
    Summable.of_nonneg_of_le
      (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs with hle; exacts [hbound n hle, by positivity])
      hp
  have hfin : Summable (fun n : ℤ ↦ if (K : ℝ) ≤ |(n : ℝ)| then (0 : ℝ) else ‖f (n : ℂ)‖) := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ)) (K : ℤ)) fun n hn ↦ ?_
    have hge : (K : ℝ) ≤ |(n : ℝ)| := by
      by_contra hlt
      push Not at hlt
      rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_lt, abs_lt] at hlt
      exact hn (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simp [hge]
  exact (hsub.add hfin).congr fun n ↦ by split_ifs <;> simp

/-- If $\|z^2 f(z)\|$ stays bounded along the cobounded filter on $\mathbb{C}$, then the
alternating bilateral sequence $n \mapsto (-1)^n f(n)$ is summable over $\mathbb{Z}$. -/
theorem summable_int_neg_one_zpow_mul_of_norm_sq_mul_le {f : ℂ → ℂ}
    (h : ∃ M : ℝ, ∀ᶠ z : ℂ in Bornology.cobounded ℂ, ‖z ^ 2 * f z‖ ≤ M) :
    Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * f (n : ℂ) := by
  refine Summable.of_norm ?_
  refine (summable_int_of_norm_sq_mul_le h).norm.congr fun n ↦ ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

/-- **Unconditional bilateral series residue formula.** If $f$ is holomorphic off a finite set
$S \subset \mathbb{C} \setminus \mathbb{Z}$, meromorphic on $S$, satisfies
$\lim_{\|z\| \to \infty} z\,f(z) = 0$, and $n \mapsto f(n)$ is summable on $\mathbb{Z}$, then
$\sum_{n \in \mathbb{Z}} f(n) = -\sum_{s \in S} \mathrm{Res}_s(\pi \cot(\pi z)\,f(z))$. -/
theorem tsum_int_eq_neg_sum_residue_cot {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : DifferentiableOn ℂ f ((↑S : Set ℂ)ᶜ))
    (hmero : ∀ s ∈ S, MeromorphicAt f s)
    (hS_int : ∀ n : ℤ, (n : ℂ) ∉ S)
    (hdecay : Tendsto (fun z : ℂ ↦ z * f z) (Bornology.cobounded ℂ) (𝓝 0))
    (hsum : Summable fun n : ℤ ↦ f (n : ℂ)) :
    ∑' n : ℤ, f (n : ℂ) =
      -∑ s ∈ S, residue (fun z ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) * f z) s :=
  tendsto_nhds_unique
    (SummationFilter.hasSum_symmetricIcc_iff.mp
      (hsum.hasSum.mono_left (SummationFilter.symmetricIcc ℤ).le_atTop))
    (tendsto_sum_Icc_eq_neg_sum_residue_cot hf hmero hS_int hdecay)

/-- **Unconditional alternating bilateral series residue formula.** If $f$ is holomorphic off a
finite set $S \subset \mathbb{C} \setminus \mathbb{Z}$, meromorphic on $S$, satisfies
$\lim_{\|z\| \to \infty} z\,f(z) = 0$, and $n \mapsto (-1)^n f(n)$ is summable on $\mathbb{Z}$,
then $\sum_{n \in \mathbb{Z}} (-1)^n f(n) =
-\sum_{s \in S} \mathrm{Res}_s\bigl(\frac{\pi}{\sin(\pi z)}\,f(z)\bigr)$. -/
theorem tsum_int_neg_one_zpow_eq_neg_sum_residue_csc {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : DifferentiableOn ℂ f ((↑S : Set ℂ)ᶜ))
    (hmero : ∀ s ∈ S, MeromorphicAt f s)
    (hS_int : ∀ n : ℤ, (n : ℂ) ∉ S)
    (hdecay : Tendsto (fun z : ℂ ↦ z * f z) (Bornology.cobounded ℂ) (𝓝 0))
    (hsum : Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * f (n : ℂ)) :
    ∑' n : ℤ, (-1 : ℂ) ^ n * f (n : ℂ) =
      -∑ s ∈ S, residue (fun z ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) * f z) s :=
  tendsto_nhds_unique
    (SummationFilter.hasSum_symmetricIcc_iff.mp
      (hsum.hasSum.mono_left (SummationFilter.symmetricIcc ℤ).le_atTop))
    (tendsto_sum_Icc_neg_one_zpow_eq_neg_sum_residue_csc hf hmero hS_int hdecay)

end TauCeti.Contour
