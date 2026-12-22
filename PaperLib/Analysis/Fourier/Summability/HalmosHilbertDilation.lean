module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Skew-Symmetric Discrete Hilbert Matrix and Halmos Orthogonal Dilation

This module establishes two classical matrix-analytic ingredients used in the construction of
oscillatory orthonormal systems:

1. **Skew-symmetric discrete Hilbert matrix and Hilbert's inequality**: defines the $N \times N$
   skew-symmetric discrete Hilbert matrix $H_{j, l} = (j - l)^{-1}$ ($j \ne l$) and proves
   Hilbert's $\ell^2$ bilinear and operator norm bounds
   $|\sum_{j, l} H_{j, l} x_j y_l| \le \pi \|x\|_2 \|y\|_2$ and $\|H x\|_2^2 \le \pi^2 \|x\|_2^2$
   via Schur's integral representation
   $\int_0^{2\pi} (\pi - \theta) \sin(m\theta)\,d\theta = 2\pi / m$.
2. **Halmos orthogonal dilation of skew-symmetric contractions**: constructs a $(2m) \times (2m)$
   orthogonal matrix whose top-left $m \times m$ block equals a given real skew-symmetric matrix
   $K$ with $\|K\|_{\mathrm{op}} \le 1/2$, via Banach contraction on self-adjoint operators
   commuting with $K$.

## Main declarations

* `MeasureTheory.hilbertSkewMatrix`, `MeasureTheory.hilbertSkewMatrix_apply`,
  `MeasureTheory.hilbertSkewMatrix_transpose`, `MeasureTheory.abs_sum_hilbertSkewMatrix_le`,
  `MeasureTheory.sum_hilbertSkewMatrix_mulVec_sq_le`:
  the skew-symmetric discrete Hilbert matrix and Hilbert's $\ell^2$ operator bound.
* `MeasureTheory.exists_halmosOrthogonal_of_skew_contraction`:
  existence of an orthogonal $(2m) \times (2m)$ matrix dilating a skew-symmetric contraction.

## References

* L-E. Persson, V. Tsagareishvili, G. Tutberidze, *Properties of sequence of linear functionals
  on $BV$ with applications*, arXiv:2308.04403 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Skew-Symmetric Discrete Hilbert Matrix and Hilbert's Inequality -/

/-- The `N × N` skew-symmetric discrete Hilbert matrix with entries `1 / (j - l)` off the
diagonal and `0` on the diagonal. -/
def hilbertSkewMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j l ↦ if j = l then 0 else 1 / ((j : ℝ) - (l : ℝ))

/-- Entrywise evaluation of `hilbertSkewMatrix N`. -/
@[simp] theorem hilbertSkewMatrix_apply (N : ℕ) (j l : Fin N) :
    hilbertSkewMatrix N j l = if j = l then 0 else 1 / ((j : ℝ) - (l : ℝ)) := by
  simp [hilbertSkewMatrix]

/-- The discrete Hilbert matrix `hilbertSkewMatrix N` is skew-symmetric. -/
theorem hilbertSkewMatrix_transpose (N : ℕ) :
    (hilbertSkewMatrix N)ᵀ = -hilbertSkewMatrix N := by
  ext j l
  simp only [Matrix.transpose_apply, Matrix.neg_apply, hilbertSkewMatrix, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · have : ((l : ℝ) - (j : ℝ)) = -((j : ℝ) - (l : ℝ)) := by ring
    rw [this, div_neg]

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [h1, intervalIntegral.integral_add (f := f i) (g := fun x ↦ ∑ j ∈ s, f j x)
      (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_cos_mul_zero_two_pi (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) =
      if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ Real.sin ((m : ℝ) * t) / (m : ℝ)) (Real.cos ((m : ℝ) * θ)) θ := by
      intro θ _
      have harg : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
      exact (((Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ harg).div_const (m : ℝ)).congr_deriv
        (mul_div_cancel_right₀ _ hm')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
      have : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [this, Real.sin_int_mul_pi]
    simp [hsin]

private lemma integral_pi_sub_mul_sin_zero_two_pi (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) * Real.sin ((m : ℝ) * θ) =
      if m = 0 then 0 else 2 * Real.pi / (m : ℝ) := by
  split_ifs with hm
  · subst hm; simp
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    let F : ℝ → ℝ := fun t ↦
      -((Real.pi - t) * Real.cos ((m : ℝ) * t) / (m : ℝ)) -
        Real.sin ((m : ℝ) * t) / ((m : ℝ) ^ 2)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F ((Real.pi - θ) * Real.sin ((m : ℝ) * θ)) θ := by
      intro θ _
      have harg : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
      have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi - t) (-1) θ := by
        simpa using (hasDerivAt_id θ).const_sub Real.pi
      have h1 := ((hlin.mul ((Real.hasDerivAt_cos ((m : ℝ) * θ)).comp θ harg)).div_const
        (m : ℝ)).neg
      have h2 := ((Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ harg).div_const ((m : ℝ) ^ 2)
      refine (h1.sub h2).congr_deriv ?_
      dsimp [Function.comp_def]; field_simp [hm']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub continuous_id).mul
        (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
    have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
      have : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [this, Real.sin_int_mul_pi]
    have hcos : Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 := by
      have : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [this, Real.cos_int_mul_pi, zpow_mul]; norm_num
    dsimp [F]; rw [hsin, hcos]
    simp only [mul_zero, Real.sin_zero, zero_div, sub_zero, Real.cos_zero, mul_one]; ring

private lemma integral_trig_energy_zero_two_pi (N : ℕ) (x : Fin N → ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((∑ j, x j * Real.sin ((j : ℝ) * θ)) ^ 2 + (∑ j, x j * Real.cos ((j : ℝ) * θ)) ^ 2) =
      2 * Real.pi * ∑ j, x j ^ 2 := by
  have hpoint : ∀ θ : ℝ,
      (∑ j, x j * Real.sin ((j : ℝ) * θ)) ^ 2 + (∑ j, x j * Real.cos ((j : ℝ) * θ)) ^ 2 =
      ∑ j, ∑ l, x j * x l * Real.cos ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * θ) := by
    intro θ; rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have : (((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * θ = (j : ℝ) * θ - (l : ℝ) * θ := by push_cast; ring
    rw [this, Real.cos_sub]; ring
  have hint : ∀ j l : Fin N, IntervalIntegrable
      (fun θ ↦ x j * x l * Real.cos ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * θ)) volume 0 (2 * Real.pi) :=
    fun j l ↦ ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul
      _).intervalIntegrable _ _
  simp_rw [hpoint]
  rw [intervalIntegral_sum Finset.univ
    (f := fun j θ ↦ ∑ l, x j * x l * Real.cos ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * θ))
    fun j _ ↦ intervalIntegrable_finset_sum Finset.univ fun l _ ↦ hint j l]
  trans ∑ j : Fin N, 2 * Real.pi * x j ^ 2
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral_sum Finset.univ
      (f := fun l θ ↦ x j * x l * Real.cos ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * θ))
      fun l _ ↦ hint j l]
    simp_rw [intervalIntegral.integral_const_mul, integral_cos_mul_zero_two_pi]
    rw [Finset.sum_eq_single j]
    · simp [sq]; ring
    · intro l _ hlj
      simp [sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr (Fin.val_ne_of_ne hlj.symm))]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [← Finset.mul_sum]

private lemma abs_intervalIntegral_mul_le_sqrt {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b) :
    |∫ x in a..b, f x * g x| ≤
      Real.sqrt (∫ x in a..b, f x ^ 2) * Real.sqrt (∫ x in a..b, g x ^ 2) := by
  have hA0 : 0 ≤ ∫ x in a..b, f x ^ 2 := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
  have hB0 : 0 ≤ ∫ x in a..b, g x ^ 2 := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hA0, Real.sqrt_le_sqrt_iff (mul_nonneg hA0 hB0)]
  have hquad : ∀ t : ℝ,
      0 ≤ (∫ x in a..b, f x ^ 2) * t ^ 2 - 2 * (∫ x in a..b, f x * g x) * t +
        (∫ x in a..b, g x ^ 2) := by
    intro t
    have h0 : 0 ≤ ∫ x in a..b, (t * f x - g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * f x - g x) ^ 2) =
        (fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2) := by ext x; ring
    rw [hexp, intervalIntegral.integral_add ((hf2.const_mul _).sub (hfg.const_mul _)) hg2,
      intervalIntegral.integral_sub (hf2.const_mul _) (hfg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0; linarith
  by_cases hA : (∫ x in a..b, f x ^ 2) = 0
  · rw [hA, zero_mul]; by_contra hB; push Not at hB
    have hne : 2 * (∫ x in a..b, f x * g x) ≠ 0 := fun hz ↦ by
      rcases mul_eq_zero.mp hz with h | h <;> [norm_num at h; simp [h] at hB]
    have hq1 := hquad (((∫ x in a..b, g x ^ 2) + 1) / (2 * (∫ x in a..b, f x * g x)))
    rw [hA, zero_mul, mul_div_cancel₀ _ hne] at hq1; linarith
  · have hA_pos : 0 < ∫ x in a..b, f x ^ 2 := lt_of_le_of_ne hA0 (Ne.symm hA)
    have hq := hquad ((∫ x in a..b, f x * g x) / (∫ x in a..b, f x ^ 2))
    have hsim : (∫ x in a..b, f x ^ 2) * ((∫ x in a..b, f x * g x) / (∫ x in a..b, f x ^ 2)) ^ 2 -
        2 * (∫ x in a..b, f x * g x) * ((∫ x in a..b, f x * g x) / (∫ x in a..b, f x ^ 2)) +
        (∫ x in a..b, g x ^ 2) =
        ((∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) - (∫ x in a..b, f x * g x) ^ 2) /
          (∫ x in a..b, f x ^ 2) := by field_simp [hA]; ring
    rw [hsim, le_div_iff₀ hA_pos, zero_mul] at hq; linarith

/-- Hilbert's bilinear inequality for the skew-symmetric discrete Hilbert matrix:
`|\sum_{j, l} H_{j, l} x_j y_l| \le \pi \|x\|_2 \|y\|_2`. -/
theorem abs_sum_hilbertSkewMatrix_le (N : ℕ) (x y : Fin N → ℝ) :
    |∑ j, ∑ l, hilbertSkewMatrix N j l * x j * y l| ≤
      Real.pi * Real.sqrt (∑ j, x j ^ 2) * Real.sqrt (∑ l, y l ^ 2) := by
  let Sx : ℝ → ℝ := fun θ ↦ ∑ j, x j * Real.sin ((j : ℝ) * θ)
  let Cx : ℝ → ℝ := fun θ ↦ ∑ j, x j * Real.cos ((j : ℝ) * θ)
  let Sy : ℝ → ℝ := fun θ ↦ ∑ l, y l * Real.sin ((l : ℝ) * θ)
  let Cy : ℝ → ℝ := fun θ ↦ ∑ l, y l * Real.cos ((l : ℝ) * θ)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hid : 2 * Real.pi * (∑ j, ∑ l, hilbertSkewMatrix N j l * x j * y l) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) * (Sx θ * Cy θ - Cx θ * Sy θ) := by
    have hpoint : ∀ θ : ℝ, (Real.pi - θ) * (Sx θ * Cy θ - Cx θ * Sy θ) =
        ∑ j, ∑ l, x j * y l * ((Real.pi - θ) * Real.sin ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * θ)) := by
      intro θ; dsimp [Sx, Cx, Sy, Cy]
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have : (((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * θ = (j : ℝ) * θ - (l : ℝ) * θ := by push_cast; ring
      rw [this, Real.sin_sub]; ring
    have hint : ∀ j l : Fin N, IntervalIntegrable
        (fun θ ↦ x j * y l * ((Real.pi - θ) * Real.sin ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * θ)))
        volume 0 (2 * Real.pi) := fun j l ↦
      (((continuous_const.sub continuous_id).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).const_mul
          _).intervalIntegrable _ _
    simp_rw [hpoint]
    rw [intervalIntegral_sum Finset.univ
      (f := fun j θ ↦ ∑ l, x j * y l *
        ((Real.pi - θ) * Real.sin ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * θ)))
      fun j _ ↦ intervalIntegrable_finset_sum Finset.univ fun l _ ↦ hint j l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral_sum Finset.univ
      (f := fun l θ ↦ x j * y l *
        ((Real.pi - θ) * Real.sin ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * θ)))
      fun l _ ↦ hint j l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pi_sub_mul_sin_zero_two_pi]
    simp only [hilbertSkewMatrix, Matrix.of_apply]
    split_ifs with hjl hsub hsub
    · simp
    · exact absurd (sub_eq_zero.mpr (congrArg (fun a : Fin N ↦ (a.val : ℤ)) hjl)) hsub
    · exact absurd (Fin.ext (Int.ofNat.inj (sub_eq_zero.mp hsub))) hjl
    · push_cast; ring
  have hcontSx : Continuous Sx := by dsimp [Sx]; fun_prop
  have hcontCx : Continuous Cx := by dsimp [Cx]; fun_prop
  have hcontSy : Continuous Sy := by dsimp [Sy]; fun_prop
  have hcontCy : Continuous Cy := by dsimp [Cy]; fun_prop
  let Fx : ℝ → ℝ := fun θ ↦ Real.sqrt (Sx θ ^ 2 + Cx θ ^ 2)
  let Fy : ℝ → ℝ := fun θ ↦ Real.sqrt (Sy θ ^ 2 + Cy θ ^ 2)
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      |(Real.pi - θ) * (Sx θ * Cy θ - Cx θ * Sy θ)| ≤ Real.pi * (Fx θ * Fy θ) := by
    intro θ hθ; rw [Set.mem_Icc] at hθ; rw [abs_mul]
    have habs_pi : |Real.pi - θ| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
    refine mul_le_mul habs_pi ?_ (abs_nonneg _) Real.pi_pos.le
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have : (Sx θ ^ 2 + Cx θ ^ 2) * (Sy θ ^ 2 + Cy θ ^ 2) -
        (Sx θ * Cy θ - Cx θ * Sy θ) ^ 2 = (Sx θ * Sy θ + Cx θ * Cy θ) ^ 2 := by ring
    nlinarith [sq_nonneg (Sx θ * Sy θ + Cx θ * Cy θ)]
  have hint_lhs :
      IntervalIntegrable (fun θ ↦ |(Real.pi - θ) * (Sx θ * Cy θ - Cx θ * Sy θ)|) volume 0
        (2 * Real.pi) :=
    (((continuous_const.sub continuous_id).mul
      ((hcontSx.mul hcontCy).sub (hcontCx.mul hcontSy))).intervalIntegrable 0 (2 * Real.pi)).abs
  have hint_rhs :
      IntervalIntegrable (fun θ ↦ Real.pi * (Fx θ * Fy θ)) volume 0 (2 * Real.pi) := by
    have hcont : Continuous (fun θ ↦ Real.pi * (Fx θ * Fy θ)) :=
      continuous_const.mul (((hcontSx.pow 2).add (hcontCx.pow 2)).sqrt.mul
        ((hcontSy.pow 2).add (hcontCy.pow 2)).sqrt)
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have hstep1 : 2 * Real.pi * |∑ j, ∑ l, hilbertSkewMatrix N j l * x j * y l| ≤
      Real.pi * ∫ θ in (0 : ℝ)..(2 * Real.pi), Fx θ * Fy θ := by
    have : 2 * Real.pi * |∑ j, ∑ l, hilbertSkewMatrix N j l * x j * y l| =
        |2 * Real.pi * ∑ j, ∑ l, hilbertSkewMatrix N j l * x j * y l| := by
      rw [abs_mul, abs_of_pos hpi]
    rw [this, hid]
    calc |∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) * (Sx θ * Cy θ - Cx θ * Sy θ)|
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |(Real.pi - θ) * (Sx θ * Cy θ - Cx θ * Sy θ)| :=
          intervalIntegral.abs_integral_le_integral_abs hpi.le
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.pi * (Fx θ * Fy θ) :=
          intervalIntegral.integral_mono_on hpi.le hint_lhs hint_rhs hpt
      _ = Real.pi * ∫ θ in (0 : ℝ)..(2 * Real.pi), Fx θ * Fy θ :=
          intervalIntegral.integral_const_mul _ _
  have hFx_sq : (fun θ ↦ Fx θ ^ 2) = (fun θ ↦ Sx θ ^ 2 + Cx θ ^ 2) := by
    ext θ; exact Real.sq_sqrt (by positivity)
  have hFy_sq : (fun θ ↦ Fy θ ^ 2) = (fun θ ↦ Sy θ ^ 2 + Cy θ ^ 2) := by
    ext θ; exact Real.sq_sqrt (by positivity)
  have hcs := abs_intervalIntegral_mul_le_sqrt hpi.le
    (by change IntervalIntegrable (fun θ ↦ Fx θ ^ 2) volume 0 (2 * Real.pi)
        rw [hFx_sq]; exact ((hcontSx.pow 2).add (hcontCx.pow 2)).intervalIntegrable _ _)
    (by change IntervalIntegrable (fun θ ↦ Fy θ ^ 2) volume 0 (2 * Real.pi)
        rw [hFy_sq]; exact ((hcontSy.pow 2).add (hcontCy.pow 2)).intervalIntegrable _ _)
    ((((hcontSx.pow 2).add (hcontCx.pow 2)).sqrt.mul
      ((hcontSy.pow 2).add (hcontCy.pow 2)).sqrt).intervalIntegrable _ _)
  change |∫ θ in (0 : ℝ)..(2 * Real.pi), Fx θ * Fy θ| ≤
    Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), Fx θ ^ 2) *
      Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), Fy θ ^ 2) at hcs
  rw [hFx_sq, hFy_sq, integral_trig_energy_zero_two_pi, integral_trig_energy_zero_two_pi] at hcs
  have hcs' : ∫ θ in (0 : ℝ)..(2 * Real.pi), Fx θ * Fy θ ≤
      2 * Real.pi * (Real.sqrt (∑ j, x j ^ 2) * Real.sqrt (∑ l, y l ^ 2)) := by
    refine (le_abs_self _).trans (hcs.trans_eq ?_)
    rw [Real.sqrt_mul hpi.le, Real.sqrt_mul hpi.le,
      ← mul_assoc, mul_right_comm (Real.sqrt (2 * Real.pi)), Real.mul_self_sqrt hpi.le]; ring
  nlinarith [Real.pi_pos]

/-- The discrete Hilbert matrix `hilbertSkewMatrix N` has Euclidean operator norm at most
`Real.pi`. -/
theorem sum_hilbertSkewMatrix_mulVec_sq_le (N : ℕ) (x : Fin N → ℝ) :
    ∑ j, ((hilbertSkewMatrix N *ᵥ x) j) ^ 2 ≤ Real.pi ^ 2 * ∑ j, x j ^ 2 := by
  let y : Fin N → ℝ := hilbertSkewMatrix N *ᵥ x
  have hskew : ∀ j l, hilbertSkewMatrix N j l = -hilbertSkewMatrix N l j := fun j l ↦ by
    have h := congr_fun (congr_fun (hilbertSkewMatrix_transpose N) l) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
  have h1 : ∑ j, y j ^ 2 = -∑ j, ∑ l, hilbertSkewMatrix N j l * x j * y l := by
    calc ∑ j, y j ^ 2 = ∑ j, y j * (∑ l, hilbertSkewMatrix N j l * x l) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [sq]; rfl
      _ = ∑ l, ∑ j, hilbertSkewMatrix N j l * x l * y j := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = -∑ j, ∑ l, hilbertSkewMatrix N j l * x j * y l := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hskew]; ring
  have hnonneg : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have habs : |∑ j, ∑ l, hilbertSkewMatrix N j l * x j * y l| = ∑ j, y j ^ 2 := by
    have : ∑ j, ∑ l, hilbertSkewMatrix N j l * x j * y l = -(∑ j, y j ^ 2) := by linarith
    rw [this, abs_neg, abs_of_nonneg hnonneg]
  have hbound : Real.sqrt (∑ j, y j ^ 2) ^ 2 ≤
      Real.pi * Real.sqrt (∑ j, x j ^ 2) * Real.sqrt (∑ j, y j ^ 2) := by
    calc Real.sqrt (∑ j, y j ^ 2) ^ 2 = ∑ j, y j ^ 2 := Real.sq_sqrt hnonneg
      _ = |∑ j, ∑ l, hilbertSkewMatrix N j l * x j * y l| := habs.symm
      _ ≤ Real.pi * Real.sqrt (∑ j, x j ^ 2) * Real.sqrt (∑ j, y j ^ 2) :=
          abs_sum_hilbertSkewMatrix_le N x y
  by_cases hsy : Real.sqrt (∑ j, y j ^ 2) = 0
  · rw [← Real.sq_sqrt hnonneg, hsy]; norm_num; positivity
  · have hsy_pos : 0 < Real.sqrt (∑ j, y j ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsy)
    have h1' : Real.sqrt (∑ j, y j ^ 2) ≤ Real.pi * Real.sqrt (∑ j, x j ^ 2) := by nlinarith
    calc ∑ j, y j ^ 2 = Real.sqrt (∑ j, y j ^ 2) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ ≤ (Real.pi * Real.sqrt (∑ j, x j ^ 2)) ^ 2 := by nlinarith
      _ = Real.pi ^ 2 * ∑ j, x j ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-! ### 2. Halmos Orthogonal Dilation of Skew-Symmetric Contractions -/

private lemma exists_symmetric_commuting_sqrt_one_add_sq {m : ℕ}
    (K : Matrix (Fin m) (Fin m) ℝ) (hK_skew : Kᵀ = -K)
    (hK_bound : ∀ v : Fin m → ℝ, ∑ j, ((K *ᵥ v) j) ^ 2 ≤ (1 / 4 : ℝ) * ∑ j, v j ^ 2) :
    ∃ X : Matrix (Fin m) (Fin m) ℝ, Xᵀ = X ∧ K * X = X * K ∧ X * X = 1 + K * K := by
  let E := EuclideanSpace ℝ (Fin m)
  let Kop : E →L[ℝ] E := (Matrix.toEuclideanLin K).toContinuousLinearMap
  have hKop_norm : ‖Kop‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact (hK_bound v.ofLp).trans_eq (by ring)
  have hKop_adj : star Kop = -Kop := by
    rw [ContinuousLinearMap.star_eq_adjoint]; symm; rw [ContinuousLinearMap.eq_adjoint_iff]
    intro v w
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [Kop, neg_apply, LinearMap.coe_toContinuousLinearMap', RCLike.inner_apply,
      conj_trivial]
    have hskew : ∀ j l, K j l = -K l j := fun j l ↦ by
      have h := congr_fun (congr_fun hK_skew l) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
    have hKv : ∀ (u : E) j, ((Matrix.toEuclideanLin K u).ofLp j) = ∑ l, K j l * u.ofLp l :=
      fun _ _ ↦ rfl
    simp_rw [hKv]
    calc ∑ j, w.ofLp j * -(∑ l, K j l * v.ofLp l)
        = ∑ j, ∑ l, (-K j l) * v.ofLp l * w.ofLp j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ l, (∑ j, K l j * w.ofLp j) * v.ofLp l := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hskew j l]; ring
  let Aop : E →L[ℝ] E := -(Kop * Kop)
  have hAop_norm : ‖Aop‖ ≤ 1 / 4 := by
    calc ‖Aop‖ = ‖Kop * Kop‖ := norm_neg _
      _ ≤ ‖Kop‖ * ‖Kop‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 / 2) * (1 / 2) := mul_le_mul hKop_norm hKop_norm (norm_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  let S : Set (E →L[ℝ] E) := {Y | ‖Y‖ ≤ 1 / 2 ∧ star Y = Y ∧ Kop * Y = Y * Kop}
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_eq continuous_star continuous_id).inter
        (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)))
  let T : (E →L[ℝ] E) → (E →L[ℝ] E) := fun Y ↦ (1 / 2 : ℝ) • (Aop + Y * Y)
  have hT_maps : MapsTo T S S := by
    rintro Y ⟨hYn, hYa, hYc⟩; refine ⟨?_, ?_, ?_⟩
    · calc ‖T Y‖ = (1 / 2 : ℝ) * ‖Aop + Y * Y‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (‖Aop‖ + ‖Y * Y‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (1 / 4 + ‖Y‖ * ‖Y‖) := by
              gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (1 / 2 : ℝ) * (1 / 4 + (1 / 2) * (1 / 2)) := by gcongr
        _ ≤ 1 / 2 := by norm_num
    · simp [T, star_smul, star_add, star_mul, Aop, hKop_adj, hYa]
    · simp only [T, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
      congr 2
      · simp only [Aop, mul_neg, neg_mul, mul_assoc]
      · rw [← mul_assoc, hYc, mul_assoc, hYc, mul_assoc]
  let K₀ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hT_contr : ContractingWith K₀ (hT_maps.restrict T S S) := by
    refine ⟨show (K₀ : ℝ) < 1 by change (1 / 2 : ℝ) < 1; norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]; intro Y₁ Y₂
    rcases Y₁ with ⟨Y₁, hY₁n, _, _⟩; rcases Y₂ with ⟨Y₂, hY₂n, _, _⟩
    simp only [MapsTo.restrict, Subtype.dist_eq, dist_eq_norm, K₀]
    change ‖T Y₁ - T Y₂‖ ≤ (1 / 2 : ℝ) * ‖Y₁ - Y₂‖
    dsimp only [T]
    have hdiff : (1 / 2 : ℝ) • (Aop + Y₁ * Y₁) - (1 / 2 : ℝ) • (Aop + Y₂ * Y₂) =
        (1 / 2 : ℝ) • (Y₁ * (Y₁ - Y₂) + (Y₁ - Y₂) * Y₂) := by
      rw [← smul_sub]; congr 1; noncomm_ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 : ‖Y₁ * (Y₁ - Y₂)‖ ≤ (1 / 2) * ‖Y₁ - Y₂‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hY₁n (norm_nonneg _))
    have h2 : ‖(Y₁ - Y₂) * Y₂‖ ≤ (1 / 2) * ‖Y₁ - Y₂‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left hY₂n (norm_nonneg _)).trans_eq (mul_comm _ _))
    have h3 : ‖Y₁ * (Y₁ - Y₂) + (Y₁ - Y₂) * Y₂‖ ≤ ‖Y₁ - Y₂‖ :=
      (norm_add_le _ _).trans (by linarith)
    nlinarith
  obtain ⟨Y, ⟨_, hYa, hYc⟩, hYfix, _⟩ :=
    hT_contr.exists_fixedPoint' hS_closed.isComplete hT_maps (x := 0) (by simp [S])
      (edist_ne_top _ _)
  have hYsq : (1 - Y) * (1 - Y) = 1 + Kop * Kop := by
    have h2Y : Aop + Y * Y = (2 : ℝ) • Y := by
      have h := congr_arg (fun Z : E →L[ℝ] E ↦ (2 : ℝ) • Z) hYfix
      dsimp [T] at h; rw [smul_smul] at h; norm_num at h; exact h
    calc (1 - Y) * (1 - Y) = 1 - (Aop + Y * Y) + Y * Y := by rw [h2Y]; noncomm_ring; module
      _ = 1 + Kop * Kop := by simp only [Aop]; abel
  let Xop : E →L[ℝ] E := 1 - Y
  let X : Matrix (Fin m) (Fin m) ℝ := Matrix.toEuclideanLin.symm Xop.toLinearMap
  have hX_lin : Matrix.toEuclideanLin X = Xop.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hX_app : ∀ (u : E) (i : Fin m), (Xop u).ofLp i = ∑ l, X i l * u.ofLp l := fun u i ↦
    congr_arg (fun w : E ↦ w.ofLp i) (congr_fun (congr_arg DFunLike.coe hX_lin) u).symm
  have hK_app : ∀ (u : E) (i : Fin m), (Kop u).ofLp i = ∑ l, K i l * u.ofLp l := fun _ _ ↦ rfl
  refine ⟨X, ?_, ?_, ?_⟩
  · ext j l
    have hadj : ContinuousLinearMap.adjoint Xop = Xop := by
      rw [← ContinuousLinearMap.star_eq_adjoint]; simp [Xop, star_sub, hYa]
    have hinner := ContinuousLinearMap.adjoint_inner_right Xop
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))
    rw [hadj] at hinner
    have heval : ∀ a b : Fin m,
        ⟪Xop (EuclideanSpace.single a (1 : ℝ)), EuclideanSpace.single b (1 : ℝ)⟫ = X b a :=
      fun a b ↦ by
        rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, hX_app]
        simp [PiLp.single_apply]
    rw [real_inner_comm _ (EuclideanSpace.single j (1 : ℝ)), heval, heval] at hinner
    simpa [Matrix.transpose_apply] using hinner.symm
  · apply Matrix.toEuclideanLin.injective; ext v i
    have hcomm : (Kop (Xop v)).ofLp i = (Xop (Kop v)).ofLp i := by
      have h1 : (Kop * Y) v = (Y * Kop) v := congr_arg (fun Z : E →L[ℝ] E ↦ Z v) hYc
      have h2 : Kop (Xop v) = Xop (Kop v) := by
        change Kop (v - Y v) = Kop v - Y (Kop v)
        rw [map_sub]; exact congr_arg (Kop v - ·) h1
      exact congr_arg (fun u : E ↦ u.ofLp i) h2
    rw [hK_app, hX_app] at hcomm
    simp_rw [hX_app, hK_app] at hcomm
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hcomm
  · apply Matrix.toEuclideanLin.injective; ext v i
    have h2 : (Xop (Xop v)).ofLp i = ((1 + Kop * Kop) v).ofLp i :=
      congr_arg (fun u : E ↦ u.ofLp i) (congr_arg (fun Z : E →L[ℝ] E ↦ Z v) hYsq)
    have hlhs : (Xop (Xop v)).ofLp i = ∑ l, (X * X) i l * v.ofLp l := by
      rw [hX_app]; simp_rw [hX_app, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hrhs : ((1 + Kop * Kop) v).ofLp i = ∑ l, (1 + K * K) i l * v.ofLp l := by
      change v.ofLp i + (Kop (Kop v)).ofLp i = _
      rw [hK_app]; simp_rw [hK_app, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
        add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      have h1 : (∑ l : Fin m, (if i = l then (1 : ℝ) else 0) * v.ofLp l) = v.ofLp i := by
        simp
      rw [h1]; congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    exact hlhs.symm.trans (h2.trans hrhs)

/-- Halmos orthogonal dilation: every skew-symmetric real matrix `K` with Euclidean operator
norm at most `1 / 2` embeds as the top-left `m × m` block of a `(2 * m) × (2 * m)` orthogonal
matrix `U`. -/
theorem exists_halmosOrthogonal_of_skew_contraction {m : ℕ}
    (K : Matrix (Fin m) (Fin m) ℝ) (hK_skew : Kᵀ = -K)
    (hK_bound : ∀ v : Fin m → ℝ, ∑ j, ((K *ᵥ v) j) ^ 2 ≤ (1 / 4 : ℝ) * ∑ j, v j ^ 2) :
    ∃ U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      ∀ j l : Fin m, U ⟨j.val, by omega⟩ ⟨l.val, by omega⟩ = K j l := by
  obtain ⟨X, hX_symm, hKX, hX_sq⟩ :=
    exists_symmetric_commuting_sqrt_one_add_sq K hK_skew hK_bound
  let B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Matrix.fromBlocks K X X (-Kᵀ)
  have hB_orth : Bᵀ * B = 1 := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hX_symm, hK_skew, neg_neg]
    have h11 : -K * K + X * X = 1 := by rw [hX_sq]; noncomm_ring
    have h12 : -K * X + X * K = 0 := by rw [← hKX]; noncomm_ring
    have h21 : X * K + Kᵀ * X = 0 := by rw [hK_skew, ← hKX]; noncomm_ring
    have h22 : X * X + Kᵀ * K = 1 := by rw [hK_skew, hX_sq]; noncomm_ring
    rw [h11, h12, h21, h22, Matrix.fromBlocks_one]
  let e : Fin (2 * m) ≃ Fin m ⊕ Fin m := (finCongr (two_mul m)).trans finSumFinEquiv.symm
  let U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := B.submatrix e e
  have hU_orth : Uᵀ * U = 1 := by
    simp [U, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hB_orth,
      Matrix.submatrix_one_equiv]
  refine ⟨U, hU_orth, mul_eq_one_comm.mp hU_orth, fun j l ↦ ?_⟩
  have he : ∀ i : Fin m, e ⟨i.val, by omega⟩ = Sum.inl i := fun i ↦ by
    apply finSumFinEquiv.injective; ext; simp [e]
  simp [U, B, he]

end MeasureTheory
